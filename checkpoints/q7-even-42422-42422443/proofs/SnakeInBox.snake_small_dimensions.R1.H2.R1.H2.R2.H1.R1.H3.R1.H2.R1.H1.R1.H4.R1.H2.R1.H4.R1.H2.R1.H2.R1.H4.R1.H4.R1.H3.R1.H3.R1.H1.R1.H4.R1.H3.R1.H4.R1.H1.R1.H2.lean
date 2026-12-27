import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s33086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 98967322140834) (lf 131948912345116) (lf 98967322140834) (lf 98967322140834)) (node (lf 8486466157489704943750) (lf 1144026463994642508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1022425979681292348) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 86868130218014) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 9298276023513268551766) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 747674508118507532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1728659) (lf 117656804606038) (lf 1728659) (lf 1728659)) (node (lf 12550824099) (lf 1135001672419672108) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1022420478901846028) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 6789122479731647971354) (lf 17114783959) (lf 17114783959))) (node (node (lf 51131384569869) (lf 927837185984806940) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 1144013269855060020) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523472927) (lf 1022407286104293408) (lf 8523472927) (lf 8523472927)) (node (lf 3293453) (lf 6936804530807277813808) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 774706003366477854) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 8855401038958056620110) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 127558583386174) (lf 1859755) (lf 1859755))) (node (node (lf 112161729912970) (lf 131950455947269) (lf 112161729912970) (lf 112161729912970)) (node (lf 26941189316623) (lf 8855473070163815612446) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1117024657037197402) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 8117540246923703418892) (lf 958515) (lf 958515))) (node (node (lf 10671562903) (lf 6711672839) (lf 10671562903) (lf 10671562903)) (node (lf 101167016493206) (lf 8486430111093989425198) (lf 101167016493206) (lf 101167016493206)) (node (lf 12691900403601495359512) (lf 1022407284896333838) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 8117414153830718210074) (lf 1024123) (lf 1024123))) (node (node (lf 2080595991) (lf 927843783054671900) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 8486430117691059191866) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1130524463487221792) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 8560172059089269456956) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 810734800788160542) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1117005965339426894) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 1044959922079203408) (lf 16980517101) (lf 16980517101))) (node (node (lf 6420178585566483398790) (lf 131948911755271) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 7527109346167288709164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080978823360118928) (lf 1135039055815114848) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056419) (lf 7674566188674247294990) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1144046255808168048) (lf 12416393367) (lf 12416393367)) (node (lf 1515689) (lf 1080959575597514798) (lf 1515689) (lf 1515689)) (node (lf 1810525) (lf 1022407285433204758) (lf 1810525) (lf 1810525)) (node (lf 16980353213) (lf 7674638256163890004000) (lf 16980353213) (lf 16980353213))) (node (node (lf 87421510402190) (lf 1144026463994478620) (lf 87421510402190) (lf 87421510402190)) (node (lf 103366442483872) (lf 1135009369001033786) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608413863) (lf 1022420480646676518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 8560280156475442823248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 12550758563) (lf 7896134291938117009438) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1117010363385856086) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 6936669403027247153164) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 86867861291015) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 9371909854331165917228) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777861) (lf 9372063008604333998182) (lf 1777861) (lf 1777861)) (node (lf 16712114357) (lf 693636810148102166) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776331) (lf 1116979577059786780) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178115550791936065562) (lf 7896134304032744914996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305311) (lf 1022413882771505178) (lf 6510305311) (lf 6510305311)) (node (lf 3195139) (lf 8117459193125526880288) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 1135024762163740700) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 9298086866831360507980) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 1130517867491098672) (lf 66527500738633) (lf 66527500738633)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1080990361923141660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1144026463994675276) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1130517868296405052) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 1134993975838195742) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 126450683084890) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194321) (lf 7969786150348663422988) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013756563) (lf 117656804687958) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 9371981911925203976236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1022425976460066828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 8560009910810986151962) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454295) (lf 1144009971319816220) (lf 18144022454295) (lf 18144022454295)) (node (lf 11658900734476825231388) (lf 1116991671688233012) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510321745) (lf 1022418281220735008) (lf 6510321745) (lf 6510321745)) (node (lf 3244303) (lf 8560136023695180660784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 9371720695450234617886) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 113256140849230) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 1022435875822960708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81604190059559036492267526) (lf 98965106622492) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 9372026940224896368670) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 101553901350691461298454544) (lf 1144050653250650202) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 139647037456480) (lf 14429642899) (lf 14429642899)) (node (lf 135252279607446) (lf 963865983809404974) (lf 135252279607446) (lf 135252279607446)) (node (lf 16711885015) (lf 1022420479036063758) (lf 16711885015) (lf 16711885015)) (node (lf 2072827) (lf 1044919782925123610) (lf 2072827) (lf 2072827))) (node (node (lf 2080563215) (lf 102261292744732) (lf 2080563215) (lf 2080563215)) (node (lf 1432213954964701214) (lf 8486466146488078221370) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1859747) (lf 1022418281489170468) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 8560226102284798001212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3539301) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 7600896314765679738910) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298194954321929224270) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1044959922616074328) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842271574514024582) (lf 138547525812252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688721) (lf 9297996777246626889772) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 1144052852273938528) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 6936723447322287325198) (lf 1859763) (lf 1859763))) (node (node (lf 1777817) (lf 1144052852273938437) (lf 1777817) (lf 1777817)) (node (lf 16711622809) (lf 1035923578652753966) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 1022424877619511318) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204511772910) (lf 846764695037116448) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 53328528777241) (lf 113256409186332) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1144016568390025274) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1022431475763118118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 8486430102297896402974) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1035945568885276758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 6493974566855176880140) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 1134993976576671774) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 1080958476085837868) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854691524) (lf 9372081028500401651824) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 720658407912374294) (lf 2023543) (lf 2023543))) (node (node (lf 102265185853578) (lf 837764092583575580) (lf 102265185853578) (lf 102265185853578)) (node (lf 1126003273486450858) (lf 9371873829932193398836) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8523620431) (lf 124804905025562) (lf 8523620431) (lf 8523620431)) (node (lf 3514795) (lf 8560226086891635212320) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 126450683035676) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 9150548943038434689100) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404841) (lf 1044959919931719728) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1135039055815114780) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 9298239989218691383372) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1022438074309378108) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936768500368374268044) (lf 1080950779504492574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416623758) (lf 139646433230938) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175177905) (lf 7305757406889440149516) (lf 16175177905) (lf 16175177905))) (node (node (lf 1482905) (lf 1144031961552699397) (lf 1482905) (lf 1482905)) (node (lf 12148170917) (lf 9372080991117006307372) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348809) (lf 1022438071088152588) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164280) (lf 8117315074638915878938) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022421519) (lf 98962086723612) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 1144013269855141940) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 137999447212064) (lf 6510223393) (lf 6510223393)) (node (lf 3211543) (lf 8117504237917893689392) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 783713203023888414) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1135020364117262414) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 9060433948) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 9150368781461153497132) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 136347495727200) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 139646433263623) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 9371909855430677545006) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16711885001) (lf 1022431474152505358) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8117540254620284813338) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357615247) (lf 1144016568389681180) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548473) (lf 1035930175722438714) (lf 1548473) (lf 1548473)) (node (lf 107598678076771388835266596) (lf 1022425978070679588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 1044942872669356094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 3959775267) (lf 8855274911780210950174) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140365) (lf 9372026966613175435342) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 639588117061419020) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 783713205641134110) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 927836087681400876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1135039055815114852) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 8117414147233648443406) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 810734797835190300) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9372080992216517935150) (lf 16711622825) (lf 16711622825)) (node (lf 53332555702301) (lf 1022435872735952918) (lf 53332555702301) (lf 53332555702301)) (node (lf 2089209) (lf 8560136014899087638560) (lf 2089209) (lf 2089209))) (node (node (lf 10625756950164884652056) (lf 1135020364117164060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1022418282294476848) (lf 57731273498697) (lf 57731273498697)) (lf 3424565))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 9371873817837565493278) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1144031961552781398) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7969714092754625363980) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 1135002772669693998) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 1035922479141093420) (lf 3959840803) (lf 3959840803)) (node (lf 5973401623) (lf 1022401787203895308) (lf 5973401623) (lf 5973401623)) (node (lf 8523800679) (lf 8560117995003019984918) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477275) (lf 94564040146972) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126002723126591642) (lf 8855401024664405458996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523571287) (lf 1022431474957811738) (lf 8523571287) (lf 8523571287)) (node (lf 3227913) (lf 846766894060372004) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 139646433181724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1080976068271882316) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117024664621465768) (lf 1022431476971077688) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1144052852273938460) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 963883575995449422) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 124808529051710) (lf 2056431) (lf 2056431))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1035914782559731742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 138546787418202) (lf 62127843434573) (lf 62127843434573)) (node (lf 16174948529) (lf 8560136003903971360780) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517438318590189256710) (lf 6443188231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 7600977388355065577518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 1022401787338113038) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712016089) (lf 8560081968405024210970) (lf 16712016089) (lf 16712016089))) (node (node (lf 2214846479) (lf 1080962874132037660) (lf 2214846479) (lf 2214846479)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1130517866417356832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 1044936275599540280) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 6862999530218191224862) (lf 12416524455) (lf 12416524455)) (node (lf 99739700883462732043010058) (lf 1080977167783559246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1130522267685158992) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911371) (lf 6711115783) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082866342) (lf 810742497369554988) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132505178579089) (lf 1117019159478976608) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 8559982882616152113166) (lf 2056439) (lf 2056439))) (node (node (lf 5972959257) (lf 1144040757645852679) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262794264) (lf 1135002771931217966) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 51133398278171) (lf 1130524462279262222) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852565098911132447113276) (lf 8117315077937450762272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 720663361889681550) (lf 112156897542172) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12416589985) (lf 102261293056058) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798886) (lf 1022438072698765348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 1044953867785797694) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3539307) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 918821191845249054) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 117654187360342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 8117243009348296425484) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 927828393717252126) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 963864884297777196) (lf 11879702697) (lf 11879702697)) (node (lf 1728709) (lf 1144052852273938532) (lf 1728709) (lf 1728709)) (node (lf 8389566517) (lf 8117504219226196017166) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 86867861291036) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 8855274923874838855732) (lf 34638710399003) (lf 34638710399003)) (node (lf 16913244364) (lf 1022405086678351898) (lf 16913244364) (lf 16913244364)) (node (lf 2072817) (lf 990879885126254624) (lf 2072817) (lf 2072817))) (node (node (lf 10805829785) (lf 117654455762972) (lf 10805829785) (lf 10805829785)) (node (lf 13758963909) (lf 9372080998813587701818) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 124806381420592) (lf 66527500754985) (lf 66527500754985)) (lf 3227961))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 8855401012569777553438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9371981935014948159574) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 963883579015348302) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1144008871808598060) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022407284762116108) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 8117414151631694954518) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569883) (lf 1080958476085461020) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 98962489688116) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571231) (lf 1022438072027676698) (lf 8523571231) (lf 8523571231)) (node (lf 3178765) (lf 8117504231320823922724) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499043) (lf 136347495694364) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 1035940071327137868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621220008) (lf 1044959920468590648) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 98967590576290) (lf 136347495727132) (lf 98967590576290) (lf 98967590576290)) (node (lf 1646665) (lf 1035940071327170636) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1130512370738184252) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1035914782559649822) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 9372062999808240975958) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 8117315066942334484492) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 117654187327493) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1144008871808630828) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 1130506869958737932) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089207) (lf 6936696432321592819738) (lf 2089207) (lf 2089207))) (node (node (lf 85837127663781805736280076) (lf 963865983540641820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 98962758172724) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913153246644708950046) (lf 1022408385615937568) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3326221) (lf 846773491130138672) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 774706003769131038) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 9150548944137946316878) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395))) (node (node (lf 112161729937549) (lf 86870478536732) (lf 112161729937549) (lf 112161729937549)) (node (lf 34637904994319) (lf 9150620975343705309214) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 1135039055815114842) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 8560262104693537964044) (lf 974947) (lf 974947))) (node (node (lf 14429659287) (lf 136348502524000) (lf 14429659287) (lf 14429659287)) (node (lf 135252279705766) (lf 9150512897748741242926) (lf 135252279705766) (lf 135252279705766)) (node (lf 103972048137830297584074776) (lf 1022408384407977998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 8560136011600552755226) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870927) (lf 963872580610506780) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 9371873833230728282170) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 1044959918857977888) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 7969885255928744820796) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 9150395795362336374814) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1144027563506303054) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 1130531063778312272) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600770206283894702214) (lf 131950455947292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 837764095133827116) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 1144046255204073568) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056403) (lf 7969714093854136991758) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1135043454599921784) (lf 14563877015) (lf 14563877015)) (node (lf 1515673) (lf 1116988373153349678) (lf 1515673) (lf 1515673)) (node (lf 53332555817037) (lf 1022408384944848918) (lf 53332555817037) (lf 53332555817037)) (node (lf 9335178535360133824700) (lf 7969786161343779700768) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 963883575726948380) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1144016568389992506) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 124805710331942) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 8560280160873489334360) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 12550758539) (lf 927828390697353246) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1135024762163773526) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 693631312589963276) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 86870479077406) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 94564443177004) (lf 11879686289) (lf 11879686289)) (node (lf 2007257) (lf 9372081023002843512934) (lf 2007257) (lf 2007257)) (node (lf 2072821) (lf 7674539171474529533974) (lf 2072821) (lf 2072821))) (node (node (lf 837756402512576650) (lf 1134993975837704220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 927840485325258804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510272591) (lf 1022418280818081818) (lf 6510272591) (lf 6510272591)) (node (lf 3293443) (lf 8560181050895361425440) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 1144031961552699420) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9371873843126332932172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 1022435874480783408) (lf 66527500738601) (lf 66527500738601)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 10847144904496058220550) (lf 1117019159478976540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 8855473095452583051340) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 972880880249536572) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1144001175227154462) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 131948912312410) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194289) (lf 8117360102938608271372) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 9372026947921477763116) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108004270018969750) (lf 1022431474018287628) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2039929) (lf 8117306067439661121562) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454287) (lf 837768490630152220) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 1135006070466150452) (lf 12685107381) (lf 12685107381)) (node (lf 6510321697) (lf 1022420480244023328) (lf 6510321697) (lf 6510321697)) (node (lf 3260687) (lf 990888681219276848) (lf 3260687) (lf 3260687)))) (node (node (node (lf 873787397950750854) (lf 3391835) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3825541157) (lf 6862972508620426952734) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 113256409284686) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1022438074846249028) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 102263641554972) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957880799342247591950) (lf 9372062969021915398174) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461164236816) (lf 1144052852273938522) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 675618013592076302) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 126452897726564) (lf 14429708439) (lf 14429708439)) (node (lf 135251876954262) (lf 963865984212058158) (lf 135251876954262) (lf 135251876954262)) (node (lf 14564384921) (lf 124804099719182) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 8117450182627737239578) (lf 2089211) (lf 2089211))) (node (node (lf 4228112407) (lf 1080966172666970140) (lf 4228112407) (lf 4228112407)) (node (lf 1432213954964602910) (lf 8855401027962940342330) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 57731139018789) (lf 1022420480512458788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 8117540273311982485564) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 837756398149779486) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688525) (lf 9371981930616901648462) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906480301) (lf 1044959922884509788) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 139646432673797) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 9371783753541599313964) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 1117019159478976612) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 6936768483318561112078) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 1144052852273938439) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 9371981913024715604014) (lf 12416622761) (lf 12416622761)) (node (lf 51133398229021) (lf 1022425977131155478) (lf 51133398229021) (lf 51133398229021)) (node (lf 17114833145) (lf 7674692299359418548256) (lf 17114833145) (lf 17114833145))) (node (node (lf 53328528777233) (lf 1035941170838618140) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 8855473085556978401338) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1022435873809694758) (lf 1908841) (lf 1908841)) (lf 3260721))) (node (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350181) (lf 8855364983772758523934) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 1080981565830070358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 6789122472035066576908) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 1144001175226662919) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 1116987273641672748) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 8117288050842128351254) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 918828887084204060) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126003273486450842) (lf 963869282344288308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510207007) (lf 137999044558874) (lf 6510207007) (lf 6510207007)) (node (lf 3383707) (lf 8117540257918819696672) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 131948912263196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 9371909871923351961676) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 1022420481854636088) (lf 136904835915977) (lf 136904835915977)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 1144046255204073500) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 9372026965513663807564) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1130524465366270012) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017453136398098436) (lf 3408255) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 1116979577060327454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 126450683117658) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175145169) (lf 7674692288364302270476) (lf 16175145169) (lf 16175145169))) (node (node (lf 12080840850) (lf 1144031961552699399) (lf 12080840850) (lf 12080840850)) (node (lf 103916265447589) (lf 810743596881182766) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 1130524462145044492) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 8560036932408750424090) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636831121431) (lf 98962489376796) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021037) (lf 9371981916323250487348) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800657) (lf 1022424878290599968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 8117540266714912718896) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 8486285987109820284958) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1144027563506221134) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1022438074980466758) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938927759) (lf 6442680325) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 9371729710346070769708) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595529) (lf 138546787418208) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 6125012664882062114830) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 139647037456484) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262892584) (lf 95663954804782) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16711884953) (lf 1130517865209397262) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 738678303980027936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357582479) (lf 927853678659469340) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685025441) (lf 1080966172667232314) (lf 12685025441) (lf 12685025441)) (node (lf 1892455) (lf 1022431475628900388) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 972891874627551294) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 11745468587) (lf 9297996769550045495326) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 9298276019115222040654) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 837756401169678366) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 927836087949836332) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1144046255204073572) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 990869989521604622) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673631771) (lf 837756396002066460) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 7527109350565335220276) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1022438071759241238) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089201) (lf 882793492458749984) (lf 2089201) (lf 2089201))) (node (node (lf 10625756950164884652048) (lf 1144027563506122780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953832472922519257092) (lf 9372026955618059157562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498665) (lf 846773493613166640) (lf 57731273498665) (lf 57731273498665)) (lf 3473717))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 963857187716382750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139655) (lf 1035945568885309526) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718415) (lf 8117288045344570212364) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 1080958476085887020) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1130488178260787212) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 846759197478977558) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521691) (lf 94564442800156) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 9150548929844295155764) (lf 1548349) (lf 1548349)) (node (lf 6107619359) (lf 1130517866014703642) (lf 6107619359) (lf 6107619359)) (node (lf 3260681) (lf 7674692301558441803812) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 6711672860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1135019264605634636) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992019110232232) (lf 1022435875017654328) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 6641602572536254922782) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 963883576398102606) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 138002668585022) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 113258757996549) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1116979577060360222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 139646433263706) (lf 62128917192783) (lf 62128917192783)) (node (lf 8892402629997261095088) (lf 990868890009976844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 9060483162) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 918829987938271278) (lf 12416508055) (lf 12416508055)) (node (lf 12691900407449987498056) (lf 1130488178395004942) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712016057) (lf 8117396139432208695322) (lf 16712016057) (lf 16712016057))) (node (node (lf 4228128799) (lf 1116991671687872540) (lf 4228128799) (lf 4228128799)) (node (lf 139100905971885) (lf 7600977394952135344186) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944727638820388896) (lf 1022435873407041568) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490077) (lf 8560226100085774745656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 7527082316872943042590) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 1117005965339394126) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 990906273875329104) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124955787) (lf 9060515868) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 8855247897879028072492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080978823360118984) (lf 1135033558256894048) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023651) (lf 6493974567954688507918) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 1144009971320176686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107521051) (lf 1044959917650018318) (lf 6107521051) (lf 6107521051)) (node (lf 16980549821) (lf 8560036935707285307424) (lf 16980549821) (lf 16980549821))) (node (node (lf 87971601793174) (lf 1035940071326973980) (lf 87971601793174) (lf 87971601793174)) (node (lf 1515697) (lf 1035930175722487866) (lf 1515697) (lf 1515697)) (node (lf 108202919607636519910162470) (lf 1044959919126413348) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3391789) (lf 8117504250012521594950) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 11745452195) (lf 918821192113684510) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 117654455795798) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 5903651734897633214476) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 963857190736281630) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 963864884700430380) (lf 11879702673) (lf 11879702673)) (node (lf 14832836805) (lf 9298240003512342544486) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 5903651740395191353366) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 86868129726492) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305367) (lf 1130491477735243802) (lf 6510305367) (lf 6510305367)) (node (lf 2040049) (lf 1044923081460006944) (lf 2040049) (lf 2040049))) (node (node (lf 10805829777) (lf 1035945568885194780) (lf 10805829777) (lf 10805829777)) (node (lf 112163609419970) (lf 7896134317226884448332) (lf 112163609419970) (lf 112163609419970)) (node (lf 66528037642341) (lf 1022424879364341808) (lf 66528037642341) (lf 66528037642341)) (lf 3277113))) (node (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 9150548917749667250206) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465167) (lf 9150666042126304673878) (lf 5436465167) (lf 5436465167)) (node (lf 62129856913457) (lf 7674584201973245181964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 113258758094926) (lf 1237139) (lf 1237139)) (node (lf 1532083) (lf 1035922479141126188) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 8117459187627968741398) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 1116987273641295900) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 1080962874132348980) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523538511) (lf 1130524463084568602) (lf 8523538511) (lf 8523538511)) (node (lf 3195149) (lf 6936768496512700645414) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 138546787385372) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 1080976068271931468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 124807186726972) (lf 909421) (lf 909421)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 138546787418140) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1080976068271964236) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 936852083230507068) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1080950779504443422) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 9372081014206750490710) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 6936768482219049484300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 117654187327495) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8855473077860397006892) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 124803965501452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 720660606935629850) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020239958028) (lf 95663551791132) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 68723570810909) (lf 1035926877187604532) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932333383710) (lf 1022413883174158368) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3162383) (lf 7305757426680649449520) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 8855211861385427648542) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 9298122896727891165262) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1022431477776384068) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 94567060045852) (lf 1171471) (lf 1171471)) (node (lf 61027123601455) (lf 9371981904228622581790) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192721) (lf 1144046255204073562) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 8560280119092047478796) (lf 974899) (lf 974899))) (node (node (lf 10671546515) (lf 138547525812320) (lf 10671546515) (lf 10671546515)) (node (lf 135252279705750) (lf 9298086850338686091310) (lf 135252279705750) (lf 135252279705750)) (node (lf 12691900407449987383320) (lf 1022413881966198798) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007707) (lf 936833390257618970) (lf 1007707) (lf 1007707))) (node (node (lf 2080595983) (lf 102260621656092) (lf 2080595983) (lf 2080595983)) (node (lf 69823216607263) (lf 963872580879171642) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022408385884373028) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 7969930291925018607676) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 15637815465) (lf 9297969747952281223198) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 8855473096552094679118) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1022438076188426328) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842263877932630150) (lf 136347495137287) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 8855274919476792344620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823225868432) (lf 1135043453861691488) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 8117288046444081840142) (lf 2056371) (lf 2056371))) (node (node (lf 1319065) (lf 1144050653250650117) (lf 1319065) (lf 1319065)) (node (lf 2039993) (lf 1135002771931267118) (lf 2039993) (lf 2039993)) (node (lf 68725987057755) (lf 1022413882503069718) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 8117360113933724549152) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793629) (lf 113255738097692) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 1035930175722520634) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178801))) (node (node (node (lf 900812294652559494) (lf 3482023) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 6862972516324592599178) (lf 927828391100006430) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1144031961552732246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 8117261023746805940236) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 1080950781048127518) (lf 11879456911) (lf 11879456911)) (node (lf 16174686381) (lf 94564711612460) (lf 16174686381) (lf 16174686381)) (node (lf 1810629) (lf 9298276037806919712880) (lf 1810629) (lf 1810629)) (node (lf 16980549813) (lf 8117261029244364079126) (lf 16980549813) (lf 16980549813))) (node (node (lf 86871821664394) (lf 1144001175226662940) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399648923) (lf 927840485727911988) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523620439) (lf 1022420479841370138) (lf 8523620439) (lf 8523620439)) (node (lf 3326211) (lf 7969930276531855818784) (lf 3326211) (lf 3326211))) (node (node (lf 12013838499) (lf 6443188252) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 963882476483821644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 1022438073504071728) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 10847144907794660253702) (lf 1144040757645852700) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416069) (lf 9150621000632472748108) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 1022435875286089788) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 86868130267166) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 136347495694426) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 8117396131735627300876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253523) (lf 1117010364392734806) (lf 1253523) (lf 1253523)) (node (lf 11363716799950764785700) (lf 9298276000423524368428) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108003719927611542) (lf 1022435872064864268) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 6494001596149522546714) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636831121435) (lf 927840484519739420) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107373) (lf 1144013269855109172) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1130506871300915232) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 1044931877553029168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 7600842271570151194654) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1080977167783510094) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1044959921273897028) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 113258757996572) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 9372080983420424912926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858317001) (lf 126450683117664) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 7305586271203111387150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 138547525812324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 1022424877082640398) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 8117459189826991996954) (lf 2056379) (lf 2056379))) (node (node (lf 4228112399) (lf 1116994970222805020) (lf 4228112399) (lf 4228112399)) (node (lf 12685090993) (lf 9371909862027747311674) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 124805576114212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 8560280145480326545468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 837756398552432670) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 9150666037728258162766) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399170220) (lf 5903597691702104670220) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1140973581) (lf 139646432673799) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 918828888426643500) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 1135033558256894052) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 792711603903922190) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 1144052852877934716) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 9372026949020989390894) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605853) (lf 1022431474689376278) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089213) (lf 7969840204539308245024) (lf 2089213) (lf 2089213))) (node (node (lf 10625473221738958618640) (lf 1080977167783411740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 9150620990736868098106) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1022438072832983078) (lf 62129454243941) (lf 62129454243941)) (lf 3309873))) (node (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 26941055082509) (lf 9150512888952648220702) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1117010363385905238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 6936696424625011425292) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 1144001175831429150) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1144008871808548908) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1022395190134030348) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 837756402512576650) (lf 927836086473162780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126003273486385306) (lf 963869282746941492) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8523620383) (lf 1022424877887946778) (lf 8523620383) (lf 8523620383)) (node (lf 3178761) (lf 8560262115688654241824) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 136347495645212) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 112156629221452) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915945) (lf 1022424879901212728) (lf 136904835915945) (lf 136904835915945)) (lf 3244349)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1135043453861691420) (lf 15503532199) (lf 15503532199)) (node (lf 7047094345) (lf 9372062994310682837068) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1044959920737026108) (lf 1941675) (lf 1941675))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 1134993975838244894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 131948912345178) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 7969840193544191967244) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 12685090997) (lf 837765194645454894) (lf 12685090997) (lf 12685090997)) (node (lf 66526426882121) (lf 1044959917515800588) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130777) (lf 792718200973688858) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846487) (lf 98962757812252) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 1022425977802244128) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 8117414170323392626744) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3277151) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 8855220868584682405918) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 113256409333838) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124972175) (lf 6442680327) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384938639) (lf 6862999537914772619308) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 139646433263712) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 6493947546356924235790) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058262892568) (lf 1080959575597465646) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1117012018962432152) (lf 1022435872199081998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 8117306070738196004896) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421577519247) (lf 112156226453532) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 1135009369000984634) (lf 1548465) (lf 1548465)) (node (lf 57731273252903) (lf 1130517866685792292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 990906273405468734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3441003) (lf 1384583) (lf 1384583)) (node (lf 11611234467) (lf 9371783745845017919518) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 9372062995410194464846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 8117206980551277395980) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 927828389891653637) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 9150512896649229615148) (lf 11879702701) (lf 11879702701)) (node (lf 1777875) (lf 1135043453861691492) (lf 1777875) (lf 1777875)) (node (lf 8121131061) (lf 8117459183229922230286) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859676187) (lf 927828389891653660) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 837768492777685044) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 1130524462816133142) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980582641) (lf 936836688792502304) (lf 16980582641) (lf 16980582641))) (node (node (lf 10625756950164884619280) (lf 117653784674332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940559313576148996) (lf 9298276008120105762874) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 1022420481317765168) (lf 66528037642343) (lf 66528037642343)) (lf 3178809))) (node (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 963857188119035934) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436465227) (lf 1117010363385938006) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 8560009903114404757516) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 1135009369739460666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482931) (lf 1116987273641721900) (lf 1482931) (lf 1482931)) (node (lf 5839151175) (lf 1022405085738827788) (lf 5839151175) (lf 5839151175)) (node (lf 7986798679) (lf 7305757412386998288406) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025421) (lf 94564711235612) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 9298122882434240004148) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523571279) (lf 1022435873004388378) (lf 8523571279) (lf 8523571279)) (node (lf 3293449) (lf 8560136017098110894116) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 126450683084828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1144026463994593356) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117020816129196200) (lf 1022438074040942648) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309887)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 6862963501421172195358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 963883576666538062) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 124809065988158) (lf 1958059) (lf 1958059))) (node (node (lf 94567664820362) (lf 9060515845) (lf 94567664820362) (lf 94567664820362)) (node (lf 1433647) (lf 1134993975838277662) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 1080990361923141722) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 7969930265536739541004) (lf 974965) (lf 974965))) (node (node (lf 10256777031044749778950) (lf 138547525812314) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12013854871) (lf 9371864819434403758126) (lf 12013854871) (lf 12013854871)) (node (lf 12691792317210438467608) (lf 1022405085873045518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136904835801273) (lf 846761396502233114) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 17044242358287) (lf 1135006070465789980) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135011022429913260) (lf 918836585008037946) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 1130522264463933472) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 990895278289043516) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 7600869293167915466782) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1135020364117311566) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1022438075651555408) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 126450682527751) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082866318) (lf 9297969755648862617644) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 941365585509941392) (lf 1144040757645852768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 6936696425724523053070) (lf 2023635) (lf 2023635))) (node (node (lf 1253527) (lf 1144046255204073477) (lf 1253527) (lf 1253527)) (node (lf 1515701) (lf 95664223289390) (lf 1515701) (lf 1515701)) (node (lf 50033349713947) (lf 1022401787874983958) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980484317) (lf 6936768493214165762080) (lf 16980484317) (lf 16980484317))) (node (node (lf 87971601793166) (lf 1117004865827602460) (lf 87971601793166) (lf 87971601793166)) (node (lf 1515681) (lf 1080966172667281466) (lf 1515681) (lf 1515681)) (node (lf 108203214755541699262988326) (lf 1022413883576811558) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440941) (lf 8117540284307098763344) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 12550791339) (lf 9150503881753393463326) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 1035945568885227606) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 6493947545257412608012) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 86870479028254) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 963864884968865836) (lf 16174686383) (lf 16174686383)) (node (lf 1810649) (lf 9372026979807314968678) (lf 1810649) (lf 1810649)) (node (lf 16980582645) (lf 6493947550754970746902) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738707979) (lf 1035914782559158300) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 9371783757939645825076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305359) (lf 1022407285701640218) (lf 6510305359) (lf 6510305359)) (node (lf 139654890193136) (lf 8117450185926272122912) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 88521290481808) (lf 1080981565829988380) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 927853679464792140) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529)) (lf 3309881))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 9371909846634584522782) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302181903) (lf 9298239994716249522262) (lf 5302181903) (lf 5302181903)) (node (lf 62129856716849) (lf 7969732107153134878732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269907) (lf 113258758144078) (lf 1269907) (lf 1269907)) (node (lf 1466531) (lf 1080958476085919788) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 1022413881831981068) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040055) (lf 8560226081394077073430) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521677) (lf 1135001672419213340) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 1116991671688183860) (lf 68723570860077) (lf 68723570860077)) (node (lf 5839118367) (lf 1044959918455324698) (lf 5839118367) (lf 5839118367)) (node (lf 3244301) (lf 846767993571999782) (lf 3244301) (lf 3244301))) (node (node (lf 810742502202319010) (lf 139646433230876) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486466154191170060422) (lf 1117004865827766348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1022424880169648188) (lf 893003) (lf 893003)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 10846892702916925472774) (lf 139646433263644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1117004865827799116) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 1116979577060278302) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 6711672922) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 792710504392294412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 117656804655190) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 9150620983040286703660) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 1022424876948422668) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023655) (lf 8117288053041151606810) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 95663954444316) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 1080962874132398132) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321753) (lf 1130500274231050272) (lf 6510321753) (lf 6510321753)) (node (lf 3211535) (lf 8117414165925346115632) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 9297933719155262193694) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 9371909873022863589454) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1130517868833275972) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 95666571690012) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 9298239963929923944478) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1135043453861691482) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 5682272792713718054926) (lf 811091) (lf 811091))) (node (node (lf 118208171532435) (lf 139646433230855) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986675349635222) (lf 9371873826633658515502) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 1022418280012775438) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 990876586591371290) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 102261024309276) (lf 4228112411) (lf 4228112411)) (node (lf 1432179320012783646) (lf 963872581281824826) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859779) (lf 1022413883442593828) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 8117504244514963456060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3506533) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 9371756724247253647390) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 9150621001731984375886) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484301) (lf 1130524467245318232) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574581174406) (lf 136348502523932) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62125695688745) (lf 9150422824656682041388) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1144050653250650208) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8560009904213916385294) (lf 1859795) (lf 1859795))) (node (node (lf 1515673) (lf 1144050653250650119) (lf 1515673) (lf 1515673)) (node (lf 16711622825) (lf 1144009971320225838) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 1022420479572934678) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093884496544902529086) (lf 8117396142730743578656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528793617) (lf 113256140750876) (lf 53328528793617) (lf 53328528793617)) (node (lf 13356277955) (lf 1116994970223149114) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569))) (node (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 927828391368441886) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 117654455844950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 8559982881516640485388) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 1116979578067157022) (lf 14026940559) (lf 14026940559)) (node (lf 16174686377) (lf 1035922479141044268) (lf 16174686377) (lf 16174686377)) (node (lf 2007237) (lf 9372063014101892137072) (lf 2007237) (lf 2007237)) (node (lf 2007221) (lf 6936696430122569564182) (lf 2007221) (lf 2007221))) (node (node (lf 102265185853586) (lf 810742494416699420) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399583387) (lf 8486430114392524308532) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510272543) (lf 1130506870898262042) (lf 6510272543) (lf 6510272543)) (node (lf 3416479) (lf 8117504229121800667168) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 6711623708) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 963882476886474828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1130524464560963632) (lf 132506789404873) (lf 132506789404873)) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 11342766243) (lf 1117024657037197340) (lf 11342766243) (lf 11342766243)) (node (lf 5973286981) (lf 9371981929517390020684) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1130522266342981692) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1035914782559698974) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656526) (lf 138546787385434) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175177937) (lf 846753699920838668) (lf 16175177937) (lf 16175177937))) (node (node (lf 1482899) (lf 1135024762902249558) (lf 1482899) (lf 1482899)) (node (lf 12685058227) (lf 9372062976718496792620) (lf 12685058227) (lf 12685058227)) (node (lf 1777753) (lf 990868890479984652) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 747682204699901978) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846491) (lf 963869282075574300) (lf 2214846491) (lf 2214846491)) (node (lf 16980091067) (lf 1116991671688265780) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 124805307678752) (lf 6510288929) (lf 6510288929)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 783713202621235230) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1117005965339344974) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723245044590043142) (lf 117656804573212) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 783720899605282860) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 131948912345184) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 8117243010447808053262) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 139646433263621) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 9150548926545760272430) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043033) (lf 1022425976594284558) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 8117504225823265783834) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615255) (lf 1135009369000722460) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685090977) (lf 102261024571450) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 990899676335603774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 837756398820868126) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 9298239990318203011150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6124958620587021942796) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 139647037456412) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 9371864818334892130348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1144040757645852772) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 846754799432466446) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 774706000279355420) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 9372062977818008420398) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057741) (lf 1130517865746268182) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114800369) (lf 8117414157129253093408) (lf 17114800369) (lf 17114800369))) (node (node (lf 87046200935750735069642768) (lf 1117005965339246620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 9298194943326812946490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045)) (lf 3375413))) (node (node (node (lf 5033385995) (lf 3473779) (lf 5033385995) (lf 5033385995)) (node (lf 33538393350157) (lf 9298086841542593069086) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 1135024762163822678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 7674566187574735667212) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 1135001673158066220) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 94564711661612) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 1022399588180606988) (lf 5973401671) (lf 5973401671)) (node (lf 8121147479) (lf 6936768487716607623190) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 963864884028997660) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 8486466143189543338036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107619407) (lf 1022425977399590938) (lf 6107619407) (lf 6107619407)) (node (lf 3211529) (lf 8560280130087163756576) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 138546787336220) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 112156897656908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 1022425979412856888) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1144050653250650140) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 9372081008709192351820) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 114355853721662) (lf 1958115) (lf 1958115))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 1144001175227203614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 136347495727194) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 8117414146134136815628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256524826167014998022) (lf 6443188229) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685058213) (lf 8486340039101441851438) (lf 12685058213) (lf 12685058213)) (node (lf 66526963769417) (lf 1022399588314824718) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114393) (lf 8117360110635189665818) (lf 16712114393) (lf 16712114393))) (node (node (lf 34636831121423) (lf 1035926877187244060) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091061) (lf 9372062981116543303732) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 1022431475360464928) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293463) (lf 990893079265787960) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 9371729702649489375262) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 1035941170838765646) (lf 6107521035) (lf 6107521035)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 9060483100) (lf 113811198713999) (lf 113811198713999)) (node (lf 792729753094504590) (lf 7896017206044386557996) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178579145) (lf 1080990361923141728) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 693632412101591054) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 1144040757645852677) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1116988373153300526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241869851) (lf 1022438071222370318) (lf 6241869851) (lf 6241869851)) (node (lf 14020088513050138345532) (lf 8560027928508030550048) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 720663361889681550) (lf 112156629106716) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548449) (lf 1144016568389943354) (lf 1548449) (lf 1548449)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 990910671452045374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 12550774955) (lf 7600977379558972555294) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 9372081009808703979598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 6051207673089068548108) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 927828389891653639) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 9371873825534146887724) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810643) (lf 1144050653250650212) (lf 1810643) (lf 1810643)) (node (lf 8389566565) (lf 7969930266636251168782) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738724379) (lf 86867458637852) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399027) (lf 837768493180338228) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353229) (lf 1044959918186889238) (lf 16980353229) (lf 16980353229)) (node (lf 2072825) (lf 972865486348337184) (lf 2072825) (lf 2072825))) (node (node (lf 10625756950164750401552) (lf 117654187327516) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931139) (lf 9372062984415078187066) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 96763667529776) (lf 66527500755017) (lf 66527500755017)) (lf 3211577))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 963857188387471390) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 1144031961552814166) (lf 5436465223) (lf 5436465223)) (node (lf 16040714415) (lf 6936714439023520940044) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 112156629106695) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1135001672419639340) (lf 12550840499) (lf 12550840499)) (node (lf 5839052823) (lf 1130491476795719692) (lf 5839052823) (lf 5839052823)) (node (lf 17114800375) (lf 7969840199041750106134) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129237069837) (lf 1035922479140667420) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 9371909858729212428340) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107553823) (lf 1130522264061280282) (lf 6107553823) (lf 6107553823)) (node (lf 3326217) (lf 990882084149510180) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608580) (lf 131948912312348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 112156897706060) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579047833768) (lf 1130524465097834552) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 7600833264370896437278) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 8486466157483194499150) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 138003473989694) (lf 1859787) (lf 1859787))) (node (node (lf 112159850864778) (lf 126452897726469) (lf 112159850864778) (lf 112159850864778)) (node (lf 34637904994343) (lf 1144001175227236382) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1144040757645852762) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 8117504218126684389388) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 139647037456474) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577257623) (lf 927837187193028654) (lf 16577257623) (lf 16577257623)) (node (lf 12691900407449987498008) (lf 1130491476929937422) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9187586568371679461560) (lf 7674692296060883664922) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 34636696870935) (lf 1144013269854748700) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 927843784262795322) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 1022438072430329888) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 1044938474622795836) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 810734800385507358) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1144027563506270286) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1130524466708447312) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198828687) (lf 126452897726492) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071953480082833550) (lf 9371756731943835041836) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8855378520966094717072) (lf 1117024657037197408) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023603) (lf 720654009865863182) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1144046255204073479) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 1035923578652721198) (lf 16711622837) (lf 16711622837)) (node (lf 104576584816600607743361050) (lf 1022405086409916438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16980484285) (lf 792721499508572192) (lf 16980484285) (lf 16980484285))) (node (node (lf 87971601760398) (lf 1135019264605519900) (lf 87971601760398) (lf 87971601760398)) (node (lf 1450145) (lf 1116994970223116346) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 1022418281623388198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 8560262142076933308496) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 11745452171) (lf 9371864810638310735902) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1080981565830021206) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 6789095450437302304780) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 86867861291013) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 9298122878036193493036) (lf 11879686313) (lf 11879686313)) (node (lf 16443449541) (lf 9298276032309361573990) (lf 16443449541) (lf 16443449541)) (node (lf 2040053) (lf 6936669408524805292054) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776339) (lf 1080950779503951900) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 918833286473154612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523620443) (lf 1022408385213284378) (lf 8523620443) (lf 8523620443)) (node (lf 3162371) (lf 8560172043696106668064) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1117010363385823260) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 927853679867445324) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 1022431476434206768) (lf 62129454227497) (lf 62129454227497)) (lf 3326265))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 86867861782558) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 9372026971011221946454) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 8117306059743079727116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466515) (lf 1144027564110495822) (lf 1466515) (lf 1466515)) (node (lf 1466515) (lf 1116987273641754668) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 1022418279878557708) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 6493974574551758274586) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384602653) (lf 1144008871808172060) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 1135006070466101300) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538463) (lf 1130531060154433562) (lf 8523538463) (lf 8523538463)) (node (lf 3260685) (lf 1044926379994890278) (lf 3260685) (lf 3260685))) (node (node (lf 94569275629730) (lf 126450683117596) (lf 94569275629730) (lf 94569275629730)) (node (lf 8486466157489772093574) (lf 1135019264605683788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1130511271226540092) (lf 892971) (lf 892971)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p33086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3222e4c5a50b9104b601f812c818f00f406340c1807a0302061c03d0185171e2d285c68b8b16942e243698e5a0da21b5c72d06d50db6396836c86df1cb41b74fe18e423f823a1c7290e85447e01e911ea22b1c8488a506d808241b23afc75f002944b60999034a257030403d807d0c5144a61fe85a7079a1b32893c62104c60984366912589a2134c01551238c42187c041905ca24319642dc511f81ce120488f43cb87960fea88fc07d0185447601e80410575446e31c81ef04e5446617d9074a22f445c2b6855f1511445e647857915294456392872319554436886911380861412888d1110ad215946125111987a15ec637510582464412887cf5d0b563cd2865c0230886432a886c6fb0a0a141c1e683faa217110c05d8082a213107421183ce8a5f14bc28451078cd210ec24751058a5e1412881d0c9004a040c10e832aa073005c00c8164908b1bf41a4812106491fae3f587f910891dae390876a9faf1bf487d47e18e421f8244cc6d70c6a1cce39087328f7f21943df47358e421cd2447c24f1fad1f863999039111d1dae3b587e0908b2264838430986121f4e42288650fa5440642188790f7943fe0f78daaa1bf08846e74371a1be013a157c2af06e143f602790df012543ee1a28322a1f319942e350f785f60c8a87ac5290a0543ce4328844a1e30e8470d481b8cb216da254c4a903aa206c42d87a28ee321c43b8804ea1df20740e787f70f4942be857804ea1db40b419350eb908621e444350e9903e1e3e43e878ea17b052c85e486b910a21ac35650e7839e430e8618792a1cb0de456150e3957e43861bc8acaa1bf43043b750dd8f42075a86dc1372069435e39590d7184f436c2ad855d0abe309a86dd0db187e15bc63850db8ae215d460d50d78e56435c64890d9985215ec62c50d78e56434c86acc650ac630ca869c5650ad23062868c72b219f3324814cc8f0ae231ba3bdd0290ef543362029034a1970ff424950c9807e010419550c78db621b643c886d0d5920864388820a18b1e743c2c87d0f09430e43887a0a18321fc3bd50bf829a42f60778064a17700fc0208326a17303c403250b78abe316a85ac5250ee7013c3b98822a15f42bc3b850b3882604e42cc8525095642c641090af90e22062856c7890f5721c43d5493392660192855c0e700c942a60a7806482d314a4283416782d2007c0b350a785d20b9c032414186560c8c08181410259414e1e683c709d12146305868120a621421a9c72702ae152c1a950a58ff21faa851c2d50571428616a82bc909f2194427488f911e1f843a3c7230e8e1a941ad509f9ff2220284ec68305860ae2821c59f2085426e07280c2a133097482d509787c216da84ac25d1fbb1cb41c78fdca07f0bec81f5093895e1232848c42500c9423e3d1908d8ee6013a845c7a10fb321c43ec4825904a1f7641b87dca11317042fa48838242019242bc8570c151d9e3b38882a10f0bec824476b8ed622043995085817e123a414c8911051420e02e806103b93fa61fb8fc690771cb47f447698ed220ea7eac72d1fa940ce027903306754206131816120b53f3e3968fce899f1334267802aa0ff1cb41b8507d825606ea83dc61d20f31cb42f850778e5a1d2283ac70902560caa285c12b0a0b142c35e8504a0e7110c220802aa0e31c8c37886590e8d16fe2cf85bea0df169433783f70e0a172280ac43b202941b62d285a9043941ae3b588510c1541a639c90678c162204448885090631da4418482b910a20aa832c2571fbd418e21f843d005541860138164a0bf17342dc505d8b4e16a4015505b8e5a0bec1b8481390ca204a82cc68320af220c442885ea0ab3f2c42e50539122217280ac64b20294146329904f8e461d1a826c0bf2097097415e50498e1204ac1925047a072223a822c6cb0a19213643c884c90a7214c305504387c216fa820c60b105e219442b503f8c3a18641b4503d85ca0a4a81dc8292073224444047c390ca1f0a81bc6fd068a1c7a81ac339009e40ce3ed877390b61dca818c2ff0d9a041c192502f878e0fea816c23503c20802815c287013940a643f879e8203040407f86cca04f0bdc1b450258e1204b2811c2f50649408617a82ff02253f1e3838fc6a03f051c032501d83c207fa80dc043079610ec1fc5019846e08d414950178832106c23250158e5a095c31450138cde10ec3145011808208e4032500f81fa044a806c22f0661402e07e9009828e044a803c69309894016021841f00c9400e2d2872b0dfe1b32800c09d013e192c1494fff88521c6c34985f68f5321fc3d4480590fa20121a9c3610d5614fa1a8c35106a601927fec42900c93fee33b84929ff322443f04fed9fda3272107c2fd0682083c1914ff784220b6415f4ff583b204840df44c1836a0caa25dc4bb00ba13027f9c12b03813fc61f8802a9fdf1cb412b838d06d93fb62af8cdc9fb318fc7ec4feb8c920e6414b4fd38b3a1b6c31c8fd29fd30dac1b686b70c2a1d0a7f3c7090d993f9617d86cc9fc707ec0324fe18db218f41c187329fbf1cb47eec2fb06d13f6e44987e3910a1f8a7ecc08904f13f5e177835a9fab0bec12e83689fa707bc2d84fd18f0a21f440b4fcf85f60daa7e6c60b1126214e44288529f9722444474fc98dc61d0a7e3c5a50ce2086c2e44fc5879610022f8c7030e9117be2f780630be1) (ReplayFast.packedGroup 6 0x37487784a6a45716d4104522981ba1e8440c81cf094e061c23891f4a44f1e3c3d78117040e061c14e80c0a44b00b406c8764892320343cc448b89161242401c66d0e911e0e1e988030f05488e2fb922180be14d290fc0f30989487602c8534a4371184262521981da130a90bc1170022081a90ac64b2321484e0a68534a423018c02d84c28e3b1c742fb50598c5e4162907c40b0ee1483617a91eaa08b1c24095904520e9482e38386710436171a904c649240f1b943a14329845600bc01b813321190c8619486bf06410426084807306ca05aa902c1090d99480e17a86cc83cb079410043ff89060ffa1e3c3c707b520d63c58834a40301cc04f51ff80fe05928fec069015602348608786a3f70bfc01551f980d202b28fbc7b7041947d603880e101851d1e7e58ff90e8d47ce36486bb064d47c68278ff19fb60d6a093d12523a2140c0938ff0a3df08f41005059a0b21cc28f6c23f03fd47ae37e8322a3d315242a689b6a3cf064409891df01f21e243c98118802742340278795101a046c00983e2a3cb157c59451e39f4a16447a651e18aca15c46434e098b1a38228efc06d0155477638385c8a3b7104c72051d983be082a8ebce311b9616d47244d4f89e2353a8eacf451f2616647c851d3a27a1cd28e8d1250a0d473e365850690f3106443c51cd83be07c28e5c28503fd42de63b90b718cd4726011809ca38f0e1c8e2c63d0e6d3f9e39682fb1fcd470e12b836ca38302240c251bf81d2028a8dec66f043217228ddc07902c946e607080a286171f4418551b785f60c928dac22d211946ce1c78fcea3631b4439a4459886211628d6d08d235946be3308b40a35b208c29051ab84360caa8d4c10302592196432821d004205928d3c6e70d9946960f685aea34719bc38283f70b8946860f786db0b5d467e1bc8856a33b0e348b3519b8dda21b28ccc2fd0439465e17a833f063146561298296a327094c15e519184a618a28c7c3bd0649463631a863d15f9462e17b9127204d46268398628a30f0dfc509515b8cde456a8bfc6d90c7a45fa8c2c0710055460e33a8748a30318f4398514b8db2452a8bfc3830e7121f6331887ca2fb098c1b6517b84ba45628bcc38522ef1b6439a47778eee2202847d08f039945d63138296a2e7016c02f81dca2e30f5c274516f87e600aa8b6c059098945ae1468628a2d30bbc1b0516784ae0da28b2c2f70d99458e1268360a2c318d436b8730819301ec064515f84ae45628aec26104c6133a8adc3f7091145661c59026a2af411c399515583ca07f28a9c0e7057945461e383f8a29f19b437f841d085617128a6c4cb09d102c612f80b10579452e1c28738a2930f4c401804ea28f1b4c2d651458e1e21ce4048872a287172c387514184ba0b0289fc079018144f63b38874a277091c2f951398f9a1dba89bc25d06d144d603c80c8a267040408951318ede1f34168512f8f1e1d9216dc2db05b20192895c54f224318ec3985103a13e0d7a87ec0e7018d43ee07881dca0d31c84127837f20d143461179034a19709142f950bd85c60b7c03250b38ede1f3416950978c6a1ce2448c5130e1d223e1278362910b09142fb487f81ca031a43ec24b1085122e30d848a90f30f1c1fe48778b9e1c3a438c02d21f921be01e912a90d3005c865486585fe440a1a9c43106a50506864814090c70374859485b8dea425a42cc59f22410abe39682ae90af1c9c447481b8b3e206a42ac2432179212e17d90fa8a5f1bec29748418e5243422dec59f0b7916ee2cf85ba86bf1c9c1af45ad8b3a16b22dbc59f0b6d07ce01781f283eb00bc0fa41f1805e07c21e9c03107a50f5601883d4811f00b40474091805a0242045c02d01150236016808c812700b4049411b806e046a08cc0370231047601b811c822f00dc08b40a9806a02a2056c035015902ae01a80aa815f00d4057420980720822105c0390415081e01c820683ef00bc0fb420d807208321f2c03b07c90f9e01d83e687c700ec1f145b98b3e16e23ddc8850f7520464428810907b2214420477791221dda404c89110951ed642d87b48eff216c3bf47cb90b61f2a3c5c85b0f151ffe42d88088ff321c43ff47b390e21eca3c9c8710f251f063fc87c0902b20f440a479b907a1e6a421c86510ad20e64328862906f21e443b47d190f21f423fbc879108510e63fb8438904f1fdc41c48038fee200a40ec7f7104d203e3fb881c901b1fdc40647f5906e1fd23e6c8370f991ede41b87b68f5b20dc3d6476190fe1d823fec87f0ff91d7e43e875e8fe321f43f847af90fa1eba356c86f0d591dde43486ac8c172164305477590aa182a21cc80f0871013e3bb804e8edf1dd4027476d8ede013a3b2c76d009d00563b280148ec71d8c00a47618ec2005282fc6510b3e417a1adc72706b50d8e393836286bb1c9c1ae43618e4e0d82398c7210e611ce639087388e6f1c8439b453f8e4a14fa2d7c59d0b5d16c62ce85b08797010c1e551098b4e442284dc03d213543e62d290f8a20f12bc8835025807e4092815c0eb20553f263948fc8a05f010c817504d8cee4132813c72d204d407611a901c9fff091c7ff421d808208721fec04307f91006021840087f7010c1fd43f980860fe21ffc04307fd3f160218fc48e931cac3a445f18e5617c20f5c5a903d50f3e2d383ce818b00f406240c9807a)) (q (ReplayFast.packedGroup 6 0xc146a381711afa35846b6823301b600c42ab809f00e2346426e8035267a35d26a3c1370806017402b8e151baa37f411980db00624d5c04f905d08c203ec7038d470cfe00dc85953578466100c0388d2909ba00d4706933da11a1c3499e5355873249943f6806100ba4cec99286490d661d0c3648b8f1aca05bc680828506324d4e089801f24c2027a5c7d3510d921acc0bd817119e235f414284e5063235746b684dd060e16ac6ba870d171d4d466f581711ac51fb6031933b264a1fb49a3934f87324cec932932504ce1cbc9a286c90c420dbc2d48e151afa4d3c1008dbb060e262c1ac8e20a69f385436485a90d660c1418c838923961fbc68a877f269b03549a5c06b01151fb6310839900c64cec93293250c9216a4133872f052608041829347026e1d644ff8e151bd20e243f693498fb240329a3cdf9268b1d644ff533b8b4a4cea8f7c5a923dd499632486b307321d0c26e9264a687037c0688d30a4cb192435983990e86139493253078aae0f6a932d3250c920e6435d86170c421b242d285a9260e0efc14b829301d2498404f8145003e01c4089919303f6499299fc6c90d760c8a983c399264a169432487590bde368c6c98d891b361c349838233081e00c409d86bb0d9216a4930930103f64cfc6c2934185aa499299fc62105860a5c9958305021e0cec82e87db00e2347401a80d121194cf63ed8336a60f362c6c486c90d66360418c8307260d4cee3ac85eea673381c2cc8e0ca66f118404f5335845a089c6d25333806200bc6d753318aae4802997c0d501ba342a996d2ff13f126e64dd85cf13714cae00b8051013d4ca64ff8d7ca64f39042cc8e48a64b1924310839907764c8e1499321867a4af298fc039006a348a98ec07101894c6e98d8de90446373a98dc231044e36f298cd3191b3616346cb53198b22163c71b531790861f9c1b0531580e23472989c2a11a754c4671e930f8cfe379291bc62d246d27fe2d289fea61b04c494e8d50a1d3185c30f84950912352c23b84ef183234f429b8d52941f06bc1924a01823243a428e49ff941e28042ea85db13fd4c2e4118524a613403c02992b4a60f16ac5c7529d827a4a72982c78501514c0e3bd81cea60316a4816820100be4a748f952bd8b524af297fc5a513ea173c4f952fd9a1a1c3467f52fb9bea1c347224cb7a5f232b42ed8cb6a5f3173c2ea8cae8f9f3fe43e752f79be237b42278cfea5eb120c1fd52f38b56364a978c13102314bbe06d90b2a5db00ec01b8d4aa5d7027c00f811294131aec36385069403169450485cf14014ba6032809520b94b9e05a848ea5cb4b942cc85971c894b9671e85951c6d4b8e2d48241040122a64548064a5c3117496fc42107b54b7611d8322a5b704fc19250bb8d761b2485d52d98d761b241924a0f8b4a280c50785cd14154b5e213921d09854b562d28999132e17344ca52d391261f8c1ae48578b4a015c02a85f28fd70e843f58856a5a3392c6d18173257235f4029900ea59f06cc19252cd9b5216ac6f652cba596367c688816f251e35e2965d2cb19ea05cc9478cf0a59705f40bb928f1ab14b264fa85cd13ed4ae672581732571486e076921aa5371dc494d5139a2720b3a963d02d05714b1607684bca587106c24952c18af6299295fc58118354af611f8200a1b31d1461390d8a57708dc10e52b99afa392c0be92b79a2a4ad607e92b380e64172958c5a5255f018402f85f2a55b03cc26152ab8ca61bac82752a98ae2157c5d352a7974a15945d74501883e1402952c7730a394a8e19c88250a414a863b787dd20194a7e306861505794a7607d8112a1130e2c7e745018476422227fc4ff0a021b3294dc7a103a94a660f081fca52f03ac04e4f7b854e3dea94ac2fb0e0e0c92949c30104c20da2948c14502252c6624f849b16314a3e0a4900ea4971b4c925528d8c8612e4945c0e908d54a2634c83c0a50f00fc01e81c0a50b199c83c524189963f9a8d3c4cb234d216e2cf885aa07704fc0964989a07614fa4c2c67320ed260e4c289892482260a941c6ef0a8a144c940c73124ff44f438752418ab6261a4c4d2411312261438087490ce626042ae8986a4fb16dc38783dd0a1e140a93dc6730be149e64048880a4ef222441c8680a4eb1a0482b8730a48349044c3527387ee1c1428150dd8ee24372938c6fd1fc949be2ed870ea4db155c3a1526b80e60db2809c5a520253f963968fe4a4d3095c1c68fdea4cf0e5418c5265843a0c8a924d2490b5d498e17a870906491f1e86087c6a4c3155c7e4525f8e1e497643985b6908f20dc43046ad90861ab222ac5ad08aa205640a8846a4b71cac3819202a4b3194c318849f0d01495e126835aa4ab1c1c36652378ca61bac2ed9237209d494e149829905c6027a928c3d7079d493e35f8318a487490c44a524d907a217a925c5db0b59492641e8874a34b43cc8d252479f96413a433c7c110cd491614d829703f20964015524390721a0a920c55f130948fe27486bd0e3d48f637e833f204548ee36c83790e6548e62b291e4a3171cb48c55237a0aa1a0291acfed196d48ce25d84c5023f039c2494107804a007c08f91d0820b041c08286cca42b01c4070809d013e47d4060843b0cee4852812c13d02261b9c8129231a0421b32917c671057148b6913876488df183430d846888cf11bc3098466a1df) (ReplayFast.packedGroup 6 0x10942fa401389b2139c366400389e603e408d4001807613cc009800300024f3aa0ec037026a1dc20f9c2270b56077c0f9541b8cd21a6ca0cc613091d505e2c6847b094d5056119941382761dc2a08c6450d35503e09d870d0a491fe601887f90ee2002600483d2a81b03ac9f2513f81ca44faa05c61d0c4e124a3bdc77b03ad5026076846124014d5e0c59356803b03b422f8065003a0f6aa03c0e701893ff61228ffca80b020403f8628a80703cc122869705d5500607884c4a78703b49e14097812e00aa9ffc0e709794ff6334843b27f7190c31450b9827e42e28b2c72d22c94fe682b8684a4cf0bd493353f78b4e169436386bb0a064fd620d83faa43b13a4373900e857f017490e42b7857e187415b4b218ce619d43368b20a7e7167c328906a8dcb409c37286150e854a7e12982d5253e0a5a9f1c6fd27c54f769ee8464a7e30df44d353ef911243cc2d853ed85f64f8a9f5c33d20450d761bb835ca7d30efc34d53e781d24f96039809ca7c70d1419253e18c5e48ea9efc09904b2020a888d11119914f76325809d08cd4f6e33285c4a7b30ef438f53d7a11a208c29151f7a3ee202a9eac53713a94f4e1fc938907f948160859204a7a301a49e8420d854e08329e8c0cd0119160e2c485370b054f3e3ca811aa79b077c10353cb8062103484653c9803205242138064a6074c0c04653c7883a01929bfc06d26fd4be697c9234a78b106c24183f8a787117c04f53c1830e07729dfc67909754cde0769336841b16d410641058e2e1c5408253bd88f602aa346c68d0bf14eee25c83da85371e5408b42918522185414d53b9823612441f353b7829a4dd292ac025043a0bfc92a53b5a18607529d9c41f07f94ec6074809e906b03a404e458581a611ec2c48537015620d42c253af81b2113c04653ad80d602329d5c7012411439e098818921ce04629d4c7dd0f2d4e9e3098492a74b06bc8d453a380d24e8606680aaa73f01c4070809ea73b0f0c27b83e2a737090480253998a6e06940bb895691db23b40325397884e14d2907c03b241d4e5600c8064a727005c0325391880e11dc253538f806e062484743c987920f6a080c1130dbe04029c6c03b07864522803c429200d4e2e12385f4a71319bc2e35387862a40229c2c31520154e0e03a80770c512096292882506754e0623d819901554a6611a9298a6ff11e4055537d833a477a502c1b3242926564d4899506f228121f2c3c30b6a0f929bdc95512ae15d44b2537981c202729bbc4cb0a194dd60748064890b12042428628a6e7109c2625371880a0f0c1f183d30ffa201a904c6730e910e6e1cd9208a6df13cc08c536d84da023a9b5c22506614da601c93678ede4d963ee8330a6c700e420585b50ede082e3db820aa36b00bc09a8037082e46d29b0c13101f206248738116a6bf08ac198535d843a008406041f58442077c0fa40038ffe423400183e2a537036c94d535b8c8611b27fec0f31ff94d66018840f21194d5e03680a88fdb1fb40bd817119e14d5631085a923de027c02d80eb04020a4a9a9c4f31aad4d4668585991a190cd609b83349c3338742cc8e18a69f4cf40b89338a68f163c724534580f24172964d2c913e5479e06791e6a67b35d42cc8d70a66b38540b88d7ca6634cac95951ef8c4247ba992c6bb0d921acc18c871f2562044a974c0cf1a610e263ab8388a3df0a648f78296a4cb19fc6cb4093889e036404950df8d761b240d9832a981b17346064b8fa66a437c6dd47ef802207c23bfc6950bdd0e263bf87ef07122e3a819c0e100e2030264bc30525392e3e324862107320a4c5c781fb0c920e649308111021e2f1e99592e8971f0e642d486490402016c02f935287131fbc364862107320e241b785a70c921acc3a1877f260e4cec9329325050a40cc9a88b8f09ba38546b28dab1bfa38342d5870d178e055c64b5033a64a0e2499d934705be4d3a3f7c3892676499499286490d660e643a1862105320a5c11e87ef269e13749ac47ef971e1fb66b2816f1a010e261cc86210c920e243f68299047a0a5a3f6c64907320e2402d86b326621d0a1c4c3890032005c1cc86210d920da40b543898b4e192435983990e861dfc983933b24ca4c9431085a904ce351c81980e501d60a64100830501fa417426e806707121fb409b87ef1c2a383420b9356a06719241cc86b30e861dfc0329331025e19241cc93251a8e169c35987430efe4c1c99d92650c4216a4133829904020c1407e814920ba019c03c83890fda1fbc70a8dfd1a0238346948417046600c406a90328fdf05ec68a8d071a1a33b420b823326791fb66f5817b19fd0e269ac83891c2a38344ff870d0d324ce44fc477fa676499499286490d660e643a186210b52099c02b806308061fb46a39355256a0a64100830501fa417426e8067071238544ff932d0d324ce21c4c72f07121fbc3bf93451a2a035404553599bf237cc4ff932d0d3216646f85355a6aa38546f592b526af04dc11986210b520a64680820101fa00b406a830520ba137403c8e0d1a5240ce386803520654d5631085a902f64ad414c8d1519fe080407e8233026e0c1482e84e509ba01e46838d0d19da4cf6018870d006a033c8194d478c424ad414b47ed8806018c02e933b24ca4c9432486b307321d0c31085a904ce1fb49a8813726aa0a5c14984e50402))) (q (q (ReplayFast.packedGroup 6 0x449428447cf85de09340f783610f9e0c32a9ac37706f62ae28f8c3a10cc2093c8f852d382a60e8c969904eaa6718cc3188accaa6302fc33b952fa10a189c15e552d8316423aa27c2c50cae176ca278682aa574074190552985de2e32a93c2f5067a0c8aa92c25f0581548ea4d9431a862525aa90c1991d9d547e331842f20d5529621994a4a96352c41b0551d85ba0adaa8dc0bf037d546630e8296aa2f191414a5515842e0c8aa88d5110781544e2e78858aa230b943ae550f8c8a0a5aa47c59f291d54362e791a0aa1719642df4ff79fea3fdc03255098ae229d2a83cfd525260872a82c3410649540e1c59442a207440c39a5501849e0d82a7fc5db19594a8611792a0a9fb094c33a82d5057a0ae48fa8211042e0804148477785de1ddc91d522f84a60b5491754fb8c5a210aa7cc39f284553de8c68730a9eb1acc80e8318a3f70bf48fd54f38e021b32a78c7411d410f2e286841d079553be7e587b8a9db3834a5e8e94a9d7199c2f8412d827a04b23d3c6591f991d7e050943d04c6416a179c0bf056d0bc617982f10ebe1e9c0f854e98afe3162a73c2530c8a0b5ca2454e584ae4ff2a71c669095e1a6aa70c661209d43e638390f8a58308d410e52bfa57e15fc96052bfa57e29d2923d2471101536ea6d94e10b0215e461454e1992215dc61f54df837e06eca6ec079018921f6219887ca9b72a5c53f857514c950a63359428a9b3167c219948ea88312bca2054d78c8612bca3854d5895e534e21d84689f1f165c7c754d189361954a3354cfa4f625b2a66d12f0231532ea02947ea32319241c49190a9931c048c154c78e02140aa62c12b037d530e2cf865b0866210a8cdc59f233553062e78c0ea97f1aec17d905b02c243240af905ca24f1c2489354bda7060282a5dc0891d3552e620b93d6a8db51b41b054b79676086c64f54b58cde1712a59c5cb0dc152c6303886ca95f1d7c3bc54ad82b2054c4f846e18dfa1b8419f871ea9570dc49e854a98fba1e02a53c6b70d7e1c7aa52c6631085172602080430b91528e10387b50f2933963288ce4a94307b40f5549f8862115aa4ec1e10439526e32885d50dda16e2a4cd0c5039d4c0e03580d502de4c0aa4ad4950a7d525e2ea86ed0e2152560a8907b85f641ea3b1c7b70ec550d617e9434a32f1b848cb4883837a06ec0598882a927022474b54918b3e196c421548f8cb641aaa46c6551885522e32a9478a9134fcc3dc548780e605aaa42c6770911520e4338684a9030374873547fa40a05aaa3ecf8728c23a5aa3dc62d0bb61a02a3cc4990d01492e925924da49a1a02302c53f0c0a21b2a3bc157151550c6102832d06450be617c8255286151d633a85f0a8e7054c0ac89eea8df008ca374ecd83323b32a38c43b08d551be013816ca8db1aa4421546b8c261a6aa34d379037941e6044863f04ed3b1676281a91dd533962ea868286db09741b64cdb8ce641e2668cce519a2173c66d4cdf8bb6337a83dd07b20fd519e41c86849e8f3c6c7a3816f1d195196218853ea8c70e4c832546181d6028aa2fcfd51675517632b8682a8b71be42e3506180464182a2cc04307ea00aaa2bc2390439515633a9078a083410429f545381da4f9292ed25d0e2151462e68ce2a89f49348d0480990122172917c21b245d46ae38391aaa89b1754667544b852e4e7c15b5449852e4e7c8c95447807e00f40df54458572426c16054439fbe18742f848738dda19442ea85b910e61c42842c6772109510621d8643220e4de4235543f8862182c42190a5105e0d4aa1ec073014146962ed86d30c5a490c95582c3112a4694149524f8d5e493aa1dc21b0e0e482c19185cb065a1c42a1cc25d204d50de05a848a825b03ec096543584b6085c0f554338c6a1b5c2d7543183f207aa98bc727262d490e329862d2556176c921542f8496446aa16c6370b3a07bc125838120d61ee47ec509d8ce2482c10d85cb213950ae335825305ae191415c902d052517ee44086030bf550a612986450c51509e010802502c90d8e3918661049e0e8442187e7105e0d8c355853ea4d702241c08e7680eb028403a926aa84b0e0c12582c51fc2446c3e0888ca2af455c8275423a476427c8cf525785de0dd492b538f82624e3a412c13b10494a8e09d92a29f9b1c8c7e6400188120002a0bc22b26c94e36202938ca6c7089c9b14d478c1e351a893c72d224d44a60219128a82b104ca0b535f882e5052873c0f921cd4aa6098935e841b089c106458580da161292ad06d24a94a9e95492a6a6ab183c9aa502581f64092911c42b2445000e09a8002a81f105ca07401d8842007285cc03f2171499e19e9266a6ff034c9bf536d81ae4db29c0c0d327010f9620883e4a6df04d49b7530d82724c328fec0cd23f948ae113922a8e3b091c38e51e98a8a47a2a10c24102351b961c886e4a7bf05349cb534d887e4f7a8e6c2212399492e316924aa3df183c8f7530582de4d32906c33f2419216e32d885aa37b1c1c8de51f9819a47e28e5c23d23954636317918c90b31bc442c481b8de2206a425c6fd10951f1606882d1260a1f129bcc07126f14c76070931ca83f1bfc40152618c8e49828a8c41922a140be20c902ea79f19dc05f82c09f9b167c7e69070a1530b5c8ca45fb9ff20d6a28fc5fb0bfe47c228dc2432151013628d804d0a3d139e07680a28237) (ReplayFast.packedGroup 6 0x471e1c583b105f626127b8c2fb0dce0cf41c5831890fb21f46464985a53a0c9243ed1c7198e05449348af50e5a1d3466289f90a9a3dc41b2838b171250b48bf8889110220a443e86af0d7a491a43ec74d198a15349348af50c7a1c9443e89850a7e10cc61d52478e061b327b8c74d198a540c7b851c7924615e42b88a9318da057c0b0905d238e49063719240a38f15e454989f90ae231b42ba8c3b0e8a49a4662854d238e491ca20875ca48f27e41d2926915ea2ff4a1e94baa38f33141d292690ab210ec26595d519721964378924713f2471c57a4f7199624a4c1d2926915ea2e24101838303de3dc2a16cb89074a49a457a85a9040632c40f78daca12b0e3c93050438cb6410a1d2c3a517120bdc64691590dce248ca819127285a331a1d2c3a5152642546638579191942561d28703152657b464643a5991a27e49348af5074a331431e87210a9a45fc444888110524254663927b10fa30ec2199494a12b4254afac575187542569348af522fe22244279095285b15c4636509582561c2488c84cb0a1a081438283dd2a1632e243ec4c918da1a9ca6493ab168621f461d43a5871e1d346638723212a2d0c33083a5152657d45c4926124d250b2afac2fb0e9a331caf9d52f2bd550b66468bfd08622bd44fc942d196139de0f78e76abe3155431d914aa14719d485155ef8ade49ec61d55ed8aee482461d55eb98da15c464655e985720b6c0918343064117ee094832a8a3f147caa885fb0e65579e0dd8079037d579625892e6a1ab309c86a55e385ea54ba84fd09f06c1496e37385f10c2e496aac8c5911f651f2684f955a83e310ecac8400784520b3c3e487ab0ee2001c0f8551f8ea62a9a42dc5cf10b551e68b081ed111243cca19525f8b3a547c42e9478a0d31bbc1f0865b24bd198e331854d086641a2448c6ef112151e632a9478abc3107c1fd55df8cba16da854c6452151547e393951eabbb016c06055db83c6099293ec6ed24f957661c5836eabaf092482d4c338ad630caaeac66f07ee1c140da8492aba7173c40d525f8b9e497aae8d5d1066151e62ed9478aba3178c1159432ab9f037c06c8276a6cb045c9b28796895304e406e84a8ab9b0fc4244508b826e075c8458330ab970dfc4fc51bd87ee1c148ad91bd025241caae4c627090e0b02551c5cd1545571e2e69584a2df19bc10c848f091202ec8b7505f853e417aae2c12b0e09570e1f8850cab83213c2db55bfa2b218743a455bd840a549aadcc6ed0c5e175494055b78c5e526c93c8730aa5f0cf4824550f8caa195c5934cd58baa173466a4ff389122f4620e83fc979f1bec38f4bcda10650025e2c3d109d12eee172950e9753040c0b6c07902d92e8637e871e90ab2eecadb8bbb10aa2ea493d856317412c5e09083430649215642a8bd129d62c5a5d8c54522c121565d8855f177503be09587090cee02fc7f981bf01de2f1410b821117964744285850700fe0fac36582bd10aa0c925e5c14d00ca1074213848a978b411483a93cf07e2097c8fd40ef817e19dc07880ef2a5d2c5e5e58b170c5e1d345e74b1797761d345e7870124122e8424d8751179a2c5c36895b9111220e434085db178956e63988545176105a62658168962f193cadc8b170cc217c45e855bb804200940b555b997765324adbcbd10abe2ec290bc7930f66485aadac069015156ce143940cab630a0c94c55af828a403aad6c43b095e1192ad5c0a1287a098c1b755a9803e016408955a78d164e0aad2c5d52b0d568ea1990eb22c156862a881572b3616440c144598a961162acfc4311085543631c950ca9eb1b24a7a54d98e4a5362a0ac0d3282916160d28584820f014c083550b8de2542aa6ac64329a952fe31094bea34318e48d0471d88561c72aced00500ca00f4245522d807248b29b4c02f26d155ae16a956a8bf3016c2fc559b8862150c22b43098c7246840f78308ab3319247e45597a9be03940df559586ee0dec55f5593872a3c72303c82d106621b4852860706c156462578488ab1f191c903558d8bb6561aac5c0bf1ff5481e1cb9206ab1315ac62155878caa126c34055858ca21a02ac1c5db140d474e8e98712ab030d2c80f555b849e0d6aa3dc655093651ea382c7052ab555fe875873081eb02d407a557d8cd21232abdc49b0d0955e632986808f8f1f1c1674c11893630428c4c6692311280609a8a00aadf1b9c27483d92add0d760ab835caaef1fec1e955758c3611b229ec6a70a7a1c9c1268633108555ce0a98a84aae30f4428784e8a4df1b4c93751918e524642ab7c11100c951261299448aadb1b4c31b85aeaad7094c1495569817e0b54ab3c67723255596129866b05ae0ae2ab1c5070e0a40baab0c5d510b5557e353853eaabb055ca32c54b28c918160ab8604aab70fdc28655598cd2190c25783b50d35555e64e91a318590fbe2f387050cca0fbc2e2555581720af2aa9c6250579554628f9156a32319dc8c8554f84de05ec4b9554d82ae29faaa5c37b20f155260ab8b78a497176c92550a18cea4282aa3c62f0e615516121901eaa870fc41e7430b807e00f40db41d38616221a0e8c1d1008e074aaa0c0d12165547e127951eaa7f17542db553da80a05aaa36c37b049a18cca36553b9fb64aaaa9cc62d058a4684880d101223552d638394b4a76301cc9d847d383de46843e9830caa6f)) (q (ReplayFast.packedGroup 6 0x1b4c2e78dbb03de2c2c8ce838917a6284c67482ef25a218d42a09120816f2d3405b8063083a109c21190cd1552461c66989410b4a337435d86c9064a14c462685cf1b4616ec71050cd99a625042d28cdd0d76185c30f86210d92412496c832318fe0494836905d01720af424682d518a240741f08db11c6a16ac7114b4da30e334c49e8941127e169466e86bb0d921acc38f8c4d0b9e37e46d18e49076a04dc1928e211bd208bc2dd8aa9209231fc28a8513253516ee0cb818d1a7635f4154c103268902de4a086bb0c2e188436485a90b4e0aa499f906d064a050c03282db01620af401580b3016e04a45548c510afa31fa1d4c4fb09110aa61b9821f0a1e461c669893d127e169466e86bb0d920c8c1028211046a08dc5a6865d228a31343ab8cc319d218d436b8899111243cc3e1884f0b7617441d482a9259a136c6fa854519490ea66698d810b5613846c942a9826e40d419c81c7019e036c3ea82a905561fc412783a88b7737e46d18de90b5a16ec09b80db2199451637686d30b9e45142dc5187876e461aa7dc0e30579461e0e194fb19a6188436486b31fbe54bc5e98c4d2a6e172ca9c838919d218d436b955b063207b42d787f7110e461c44c555b8c42183c97183bf052554e62e58cd30b522c2c9238639232e2e5436d82ef06ea1f4aa9bc1c329f654bc62686211fbe2f4c66989410d761b24359871f0eae0efc674832320322c2c80e94f506fa36ac0f78b94a0330534310860f052e40642989374aa5f18847ef8bd319a6169466e86bb0d921c2c2e785ef1c2a541c1c48b0b06ea0c8ca7a8b94aa0f461c67454fb99a6169466e86210c1e0d1419e85ef189a4af45ca85cf1b76368c0f783af077252ee1498b0aa93f34ec71082a31bd152562d2805b096a17ca989d3131b9d516621384c2a85b092ca9c53c788521a925c8cb971722173c5c9518b942e281c2e78a0ca2331b9c8c550878baa2a92840c66b2095137e84082fb210e137c1d8836a89bf52fc88c942d04321c2417d90c9224a3f9c095908702be4f1ca2c802b09be0f3c31383b11fbd142e1f585270a15520e2658508a157109c855542da10e446411c83b12a0d506679a8f4504da39ca9e3c70904325164a9b53a7805208641fd53838c1a5062662c4cb198945a68bf90eb2a1944860e98738a14718ec36885d524ee4482849c60d274d41c636895b8a09f1c2482750678ce610ec249504f8996339a821c669008600f421d909290ef1bb443b46ff8cda1bfc2e44ff7883a109c2444ff1a10a225cac54fcb9f9615947e6c57119153f2e635855f18bd339e01f80430a19331e2c68f54998b1b7c7f34cbf813e028c32293829973010c9e34cb188760f5caa14ca199422a1c2b68ca89943157c2b08aaa98f719243a14c4d994232c41ab855d189a4eac2ad8c7a86bb0bbc1ae4cb186ae157c67342ad87163f3c7ef80fd23fd0aa61568603055132361be824d07422ff6330869c977f1964126863f1f992e262a4912095eb18f41c3873895271af43658b1693f318c432b82c5290641e244bc41b07f90d5e1ab8c8c8cc71bd482143a5843247721abc3a5177e198c662835707322bd41b989f902ae0e5c5c48cb10f9f1b6c3e743578cc633145498cc724c21d645fe8cbf0ca618c44fc84311526331c1d28bbf0e4e0d5c41881572aba152c44b86a715ea09341bd943e98db110c05d849298770ddc0ab916896871674a7d4a938cc657da491c59d0c6a419c44c476b8ed60d8244bc35710620e945df853f0aea1a9c2bc8c3b06c62a4cab48b428cc7197c4fc8cb1074a2efc2ce86350dae49ecaf78c3b18da198ca648b428fc303b480346a58b4a17d2350c63b0a92527a32fc65f0c6a32c232fc3a5177e572c44b8cbf198e0e945df865f07422d0c3508cb921460e945df83a1168619ac16e83a3152622243528249057a02fca5d46a58cb2167c1d28bbf07422d0c33583a315261c9c4918843292a10b461d9085017e12cc25a8ff68d4348bc383920b04362bd465885cb2a4e22645c4888921e6468232fccc70d42197c61d8659197219845a18fe92bd51a8666383a5177e1a74127824d16862bd435288811f9641c49178cb88d3b1f8434e86a11fe11a76827869d0fc1225e39786790eb91a964fc83a5177e0dfcaea4357874a2efc1ab8cc52b960d5c662888b2ba90d5e64683a5177e1d34663835707462a4c1d08b43124615c463680ef2be90d5e4fc874d198e50b465f889720a241c43798cb918da0d5c5c482f5191a54bc2bc8a9286af0d5c3f483a5177e0ddc92b955b15ea48bc5a14357874a2efcaf983570d4a331cafb83a5177e572caf9d42d2bf61a8444595f30e663312af9d5f30e9a331aaf9d5f9074a2efc1778b8905da0e8caf98a92abf732fc3168cb0abf31a94663888b285a32fc35095ed2bef1d3466255ed8c5e1cca352c6a5285a32fc44b9050abab2264658516382ae458aa16c8970fd20e945df87530eb2331c662942d16860e84a7086a52b96556aa16d42d15ea1d4c6638897074a2efc9178cb920e20e8c5499569297730eca4ac575191950b63ac8cc511160e945df863d06fa428e39b89f90a9a323243ec25321450e9643e83a51f9d491e12081fea38f0c04130907e874b0e2c5c4838f198a49a457a8fe111023f2c43e83a5238e1afc374907f04ba2d0ca708703198d) (q (ReplayFast.packedGroup 6 0x185c34d86bb0d920edc192833309ce4a7409b830506621f6c80c85ab1bb609b46835019826e08cc6db8da70b621c3406d894726b1074e46583bb03a6233430786210b4a16a41a0833d076208045c88293169a351e1c190fe969b2c3c2e78b0892831b1c359854109d1074e05b875b03a523ae2d3842127760d420e9c3bb1196169466b86d10c1e0cb431085a906820cf41d8820117223f7c1498bc916060de417781d31fc123363ad80b6919702dc66c85a519c6173c3ad8cea86674bcc6c04185a672362a05bc5a5016e061419991870eae514466c43a9860a54ba199c3a906651fce2ee8b1106ea36aa2efcaad1432071466443a9860a0ea4a97433387521aec36483330bbe1fcc12283b506462504a7a47f387524cfc95885a50bde061435d86c9064608ec83687570e3217cc664842926321e2e5a681dc8bbf16942f781850eae2e62199c3a90d761b2419985df0cc70e5c4c245df8666061405b86170c422e641ca8b11076a37a41628b5105720af480e93791b7609b468a43338752061435d86c90b4a16a435985df17320c6433181fb268206143108fdf17b238541d490bb1a8e0cca331c3a90d921aec33145df9c2a18847ef83a90d761b241c485df0cc753d419145df87122d74aca899e87530ec42d283450bde02dc8c3833d257a36ec0c286211fbe38541d483bb201638846f48d7d04d60d6456545dd99b207bc58843a99c2a18843078389053225345ec92b5066738841ac8d7c838f04dc06d9034830b02dc2d281852afe541c1d485cb25b217740e38719124e32f4328929d01f60c1496e8e291be61c2c31786c70d6651343418681045e037c19984e90fb615049e59161026e22246cd90f3076e50cc0f69324838f0ea4a838719016e1774abf83a925b24cfc95885cb2a0e1c2c85d81850c5e16946f9866303ba366c09b85df141a233446589650ca2071ca2686810d06128c86845df83ba366c36b862f0b4a154c0e29161154a222432890f3107241642d6822f0bbd198e36485a5030e3f5c0928e1d047641b42f9829d08520eac82e8e370fe6019c05c84a50f1602a469a45df8b4a07746cd81c9038a072c19c88eb154a1f6c32893cb0d011776abf83a925b24cfc9589507030a02dc31785a5199e281ca9c8651196a154c39b8889109e198c54f81dd038a1c646cd43a9aa0e55fc05b862f0d761b242d286b3206e4064adc83a9199e54e465a86510aa61cdc444884f064a198c294812c875302dcabf9507203256e435990370e1642ec0c286bb0d9216942e685dd0bbe24dc49c8cbd0aa6458444583250ed203ec26e83a920ba37d455295e1026e072c81a46638b4a333c85d86170d9241247eb812518ee081482e86f50cc616fc62183dd18d9578630b861f0b4a166c24a849b1896575605d848e8753185c30f85a5038a166c24a849b0ace312c1d48c78ab73169450685cd140d40663599037203256e44fe55cba05a0c8aadcc4dd1c9615144f850198d6640dc85d90191b46137495c50198d6640dc85d86bb0c421b241db83bf1fbe3854191838706fe4064565557f8e5e556a0c2c72f030a556e1a2875caa6f55fc2d64185830a143ca8392dda1761aec36486b3206e4ac499f92dd2121541e397875c830b1cbc0c292a38e161d726dfc33d25b10616287872f0d66061481b875c830b061436b9537067a42ec364850f2a0e02dc31786bb0c2e1b1c31085a50d6617bc958933f25b203ec274944d20ba1504398888921e616bc2d681ed081e465c1da83b7064608ec83685f3057a02f421480b9025a13ac6df86510caa312a6dfc1ed0a1e1a0434180df04524a8c6c485991b7d06162879507016e18bc30f860f0b4a333c50386512a7232d42a987371112222c41c879b0d02125424f8599181211a40428184aa7318841b9837f1fbe2f22a9bc72f0eba0d14a97d29d25b1541e05b86b30b9640dc8c354bb99de35342278d48a89b217c3b388610fee1b1c35986d722c216b45e2c54117894c3e9878e4aa68b08ec8364dbf9b5237cc6c48df1005e04e420985251046423401d80391bde36fc11d9004a67f1694988c05d00b617ca95dc5a50b4e5782932c6d720b1461e2d29186a33b156c64d5187a30e176c2e68ce0a30f1694a268cd6a28b16a414190cd847a07fa5a6c6170c424b640d982bc927f4c44725493d9b4649946c243099b7216ac71540b799a6169466e86210c1e16a48c380b71fbe2f4c5a690cd127a0d0419e8309040252ea49eccd3127a24fc2d28cdd228a37ac6c58dd51c2a08cc09b80db0b9e174481a5145a28a2e541ba837916160e24674514599a6169466e91450b9e31343ab9506a28b0c146d18df91bd204dc11780db201a1f6c3e582d306f6284a866d0cd0c4202dc7ef8bd319a6169466e86c90b521acc16c82d503fe2c2c1848319172a0dd487f50cd8c4202dc7ef8bd319a6169466e86bb0d9216a48668b0b0612448695d832286130cb41a2833d189a2e5436985cf06ea0bbc18450cd969a188405b8fdf17a6334c2d28cdd0d761b241c482df19d241b41919527068a2e5462683790b9e38525a6c621016e3f7c5e991870d761b242d285ef068a54e419183c10476250616a906c816f169405b85ef068a461c35d86c9064608ec38c85f3198610a498c40b786e6461c66985a519ba1b2405b832d068a0cf462692bd172a) (ReplayFast.packedGroup 6 0x18842d28345067a17d49e392bd08560ec43f98fdf04d21fc495e83b11b561fcc1de8d8b267232d45c681ef15f109a600e833d17324af405b86210fe63f7c13441c7803a0ec400e81c7016e18843648e150f964af46dd87df26120dbc3f987f10bba2e623f8c7f121c51fce310860f20791fc61c1837d16b91f7e0e3801d257a36ec70a86210c1e345414c827116222afc7ef90e08f970cf400e411b8b4a091c08d45e19a0237f42278e068bbf33d46c2826d1b010c4e0ff8313052d174611d821c860f36046c483071b15117e21586a4875708dc83643a980ba016c35242698fe62f6200ec269003a1aec36486b3064a0edc18c929c84d31aec36485d1016e174c1d4801d2176071c1348b991b7e0eac13490bb003a1b245cc80b71b7e03ec82e8f7117b2174c1d486bb0c2e18842d285a908be0c8c11d95550439117e50c8aad02a6177c6c08d851ab209b495a8cf484d30ea422f8373003a071c13445bd9bca36e41368d108b7337442f08da884d318f413390bb016e19e435d86170d8e188436485a50b521acc192832301f616e482e875b07561a4c11d86a5043a100c212842b053a0af4274937901721504096873709d6222487987bf0b7a09a46e885e184da33fa134c269026e04ec6cd42698b7609a419845bd9b6e36cc6c094330b3232d22ddc22b045e369a134c7db0fbe1f2c40e85bb045e0b4413480df1b6516ee6c28de31bbe166428e426984da09a416895cf1a150eae1338df91bd236ec6d18e21026e403413685bb0faa34543f89379293e0eaa2dcc5a50b5217821d4c45f003a071c35983a9119a0dcc49885a516122c0c05b86bb0d920c8c10286d70c6a1d6c44c8b0f15f2222444386ed21e6213c41b870f0e2216b42de85b91122145c09d95d10786196c3ea880507c524c635d86c90d662612466cb9924ce2c4232fc2dd2101178617382dd0439174664b832488bf1b2435d80b70ba20f0200ec6bb0d92572c05b85a90bc224c446690bb038e02dc33c86170c42183c4998df90d3637a470a8d47045e04f407d905d126e00744a4894b199233ac49c8267052e117c32f80710806392469d85192a8124e635d86c9125d007685d86c90c1e02dc30b8d47027a1a6c0f686bb2b4624bc310860f03f60a5c32f801d128124de49c8cd89267188449886b3119a42ec363860f0b4a16a4a10924704824b6414b86a501f610ac82e84e901321562498c6bb0d920e54497d01d0645232e35d86b30d261c7a32fc4270292117a2ebc22f01b60b4a0e3c0b70eb6071a22fc6210c1e0a5c0fd80ed00c9117622f83da885f16942d384fb07f9074e6d285ab1b89071e0e985cb016e1aec30b86c90c1e071c32f869b119610bc2138cb508ba2a7c2eb893302860c922ebc4b52b1110be2e5860f016e185c32f869b038e1aec363842f083612cc65a8c430ac6140c63b442f9196172c30780b70c2e197c34d81c719ae074c65a842f0e1a144c63b8a092172163c6c4442f816e172c30786170d36378c2178937126510be2d28ccf0bb2175c498892f016e19e435d86c9025e25146cd80db22620a7421749458d761b2496d49379be6169466785d90bae24c449780b70cf2032c07880ed0972366c6868c09026e4bbc49b8089211d232e32f81c703a6232a49bc19b1c39232e0318cd71196117449b4939aa72281a49bca9f196a158464d48cb816e172c3078617196a1a6c49b88cb095e310c2ae8c9a926f017c35d86c90d660c9419180fb046a499c08948cb98122c0c50384e701124bf232fc1d30ba602da0e3c1d3016e174c0e345e1847a0b940ff45d38d761b242e8c2e705ba10be8368322838f16940e988cb0b9602dc30b860f0d361254217850f084e071c2a0916111161da422e85d30b9e197c55585d10b35174e2d28cbd0b362a942e8c1c52315117635d86c920922c5c29a41c78a1e172c30780b70c2e1a6c24a85a508ba02142f085cf0ba617444a289470cbe2e448b08df51bca222c3b481c70b35178624a86350b4a32f47f191611112204c64f959b0aba303c2578c4a88bb143c2e5860f016e185c34d84950dae19e430f85a509c211b46f5845d0b9e17842f18937127232f47f1912b1bea34446f2888b01ae1da42cd813725de022464f8561211d117636b85a519c225144a3865f0ba61744895854f111637d46888de50ed2035c86d859a885f02dc2e5860f0c2e1a6c2d3842f08420f6c22e845f169a173c97d8fe38b4a2e4465e4b4d8b4a33844a289470cbe174c2e88b4d1723154c8c54b4d9bea34447228de50276035c81a442f816e172c30786170d3610bc2578b4d0cbe31542ae8ca8969b16942e78cbd0b4a312c2b193f718f110be05b85cb0c1e185c34d84950c6a42ec36385a50b52169c3598deb09d22e445a685412602018c2599161021e0c5c0ff8889248a204c0428457085e31542e78c4a9bd7530460a4b4d8b96183c05b86170d361b5c31a90bb0d8e16942d486b309d215048b0888921e62e440f685b1006210446a380fb027a4c0418b918b012a07fc5a6901d09ce087c1c38dc11bd634046ea8e0d0072035c09d870d2069025682e860f0b4e491404a8fe29a8f47cc6df902c97231acc35d86c917222616933898497231acc36384e90a82458444490f30dae18d436485a5169a406418c8d47172140662d28b4d259a08cc2e5860f016e))))) (q (q (q (ReplayFast.packedGroup 6 0x152c6144e2988f611f4717442f883a10ba712c4f321cd388e35d86c7007e010c2844dfd807a46126f6c699243d376e8da930a9b8b05249cb4cb78b4a32da6b6c0fb20b92ffe8f48bff1ad926e62d289b89b5f165c0be89b697ff151c2a58bfe9b270d5c2a28547142935b68f489fb0a8626fa3dac7b50fb5352634985ee9a5b1aec364918e9a0f11842734bf393de153c4da496f8aa2154c5f948978d660cd61db874284d3187c30783351c56225c6b6853712de341c236817713ca26d42c3858b04d2153c7148d9301e24dcc3ac89ee92df0cd471588971ada14dc30f86c70d76183c2d285a90b4e25bc01e807126f24e7c015838908ca03ec6a49187141e143420d92f4941f31644ea855318c525be44b8d6d066a1aec30b861f0d8e34b45078471091e124c076841b0efe13ac6d78d4912de141c8f3814903ba364a6d7c6c70d66369621784e8941f34b419a86c70d66283c94e84e91b4a11ec23e8e251c46109c2174da5866a38ac44b8d6d0a6e183c61489c50aa62bd69038c30941f225c6b68d2d034a0cd471585370d8e1aec2d285a71a92461c4b78a7f14e61624283850d1c4a109c1fd496f8382225e30f86c70d76185c07e88cd112e341c95a8073007e010c673816b1a92124c83b9187184e240244bc8cd010a225c30f860f066a11b46968e2b0c2e389424782690b1211ec5ef4897919a34b406683351c56225c07880f31b26376c0cc858b02fa43843c3878521821e748ed81cf026e37b244bc8970292403c18284270c3e183c19a808508da233469680cd00d238ac30b84c5097a11c42498043085e35240d480ab0f121e143ec879d12de364c1de90a71bda283c099936b1b8925be2c5817d0262073a44bc3350b631b1c35984e8866b0cd42d8889701fa1374a0488cd1c52341c696858f005a00d40668d93028a03c41de81dd25220efc6f681af060a376c09d90d12541225e19a88971a0e24c6076846101460e242ac489789ba02146b685b1066a1aec36386210c1e38a42c788971b264b7428383b7077e37f46ed829702ea09bc4b748cd807a369244bc4eb09de1dfc71145b189ba38a419a86bb0d8e16a42d884eb0a0e339c9fb8503027a03ec24183eb20ba34b401a88970712155c2738d07005a033449890b903fe4e4c6c98daf01e6525409c8ddb1c5a08a446692a49263016c3ac84c4912f137436386bb066a16c428193f7090634b401a8ce70a0e03ec82e806707d611c494e813d09d638a42ac84610962441c6838065005a033444b87890156061c0cc91731b25225e2d28821009a1c2c2f78e2d26be0d2c6f645b19c5215043bf8e2309de275c633889718de156423085b115b62bd40f6893095eb319c31a86d70b4a31a4310860f05320a541b98739111243cc2d685cd0d3231aa2d8cc670c6a1b5c2d28c690d761acc1c38af51bfa222487985b10b5a07bc2e585cf16da0d5c18a871e912f275c1c4855709ce1404683477f8b4a169c44b450195b602245f34335866a38942c6877e866b1aec30b861f0d8e16942d383351b2605142808187210607740718d2d091e06940d483fb1ada352407e84dd0a0640ea280c3351b26051435d85011ada403c9f58e250c2e187c01f82a9035e34b4247847b14c91406712815109ba38a496d8501103e1e143c792e11a9200fc07d92dd20ba01c40338d2d01a64ef2970c0f9230e046296ec145007e03ec89181b301c6077296dc135027635246f690ff867a4a7219ac33502721dfa19ace25066a35b40c780dd03aa1e8441085010eff137471445019c4a104c28e91870a0203ec6a445018c2e187c2d285a709d6461c2778d491c4600fc09684012baa417219ac0dd09ba38a409c84130efe07543d087d910424b6c18283351bda43fc9908daf26661dc4292851d044208b438584ef1b8a38b42808e22a5b74a746a491870a391dfe0ca81991a9234b401f82a8866b04e41988233045e38b46ed877f06694b360ea93490f41283e35d86c90f16283c8b9478b8c2e188483694fb0d761b2496d878aa3db08dc158906c811701ac06b808aa3b703b40738d071a5a476c034808aa3b716a4133826d23da36ba868c4030d761b2436085a50d6638a42048a0921a1461e27585a50b4e13c427b8e2917a2388a113c039044e1db287fc039006e371418d8d48919b100c466840b085e388a3bfc70b0b4a1dfa871c2450d2a17ca870c0690b4a169c9c093a11c4a11c423e93f51c4543468948e22a11f185c31082bd2689420606780db1a4940f611d93c6a06b173c2e68c4c9b7f36fc80cc1890316345a7f1c0fb1a893886294871e9c331a0c82b95ec9bd738646c74dbf9a7e067468e4da58b52169c03c80fd0055351ea56947712c933863ce81cc97232d345cc8b5d06fe267a5a6cb4d070a0ddc5ec4b4d94320de44d849859a86355c2da8d4a929732d42e68cc2926f24dc7174933926636524a4c471205d251e121861f0c1e11ac075901e928b251420b84151c6d25168ed8e489283102c2048e489273169c97049379c8216d46e449339b0616d46d149318c6a1b5c9f79160919b104420b8e288fe7388c2d58db08fe30ccc6d140b782be058482e401d816e1d6400e47df8f8209e23e5c42b048a1a922eec5a9219909a668384511c49091e30f860f0b4e4c1c23583da838f36141358d8a803b00740e38247016e) (ReplayFast.packedGroup 6 0x14bc85c424784d210942d285f3115a169c1ed85cb0c3e42449ba928d048e15048ed420d814a185c3108245047637746e382bb054226020cec0a50c2e187c5ee848d1c6a16944e589c90b9a173c4e6875b139d02be02680a504d2185c30f85a507ba43a410680af033a123472089cb1392173450089cc833b06742d3842107b611148fe81872541118e84786bb0d8e1e320cec45d014a0efc67e819d0f0e118a3c6c4e10a051e1e09f80f121a1118e22e8cef07ba185c30f84e11a1a2824279849313850676068845d19e2118c677819d26fa1e243c98dbc88c7029401f80fb224502be1ee8425015e0334068846308ba1ecc67e40af8b4e10941ed844507ba1e1c3be878927a2118c49c80f108ba1ecc67e878d015e37260c391e68f1b0a74150934519f5118e2d3842507b6029430b861f08c51e1e2d3842507b611141ee8035014a185c30f8787030e47f48f48463891a342c2318be1115a4dd4122823b0f1a377c1508dc89b7b03e49b792908f0f0f740528dbd1bb21e1c034878d254324e407891e68f0f02941ee8dd91b7a169c21283db088a00d40568787218202343c691e988ba1a4c21285a50be644ec10f824119fe33e401791e92523138468651e797c207723c6c5a7084a0f6c30b861f0c4212346858463115a2f844c0878d26e937662128af49b7b109414e93451b7a37241508af51bbd36f62128dbd0f6716943d94dbd9bb20a749a28dbd0546370a6ecc2a1054e479c34b8dd8a3d31024a0951e7884a16948658dd8841b16942d38d97084211741ed8cf5088a00b403480cd011a1df43bc8785015a0a7410693451b060a846c287b38d2e432a106cda3041a13846cd420d88161ecc01a935f1b124c846c0822d283a34fc18d8d8f041a360a8edd0e313a143a630f83dd0c2e029424a848d009a1aec30b89c5138e157c71650b9a1c2270a7e8ce4509e6354a700c37d0e7123ee4d980a30a920e244e848f38cf217ca3c6c23b0575013613488fb009a3564479845d1b2e13946cf84e10f1a11145ef91e71b292f7e0528bdd8c2e187c2d28c188f1b11746cb80a50c2e187c2d383db00ba1064051848d1b2a0e243c648f39ab233d40bb84e51b3d013647d8269009a139405285a51c0240bc4798057084a108c89180f701f6018c5ee478d88f21e325eec3bd076e0efc3c5931b17ba33c46bc81811ac92f765ee817902ee3402500c6170c1e4fa2479c4e10c1e187c2d383db08d603c45f085a51c0240bc01a80a511e6015410f912301ee03ec5008d7519e235bc69e8409005a033409a87650f1e4f049b74a01941203c45ee817719de3424686819d09e61024500854709861d645074bdd806a38cc6888e451aa600b40668409033a04d4897936e91e7183c30f85a707b611ac0788be10b4a380481790b917be01945048fd121d238cc7228d5309e62f74480815711e543a60bc81771a020c5485d4fd1806a35d46788d6f1af234f4204802d019a060409a84f31aca240418a83170a8e358c6ae822b25492f8636385a700c2017c0298059029a2f841ed4e018c3e185c0528107092530762a38a0e820f188430f80830d76183c2d285a90b4e010c20c887922460f6c23584b1020e07742708126820f0534083404d814a09a430b861f0b4a11740268c19891e40ba026c8fb00992f86ab78bdf87b205149ca811297bb188436495d88f1b1e345f0854d17b91e362a585551861013630f826908ba185c052848d1c021aec36384e109ca140c8ed8fd1088a2f7c60c82690b4e0f6c21281a526fe1e243c68821104e013472285370b1230a2026c5a509de16342c18c1d183e01342e78e4a97bf38bc7188e330b1a2f7a7e8c6c70d76140c30f8617014a12348f48e2f1c6243a47e89414a3d3479c60cce371c7a13bc29b8c18a3cf0694069937f0f1a203ca0a93910b1239128edc6c70d76140c30f8617014a12346ba8d6f1ae235e42778589183543a606991df26fa061c09690e89c0311747008d71076e381c0bc84e51c7938062d28471205e11e46b78e0108c638cc0bc91da9c0303a42d383db0146027c030801f09ca044c7198179072a38028edc3b71c0111762d3842108b9461e71984f71aa546161d0801ca1a7434c86c50e38dae18d4a9b50e1a1c213bc2788d4aa1c338c427b8d50a11f04fc9d25077807e040c959503b829a0772715c0e903b92bd62d290e2955f1c642f748fb84d2139427080a50d76185c30f86c70b4a23ec6cf8aaf028a03c457a849321a2141c43c4af5884203c42708e450b4a40bc9fb8e3308fa13bc60c84c30ea6309a557c61f09ca029430b848f09c21b1c35d85a5205e140c71e8e450b1a40ea47dc0fd04d21aec30b861f0d8e2abc95a80730086339c9e1816b091238a483b88f911f615c400e4aaf84d238ac21084e10b4a2abc81793f715ea11f46ca8e3101e2161c26190d90ea60072557c4210b4e0f6c2708035014a1aec30b861f0d8e188430785a5092612c4021887909d6141c09e929d00ca087c8688d9b19ea161c01680cd0302362c9c283171b1204ec95284171b463ff48478d85052a177c15d8d8305422aba868c1af03b92bd607e93f72076161c57a92911b3540ee35d861721b238b63a4801c95eb150430785530a8e2bd2715c61f0a8209a427080a50c2e183c2d2848f08d640bc7148bdf0b0e162471b4bdf97be)) (q (ReplayFast.packedGroup 6 0x4b22ebc5a50d4a17cc385867910c5025e0a884090076013409c85a704d210941ed844508ba16942d487a510321a942f9870b0cf2175c01f80fb012e424240cc21f04823ffc6d947a5881200ec02681390b4e09a421283db088a169440f86790956218c40c880f0e1620843d285f5284214740e7821f09d613cc0c38771025a00bc6a0481f881200ec09c85a50be617bc10f82410e16149440f882310421e14846922911fa00bc69048eb8b4e09a421283db009a117497288eb256a38946ba4fff805e4372712c04d1c8a37ce0b98dd98a6e279247ec18b26fd23ae71b803d0086215c8218d351c6211e447e45d790c635c47178e251a99046e21285a5227623ac08d43398b4a36dc1368dd91be6175c19c86790e1617ba6ecc5a51ffd22b649e8d151a1a344467c81390b2a22b2058c04d019e16941348a0910f225046c992ed08ba24f40588d151a1a34446778d0919f2165427988ad845a4a92058c26908ba24f402680cf0b4e10841ed84450c2e16a49e8877d0ee2087c5c788ad008200ac03280f3016132de2d282690842282443c894125da169c1ed844508ba01342d49321127a32dc01e80e7119a00ac80f8067043e090c6c78dc981b6035467e4d8f9b26363c3b690c1011a36f668685951a2125064a08e31082e38d26c9c139026235426c7d08d0eda1e8c86081cf011a33bc0c48cf0996f24f49768d3b1a6a34dc6908ced1a2e34bc20b81390b2a08b406a8c9789e64a9260cc67f1a4a11e46ee4be1807600e46e34bdf9c82114468a4bdd9fa238ca573c45127a1282e09c8981826e37ca49ec02f005a33e249cc035009a09a42d2818b0f56073c14e879d0f461e148ef8471205e22b4846802f1b664dfc6d848ad843e41b45c747ab831652649ab433581ba4ba20a7cd7d1c82355ca4080a59c924d4c71a40918d761acc38f92fb261e3132026c269012201340528be101c607740d98d2c820f35d46be870d1ac502962728268809b0294048804d020e09a20a3c5451321041e2d284e11a6a139408388791a5e13bc0a74107828e051427085a5066a40bc5ee845d1412434408343358d761b1c281414f89ca183c359833509c2139469b8d351a761aec35983bd141e1c7c693870d1b25051e2d3805d1159029613480a5084a2bd40a386bb0c2e188436482bd268a0c8a052c269012202940a7423f8eb617ca0a7c0e3007a109457a85a707b6187c310860f028a1394848846b26f209041db8292814b02441348425028e1aec36386c90b4a1a4c3e285f30bde08ec38c8503014a0c9a048c04d04d2024468e41478e36046a048c5a7012210941ed803d0c3e183c2d484e109ca366c0a38d9708d6104c0708071005603dc07d810d021e34fc84892e3026a087c11d82451b02360c6c2802f03be037c91641478b4e02442728d9f119a35642708d9b084a0f6c22285a508ba1a4c3e28fff0f6633d42f98d951b1236144c08177043e00ec204813b17bd024601e823f0842039c048954508ba33d449c8d9f119a35640bb84e11b3616943e2809123da24cc6d186bb0d66362438f870d1415024622e86210c1e053c14a85df1b4616943e284211272367c07384e1119a02446ac8d89028e4044499853715cd08fe6d1814f1b0208b4017803d1b2e10542708d9b1832361449e823f01be32dc3d5941d1a7e03ec82e80710bbe0c6c6c18c97239932de06f881909ca367c2708d9b0b2612ac2228451273e33d260ccd97007a16a42d38c1901b233d4038802b01f60eec96c4c19829e36048f68d8303be03942708d9b119a368c6cb8415045a00bc01e85a90b4e306467a8071005603dc07d8d3f026a48b260ccd83007213846cd8da31b2e10546c0822d005e30648468823196e3624272940f0b26367a65bcda31b02360c0178c1903be090c80f841926c6365260cc4e11b3604ec6c48243203e106449983d91ab216942728d9f08a205dc4dd4787a3da1e1a11fcd891b461aec359850f0e1a1c7c11f414f89ca367c9908d891b46053c6cb86bb0c3e183c2d486b309c2366c38f870d047e472c8a28cf508d6362c0c08451137908fe30b860f127a1a6c626414f807a1b1c2d384211272039c1ed8c19047e4af4032814f2add306622e8cf50b52306413385dd0406361413783171b1530666c484e101212f7e06b88708123169c21083db088a117467a89391b3e366c4668d5902ee01ac048877d1042161ca074a01862e4b8a4c0c5a904ce491c2ef48ad87b6187c30780f125151f16241902e833b32dc1ab40af827e0772052c1b302590136134804d015e02940ce47938c5a492a052c5a504d211c481780a51c511e3672084791c691e1e35d86c9065514be03487c488c711c42b494da841b11c42b490d8814b09a422e85a508e240bc052820d007e03ec2319122841b09a427085a508e240bc87086c70d7614244ea855d13ad06762d28471205e11f46ca40af809a09a4057819d1b2a08345ef42478c2e187c247420d8b4e365420c83db088a117467a91fd035a363a0cec2690b4e0674210893901e211741ed8445041a34246e491fc841b169c21083db0b4a40bc2578879088a11740788939014a479c0838187035e47f450485290bde27fc68a419d814a09a430b861f0b4a306405286170c3e12344e4861f0c2e02942468269033a109436385a5041a17d4123813f029a) (q (ReplayFast.packedGroup 6 0x483a075c5a704d210841ed8445009a169481787c508e234d4052c19923f9025e30b86210b4a16a411c821d202203cc8a940918066013430f860f08d6024404b8e451a1a11446d74097809a024406e82690b4e183c019861f08d60f6c20c8425080601849728139012e147441188210f420294075810702fa05cc0bf8d0919e2340401d900f062e22b2083cd111c6600b40b7817b007635e4708908d270a08cc6fa40eb81ba075a052c04d01ba09a42d3860f0c3e11ac1ed842500ae4ae40eb4097809a04e404882690b4e183c019861f08d60f6c20c84250806018c02b92e50b4a13ac04b92b91c9638d40528bdf025a26ec0c383e121dd025e307861f08d61aec3598097046608b407581070e3e37d40be8451137226f2083d321171e36c4279831b1a8103ae67c932119fd025e307861f08d603ac97285a9012e00b449e9321040233fc182870d104903ae01d92ed1c663424075929d02fa1b84462409782720374972908d0eda208c8608525012e041c3f683b10f49041e97292fe81d738cc684817d08a226e204bc8cd09de38cc6848d2f02fa2b9a048c2690b4e183c019861f08d60f6c20c8425080601349728e371a1639047178139005a035401d809109de4a92048c233045a37c49908db280670134134845d0066032c06e80db066a38f46ef803d00e241748158e0702fe024422e8e41007a01c482e939f08ba1aec359810d07b2371c4a3871f13fd0246122810d212100ce04b826908ba013430b861f0122233483b92b50086388c995848d088a03ac0198d3b014a1e3447c4033808641dc6c9894525ca041c0978033101e20742558e371c5e3534279851c806700cc0e785cf0bb2227402741cf80661694495889f0bc6013a097c5a50bb617544954107808641dc6c9894525ca041c407881d0a4a38dc69a8e3108f2129a083c61f0c2e010c2468041006641dc6c9894525ca183c2d281070d364c6c027889b1142227c60c8936820f41dc6c985a9239656cc5c787d3009e05fc0178daa81d7388c02180410b4a22fc45d88af23ae24dc05285cf0b9a218a048c12f04d2117404b8945009a4b94048932101d64c3494e811301ee371c14d8ddb0e16041c3b98d7c820f09a422e8945009a041c0e788210a4a35446db8037005e08b43b841cf8f42073c0c490191a9a4e7c222922885370134986894525ca070c13492d10ee605cc7228db91aa646d40c4829a8ee716946ba8d5d1a7a00bc1168037254a13ac27988791add03ae048804d062a03ac121ce2502e605c470840eb8c1e024499086c70c3e09a422e8097128a013497286170ee61a6c12180eb10321eac09c8d931c6e391401f814f203e55bc03884191a6a1234718847911f627123d5c6170c1e09a422e869b01d6090c990804d1272207c5c787ab007a4e7c1ec901e8f5734843d58d22903f47b418d93611a2d20666be8d751aba04e4017822d0f56357c8f68d19006a43723d5c02f10311dce04b87ab0ee635f240cc03921b91eae048932104d2117404b804d25ca041c3b9c6e113fd053e01f8d6c820f09a422e8945009a16a42d38e49029e04e401f80fb127200ac0388d3a812309a422e8097128a013497286bb0b4a16a42d386b30e3e282c40c8091020e376c4ff803f01f635f401580711a761eac49c829d239637a49609312820f0134505826908ba251430b86c90c1e16a435986790d36472c18c902b050e01c4a308445103e23ac47e40919032025c134845d009a185c364860f0b521acc04886790d36472c18c902b050e005ca3092b9088a1e9440f81731c7a218c7224091809a09a422e8097020e05cc0b88e3d1c9638441da8090820f20640268a0b0d76025c359871f04d211744a292e51afa35d46b88d791ac6041c0bf8233189a359433f83171ac23574815802f00e2346401a8773281d20660268a0b0d76025c359871f025e09a422e894525ca16a494e81131b8e376c40c8df304060a2c712cd7902fe35926edcddb2651371e00f845d0c2e188430785a90d36371c81591cb252e0f649294df3809a282c134845d012e251497285a9103205cc0b88203051638426edc9ff029d371e00f80190c2e183c34d929701d60b84032414f809a09a42d28d57029e439c2758878825f09a422e8097128a013497286c70b52169c030805f00a6016409783db2ade0434222929d20124c24100802b00e220644758d7d11fb24e469d48eb8d761acc38f8945009a27fc33c881f127234c469a8d270e1a218a40fcd751ae2041c4314819809a070c96887a50fa605cc6ba8d5d1bb634f23e9ce451b72376c6a947a5820e05cc97d409784d2109404b805f25621d6c35247a38db61f4a04bc5a704d210941ed8445009a117497285a511d604e404b8043205e21e495a847109d6175c71e8df31ae1175e20984a72162147204bc04d11d604e42d38269084a0f6c222845d25ca025c7178e330826175c02a821f0476090495a8dc71b6235bc01c802f02e6437204bc8eb0b4e09a421283db088a013422e92e50d761b1c04b87a30bae35c483b92b50a12353427989068f47102401d813900aa087c1208245256a35846ae802f25364a940c384eb09e604b469e409791d6102401d804d0272169c134842507b6111422e92e5012e05cc0b88e3d1c2228046dc802f0bae087c84692a50f4613ac7e881d5030e) (ReplayFast.packedGroup 6 0x456038803d20ba070c09281ba821b00cc01885a503be16ac3b0815d1925041e21487b2815b065404a8071007a41742d491cb01ee4cdc05680cb020e03142388483021902960528118821b03dc023811700961e543c787ff0f3a04340b9858b03a10436019939d1add041e2d48095239601c401e905d23da012414e810d0f2e041c3db8d5f279a3572086c0f7008e045a083c095053a01c481591ed0b52472c02487970fea1edc08681071b5a4f346e1410d9b824f346d5410786b20e9a056c09523da011c02480cb1b7237346bc81df031202b4062829d01d7528c08b40ad822a011c025803308e2120c8c38e3302320f0c052c7950ffe0f8a04ac0db01ba42046e48ddf00e2025499b8de4812b036c6e49081007a029404a8195022a070c95a8d610a6e06ec4ab40a582e64ad46b04095807a01c47f1905c809b087c1188233045a01346e840918b4a1a4c557403384d2138401940698b1638f2026c6210c1e16a46d38313257900ce13484e5009a00cc04a80a51b7a05f40b7817b1af238449c28091012a013405281c90396071413485a5005a05f40b78e451c9637d46bc84170e1a08cc4668d37006a01a49af804f211a1e2440e87db2742148419d8471060a40bc94e8bdc814b025402680a5005a03540be816f02f639146bc8e11027223349c28d371bea00d40488e4b082e1c3411990b48123013404a817d04d20244210816f1af2233469b806902f638449c28df501aa169c1ed84450f6604345008de51b9a16ec6dc82a104da1f1c9b640a5812a09a404884210b4e00cc02685a50b523434688813902e605fc6788d01119a03f49c28ced19fe00d406780a50f660434500809719fa33ec49e85bb00aa017c150802b201e019c18280b10e1642d419d84090faa34243c2902f08e202b2058c5a51a91029667f8d0d0d761acc68a871f0e1a0d5a04bc5a5020e1a9204ac09504d2024421085a707b600cc02686bb0d9203ac04b80b1039e046c14d80d5014a075c11b901f00ca04f419241d79bd2089c6f241cf8b4a03cc25c8de91bca165496440a584d2024421085a707b603ac1a480b1009a025409c80330b4a046c14d802d039e1f140eb8339014a0dc20e7c04d006602442d3826908420f6c04a80eb0162046c14d802d069204e44a08be1039e1dc43be8338816303ac048803f0032014c85d8cb7264202c219cc0eb009a025409c85a704d2024421083db088a00cc2d2811b05360ce4046887900ce2824094905c86931b1c2d4821f171e4c6c990820125b200fc079956e867300b404693d1001a34ec69193631a5d073e075804d012a04e42d38269012210841ed84450d8e00cc2d4803d01ce046c14d80d5039e087c5c7956f0401046e35d86b30671025e075804d012a04e42d38269012210841ed84450d6600cc35d85a501b604bc08d803d01ce1f144a0809717c2073c14d833986a21c7a0e7c8cd005a1dc43b2877d011a019c005800d00d6053c6af92271a79025e07585a504d2024408d87c512821084466812f009a036c04a81390b4e0f6c2228033012e0a6c0e7803b117222f446285cf1c69073e01688710ee2099c136877d203a4eb46ae411b84d2024421080eb025e013406d80950272169c1ed84450066046c0eb8097053602940e7429b9a2a3444113c5952659025e35d86b30e3e0d2404b41d78b4e10841ed85a5007600d445c88bd1a5e34ec2e6902f095e2302052c417014a34ea0e7c02d0ee221c43be826704da4f4480e8d20825f08c4114822f1b764c846fc40a58b4e09a421083db088a01342d28941205e11c4052411b809a036c16180eb012a04e42d38269012210841ed844500664c6c98f811b005a04bc6e78d23082e52aa097c04d006602442d3826908420f6c04a80eb023600b498f82c32636036c09c8445025e34ec69b84170b2a4372097c02d0b4a4f44150877d0ef21dc43c28941129247e208dc6210c2e0b0c15d8d1119da33ec2ca82a1130d03ae026809504d2024421080330d76185c31086c90f66372408681cf057603ac67d8ced19fa0a84453811a81d709a421087b3009a04e42d383db088a03ac6f2812f1a49073e08686bb0d9200f408dc11b06450436020810c81d7013409c85a704d210841ed844501d63734691812f8b2a1dec9e840eb8c42185c13484210f660aec11180eb0542260a075c269009a1aec3648d370b2a22dc08d8d27064e4a74182908a812b169c134809108420f6c2228033009a185c3108d0d01aa04bc3be87810fb21f3407587b31bc6073c69a80950082447445382a11b95073e0488269084203ac2d383db088a00cc686804d01aa04bc3c087cd0efa1f6401e8095812209a421087b31bc604346e58223009a00cc68686bb0d9216a408d8a0b064e0ce494e80fb027a491c5008094821b10842d2903d0476046c083c8cb0be503ae13480910842169c1ed84450066343402680d5025e4304075802d1c92041c4a091d71b960434113412f811a4f440358d35119a35d2086cd0d0c42183c2d2930d14160c5499082991c1a36dc1388976820f02440198d0d01d625047248e310076013406a802d0b4e09a421083db088a1b1c020810d1a6a039c46691ed1aea378c0358231011a363c3be929d020e55ba086c0d5005a16942d493d10efa1de43c28107043a0a74ada81971c39041e10f82391416)))) (q (q (ReplayFast.packedGroup 6 0x2a0200ac033012a36541e18da3008a01240188d831266077c00a8761101a1ec41f280a70411074e008809500660f442d285a903a6365c07e92b3014a01040218d1d01a236148e581070fe224cc49541d3812a075a0e7c09503a6073a0ebc0d301be34743c38d8483a7004406581d327ca0e2407e80950b4a4acc05280570082010c49a8d1d126603443d98d8483a7004404a803307a2183c2d486b303a6075c0528d1d01a236148e581070fe207cc1c484e708c20ed43a141f39ab236fc0dc8a9c83af1b1c00881d3003e1b2499b80951b3e032c04e83890032356401983d10d761acc274810f279207cc0eb932121d9075e0658011013e111404e80f9012a011c025804900660f446c081d7050e36140688d1d021a36541e183d30ff61fc411d8d8303be489a0f9c5371931075e21380cb013a025431090011b16041c28d82e102f2368c18392d483a702540e7c6bb0d9202b66cb80d301be34746c291ed065502962d485a71bf9004605680d703a6073c504877f002237746a280d71bc613cc01983c3019a349404a8d8501961aec30b88cd028a35840ee80f90149004696c80ad019a025400891ed07723472008d2d9039e041c0e98a090efe0254023804b009200cc0eb83b91b36360c4998d95078613cc1f393b91016004410541d7a5b202541dc8d3e839f02b406b80d9012a365c0e78dde83a702b40e980d9012a365c06b83bf1bbd074e05680d7019a032c21381d303ae349408681f309861d6c35d86c70a1a484a0f9c03303ae02b406b80cd1a4a04346ee8d4508e213dc9b8845309ba37920ebc1cf03a702b406b80cd012a34746c2810d012a041c8f689331b46365401e8d3f00660f4435d86c70b4a143427b8c73066608f40a490aa822b00cc1e885b0815b04540568d09012a33d40e986bb0c2e187c36486c10b4a169c359877f080244a4247908500c641b486f41d38b4a02b468485a70d761b1c283841d07f6025467a8145022a010c02380cb00660f4430b861f0c1e13742368d1103a606c4676848f01a213148538cfc83a716942d386bb0d8e141c20e83fb08e213ac0c38cef19e203e408c8799104e160c6858483038107460a281dc822b02b4684809519ea032c35d86c7022a40ec28341158d761b2436085a50d66420c89440a5830e045405240ad99de13dc04a8cf5015a33b40688cfd039f0ee496c40ad80660f0c1ee8cef0d76185c36388cd19e203e405680a50a1a04561068e2c815b23340d08cf0812b012c01980d5019e0254056932f19da041c8f68d1519f6043468483c30b6a045467788cd19e203e40c481cf07ce124497841cf821a13dc684411581aa02b40678ced007a0aa405680d5012a033c67691ed19f64cbc0838d15021a34242da86210d92169467881151a020dbc42a83591a0904560a780ad01aa02540678ced23da33ec99781071a2a043468485b50066451467c85ab19e21aec30b86210d921694682907f031a215454c80b90e9246145a440ad815a0cd4038814f015a02543c38334815b16a404a91cb019e00cc35d86b3020e02b469d8d210b56073c69781d3022a34d40eb80411a5607cc83b831b1a321c7c69381d1031a1c346208a9b07c204ac63a41f39a5634d469781c30d761b1c68b850909e6064c53b92b5036d075e06780ad022a073c6978033012a041c69d85a9239634842d58d230b6a0eec0e8cd351a761aec2d286b30e3e349c3868cca822b033c05681cf1a5e00cc04a81071a7616a48e58d210b56032c2d2842703ae074469185b5125604520ebc4270066033c05681cf1a5e0f0c04a81071a7616a48e58d210b56012c065803f0286019411b8d230b6a075c40083d483af077c024820a83a700cc06780ad039e34bc1e18095020e34ec2d491cb1a4216ac02580cb08e2074c01f81d7084e050c03283d5046e1fec691880507c9075e05685a9012a472c0678d21039e074c01f84711a5e041c69d804b019607cc0eb8d23046e04f403241d780660f0c2d581d707c907ce05685a9012a472c0678d21039e074c83b84711a5e00cc0838d3b0b56188436485a50966089c18d83ad1a4634a41b783e50b6a201c42a87a903ea0dd40f94227819e02b469a8033012a041c69d85a9239634842d586bb0d661c7c693819d0e1a072c50141d388e2033c6978033012a041c69d85ab0d761b1c68b81d3084e34d428484f318ce072c4ec41d3819e345c01983c3012a041c69d85ab0096074c69a84f307c6075e40387fd07a9074e0678033012a012406581d11a460f942da880b0f6e47620e8c04102290296023804b0149073e04a80cb0efe106c0e786992435073e021803307a21b1c3598da502bb1aec3638507022b146c96c410d8906073a056c0ad007a4ad2056c03d00e2417404a91ed020e16a48e5804501961b2405681152136031414e82af02ba073c09280f70066169469e8d411a86352c4c281df078648ac42a810d0f61073e2d285a727e9057604a8071015a041c0ae4115815a01c404a8107022a05760a78d56822b16a404a91cb08e2120c0ae818f022905768f680330d76185c31086c90b4a357c6ae8d6f07ca077c2da880b0e9241fc6b488550f6e00741d0922a822b16a404a91cb00e211c424186bb23da0124065803307a2185c3a48115003a030414e811b03a61fcc1f285b523ed046e540855f1519) (ReplayFast.packedGroup 6 0x1c1c33785c920de0fdc8d182190476251c38286c3224a110c8ad84930852039c032886f220a1a32382d1a320de08ec10c83f70e0e19bc2e491bd0a061c14094814320e642ac2494947825625ba413c55d0ac2157c2ad89470e0e252433785c9104e2cc451b906f07ee04ac10c896f98da449428648278e0e19bc2e4920b1f8e086c7f483f314fa089c05f93cf104e123c12f8ffd12b747ec58b49498aba15842af8c2714e223fc59380b982563f1c10d867123560fd48fd80b92a49251e5a58c7912762a940778c4a928b2c842f8476380721d8c110494183b60764032493d858a517249cc7252b3d24de21e83ce9257133c1e74923a4e245747ef48fd80e6058a47dc02d005e39e473e84f31cad12fe21084be91d720dc44848c5833e04cc44b93a9201923065ff883f191d22f63968166917704d464b48b984de42ca457c26f04d639ea456d4a90675228636b9096913f1caca79489d857e4dca44dc6750cda087244bc133022d003e84784cb001d12a620984a885e300bc1784189829a06221e3c721078d21c6390892290c71b4c83447a38c721e8a04bc429012d082e126820a909318f4700483f8a8e25ba231c74508c520c621d95e4904f19dcae448258da256da3e7c3750f9d1eae07387aa8bc7110c2f1422184424f32410c70327d513462689542903f1344658481d8ca6543a40cc6e722c9203e373926686331b9c18c42d985b2084415b42f185de0bc2406c72728d9202e129944a900f08a49b448018e4a5292000c13500011fe6018938c8efb094c8504521862e56c2046c22f2535003e0d79024800b113c3fc877d011a001400785208fff0a14a0647f5870e0e0c4cf47f386fe440a2ffc7670fc60bbc91d85ff06b51f7e381812b02d11f4e810815c8dbb1b743a147c78c1a184c24647c5808200f401f832107760ada3d9c2f50f6512f688f80c70186130c25e807b0cd64fea29bc47108c6536c2ae8a8a88a314dc0bb845113691f065ff89e48f671c248d34189a10614d208cc18902311ec601680d90edd1eae24180c2868f0d1c8f547a589961bec87a47998e12140a2fbc05d00b617da3c6c32123320c923c3c0bf0cee45023c0c4271bd91dee377851324dd1de603c88688ee7037c95247718ee233242a88a188ee3153c2aa89fc84e718cc12582c504e51b6e1ba82ef03de1b6c44387d106191d86011802702d51a4e325825901320a52305c07902d514960b785248bfb04d408c45e384be02f404145d9893e12645cf45b58fd24294418888d0a7e17f439b45b184ba0ae22c1cfb51d36113c7d74525805a03549c745218062113c20691488a3b183430e82988a37189c2344509858a50ba248c6d92a8d11e631794f888d7132429f445d8e0643da225c62d24bd112617d832a888f176ca1644178e4a50fa1f2c63904190f8e17791f087c30de41dcc3a107710f5636f875c878f0e0c31d859d03de0f547e983e122fe22243df83c710850f8622384530fbe182a1eac3830c7620fc42487f720d61f044438279089645fa1e3c44904f10ee61278bfc87670df434e43ad8742467a1d5c12b06410e9e329868286e345fc8758fd2869307bcad143398e82398219ac2dd2099050612e909905f63fa410d8707279e0502189c49f24ed0b862ce90c6855f07bc93542a98c5e1cda14dc1a11d5109a68878f6e846702fca0593ce84631b4494141f583ea0192113c0bf0cee0af415b862704363fc2106c59d20d61ee488d420ba3420dd4880420987460bbc1bc955083eb51d401e8043041207d447f820b1ff507d6a3a8209008200f401f81f5041a23b2105c041007a189c30d82c08413010401e803f0412413c105820d856e0c841dc81be8417082c46d857b11b1082e2bf858111f108260218041007a19dca0582c083eb15dc48f41cf81ce073a0f9c23b083e17042f941d788320f1a0e9c06307da08720e7c41b090612fa0aec4d509c61b32023c9a7008e26c4065c55f134902b62a289a4808f26943a989ab134e1b3c36f86e3135226b44d786350bb6151494191611346222441c958d27562682008c095002234b469f40458c1e225a008c01125b1005623085588023004400a86210c1e0ebc1dc9322802300540a580450022032c01983d10d8e1acc04e84e7002e007c23084e90226109cac04045802a0044022860f0c3e00cc1e880cb008e007c04f8465013a043c26e83b7077e0e2435d86170c42183c359829325c61c7c025c69b00931d243ae4047828a1b242d486b3014a044c02391cb07660c62022c0150022011405283b9008f4d0c69280d31bbd011699080150022032c310801f075e0ee48004015812a1aec36480ad012a00440e781d31ab203e400a80cb003e027439780451b0a034468e81d71b0200640ae81f31b06077c019810d1b2a0f0c04f8445008e012c02492272aed057604a803307a21fc40ae41f3885208ec80f92d883af043400f93371b3e0a2c6c581791b2a1aec363850d09ee4f520aec0950022007c99b8d9f1ab205742a9854d190d05766cf80a78a6e279a022c01f266e367c6ac803307a2188436485a92396041c81587f11b160dbc0bc810f1329005604a8d590022032c2d480a51a3a03440368d852396041c6c08045002a010c3bf841b02b901162d491cb00660f4408387f11ab202946df83ab213206dc527895b02ae)) (q (ReplayFast.packedGroup 6 0x137408784d709ca56ac40c86e90e0e1a1c49d865d123e324465289f116762bb46328c9f0056127c16280890a2617541e78e9d1d123a8c20f921e8cbb10c4446865d168e214e2ad8b308cbb10c44298b0b18fe337431f84c90b3e1974460485388621c94318895b058a214c044849f04ea522465e495b95f225162ad8ae08d0f1d5c1c792610e9a1a1c60a44478e9a111c5c0801d24822e34488c55b16ed1a1e222874d128a45ec3ac86e52112457c3ab854102a22c3c6548911189a1a1c5a74945888e1d343ab8b9686070c0c0af836a92770bdc6098acf0c6630246098b1d159e176c4898861127922365098983111a214c4bf49138da61fdc41b85af0e2207b4196831892230d5c626849f182922364fe8a13093e2702343c43110a518de318849f0d0d111e3ab92690e9a0e3c31b8447193632a44f88381111a22863ac8ca4888f1d3400e8447248232d4437c55b18ed205640a8456888f22842ab838f1faa18dc3a6886f0eb2111a437c63703de0c147ee826104060e3c7ea86370e9a01d4935875910dd18de450874d160616745768541071e3f748d98fd50492054455989110aae2b3c31b84311182195c3ac8b0a92230074264924115c12306392904090a718cc392824b0cae0b14342885f1056557c42948a1871e3f7430a8fc8911b176ca16945e90df25fc5038a13142e260c31c944e888f27046048c13182a2c741c08446904f519c44a47f38c8e19243f984e70e7a3e9a3f9c73d1d2d0506338825d043642640a0944500f20b023f4c06122d91f06318849f2b091e267f8862720e6085c9e7478385de0b82346c5650ae2323a2a1c21b0a8517fe1778b788bcb09b49824003806e000c204912e8b8f075486188968b471ecc94e455597fe2fb422287c10aaa23022d0c3790bfd03ae9d7844f0f0502a637880a909be2a0c378855f151d02a637986f118ba157c634400d85ea0c62005c223242e1e24054800b001a03aa2a1c66f23ba0fcc05f82c104be096c8fd802b024a46aa285c41b09064ffa243c13b26cd0e960ab854d0fe509162188b890a9226220c1c4cb0e09022e045941f011615742b0855b0e061d4c3a8894524121d346238c1f188a29a462495e30c5e137c2a286d10e622d9c42a888105de0de41278ff906c2055c4e5408b8aba15842af855b104e022c63c893b154a312c095820d03060d041a1850b00c9060e14e84df10aa093c66795e317260bbc0958709127641243c683210d9608dc28683f123f602ecaf381c10386054403f8073141a151c1bb83610fce1fa485290f30f7e1e6c44681831142338c7f58b0922363f4c04482c507a2303ca6a8cdc841b02d40ed81be83e308d4a4e408b904e022c2af855d184e158453884df1746093c38395e316d20bbc10681f118a2310c3ac8c570a8a0de484f88a083e3137c5d1820d2bc6093c0f88be3074a0914317863318ae2b5c221c39924c10e965b4837713a5091626f8ba32bc62da4177801d06c24294446923b18ae09141db9260848b1ca409584df2bce0e940dd420d82ae274a0f8c29d103a578c5b484df1746093c39284310c6207c456b82c506ea083462141f18cf2111425d8631093e10c42a1872503e20e643ab8c55048a20bc221885310be1a042ed8c4288871a9c70b85e51c0909165a18c4283e319e422284bb0c62127c2a18c572476222449c85591c75022e3838827053a157c00e85610ab619bc3468a7d03e20fb41f9844318fe195c1228beb093e18c42438ae124d22eb4127808b190a16842e395270b962ddc340905724751686383866f0b92115485e821500ca02d40ed81bf06360f040adc3952539022e2ad855f15c249a45d687070cde17242b08a7d07e611541f690bd17d618c424f84310a86244448983990eae320c437808b10be1a042ed90b6811710c42a1872510562044429959b0d4e16842d1853f2aba01ac045815b295d21be392868510be20ac42986a71bae374c2f2c3590a7d121e2af801d053a1a3432b82c50c62127c2ad855f0d0a217c40884872b350916413855f003a0a74346855b0ac2110c63f8a7d03e20fcc1f6866f10621c1c2e4845500ca0d0410a85c72a4e0c8c2e5824504822ddc8fd82fb0d2631dc5d68ae1058a082a22acb171fea02ec8fd4443803a0a743468a7d03e20fcc1f687070cde172422a8443220e20c405d895b00c9110e22a801d053a1a3453e81f107e60fb4383866f0b92110c2f2806502422c5c0ec85e9abce47ea2f2c4b525cd121e04489e288ab08542f490f8888707c41f983ed0e0e19bc2e4847f090e110c8fd845528362c5c85344558e0e19bc2e481f107e6110c8fd8627003a0a743468beb0a86172c2e08c7706561d640928c8520e65284ad143a58dc651fa0f8c01d053a1a34383866f0b9252d48ee8c6d047621bc1d285e50bce320c63b81f117d6150c2188455088247ec4b79437162e56724b7c481096a3fd4032445583e22fac31b86d30b9631b42498489016a1254032845507a20f3c4ad43a5a96a19bc8ee823b18da1c1c2e483a5087620c4244842900ca048458b81d923f60bec3b081ba874b007414e868d18fe195c43794b50cde477411d85cb074a1c1c2e48beb0a86127c318896f130a188c92a9072930b1224214923292df31fc36786e324ea32124a3c429098921be3378c6d074a1c1c2e484ce8d1b) (q (ReplayFast.packedGroup 6 0x49249374c55a9fa031a628d4751411287650e8379144d24ae495802a98971c6458c4c498c5e49dc6234aa399aa337c66645d98cf212ec55185d8988f1b64af64c198b163a7a5efc131026e3bc25c7c03b17bd2c9e52b8a58960f06e40c8876295fb176c583444b9536112a551c6790bde1d8c54e8a9b152a29345118b2714812a6e2c8858b1f812a665c78afd188e19fc60c4a5b8fe2177c34349b580660a4467e8dd51bd226d46d345d98bb21d8c7b4498580f2123a3b1ca5b1536175454c406d9e123cec76389851e6e3bb47af8f6301f201b415381df005e0f0c3b14a9d951a2a7454d8a8115321514838419183220a6a52dc5db1545112e1ab8a59149a28c4532844b15192826381878c8bb317645048a5714b60d5c52c844b14c9311e0cc8eb898871c0c93d88bb81c201c445d4c19831e3062619c1e7005530660ca8ee2982700c406e8c12982b4eac380941f205e1432609c40d21b9296e52d849f151926164c28f32981f010411b806497fb3c647c483591f1928de5fe8356832f00f451b4191971e06440cb81931d4d30268398ffa81a730240698c0e94af127c24d8a5681a703640698e4c981f39bc0668ec09813035406e80cf1ca52bf65c78afc97fb1754a7f4be38e521d7258dcb1b1f1e3e4a58dc5990b2a3e4258cc42b0a6919c631786d11c31172633885c8941319e458c8a0916351066021841900c92f865f085970b323f0a5f0cfc10b2a3efa5efc0351d5926a613689a89177460c06247fd806e22ea3ebc34f0eb90cee055878519c10026018833b0fae1f6c3fe800921192f7607684c4918b03e446247a98e060bd4191452d8c8656b20a5c14b0a5a36643d4858909ba36825d1c3b1064929de2b2855b13e114b62c785910a5a137471c491194ee2442296c5910b1638fa0a5c3bd02961cac36286b90c461864417896f259e123a0e9c6c50d720c920a5c1d317ba13ac0a58729076e2e8c7048e0f09f6380c23b8559088a136c9b88dfe83a72f741df837303a614b471583bd06e61b1435c83230c4a184414b86c5253a407418c452d8a5a074c36186b919ce0ef439586c50d72186430886b10e52076c94e80650632090434d8e210eb914b639586b90c321844358872917be1a6c3ae83bd0a5a1c7a5efc6c30d7210ac20f850297bb1ae4362918e9747162470941d38d861ae409f814d0a0d052e3118619029615942af8ba303a604ac2318949091d2e8e39586230e5a20bc4b792a7210a43c459441d382961b1436186b90c461864286850703a6123c23187ef877a41220e9c14d0d8a1ae407195051971052e70d872b0d8a1ae431186190fde122424780e3174642140d983250656052c11c9011197240140e9841907d638e472181e11c4e353c6da85ab18ed2e8e31186190fde123c07184890e561b1435c856707d62524192832b029640424a4c0e3015d1fbe39589490fde2e762b08c328fdf1cac3f74949a1ae1ae436290c90e561b0c3128619209204ac83a814b0a1a141c11c841d197242fc9d380e31bc20af410e8d33054616cc4a494b68fdf14dc53840eb80d60f0c07547d58c1e187c23447a98b1a367208bc22b25521f543eb878f0f521fbc08b4b9ba2fa00aa5c9cfdd05f6449a0c8cee11e0a064475b400b8542002a5c7c18f05372e3c0d2829a971f3ac40d48eda800b10340024b898abe27525b4c3d700552d9e8318468969f22ac1be88c89697175493e4b498dce169438392029687175427643cb879647421d9c24d07652c9e36d8fe0963b18f46464523826a13cc2914b09807a42aa581c421243d07f60f181fc96031adc36584e895ff1864311848c80ff01e403f82bc8b47168c09647778e421dda57eceb51dfe064476e4a5182ae294257dcd4714a92bbe3a28945155f2abc5714ae793ae15c44f24ae5965615c459949f98496127c4fc4945928a157c2b28ad8928b25145764add994a156c63f4ad7975a2b4e2ad8bb69597167c49d4a3781ca0192419d5e702d505660ac89592a9a29320acc159134e05545d7415982a605644f2482f8ace28dc54b8c710ae63242406c03f00820c8233ec82f1066204c3df90a508ae41e433e880c9567010411d8064932b04ac3c6408d826e0232457c8af13292abe2b88ada94ef293c2af856516d5293e5bc857116d924465c68911170128de51b94e914fd28de2bc9508941b4dec2bc85811389282e2b88575138528265a08499163d280e24f8497139926ee4fb89b70932271a4dac271135316ac34349a380ba018c17541698df605a22ecc5d9173a126c5cd49959ee609b4749493b86f624ea2b3c9950ada159c2b08c64932b2654545855b14f926562b2855f14e526261058bf692b71e6c4ad4987a57e15b42b4856514c125be613896e930b3d6c2d58f5288c7118c2af856d14c525d69c9939502d525be86990d51921256e044863f2b4124ee126863f082d23061bb83e28d0f1a1c58188c115c91a1e57787530e9a2c043a88aff0da21a1ca7b88891072463457e893b15ba4eac56995870baa507c57d493b8ab62b92343c74d0d0e2c02460c55f15dd0d7e12783a106bd223636684e907a200ca343c55312e919762e691a089db1bbc4268837233616dc276870e888f0e0456543cf871e1d3400e844722f60bdc3ac8fdd24d23dc48d982490c4e098413186e503da054493092410a82) (ReplayFast.packedGroup 6 0x87c3c640db81b63d1406b8e7281b7036c06a8e8a95e733045798bbd163a2d026e5c56d1b95378e01e804309152efe2188bbe8bd317a41924de19bc215842b58c2c9bc32a142ae8a6a9bbb154c8bc4ddb8cd251ac2444dd78cd602cc8c94dd5896a01926e9c64329c514be151852e8fd71fac5a24dcf87a20dc26e5c55f150937260959596887f188ca6540c5887e03126e3c62f0771358e6b18ec49b8718bc9fc82a89b83069475f4dbf8a521d726dec215064136ee308862308d136d683994849a37346c6ad81a51a3d346e0c781991a3536969bc93e50381046607c81189adb35b46ad81a71b211fae6648bc117161fac65d4d699b4e35a2331cda50d76185c2948749076219e435d86c90cc61d726d8d1fb0649369e6d38daf93fa15e44f24da78ac215b44f84da59b4a369a6d6c1031b25369e29486790eba1cec394870919c13696395870109c514de29b8a71a9b6118e2318a70800b036400244a98b3212a2699c6b71a6531ee3718c7a8e4b1c94a6145238812148a6cec08102d524f6319893c823304c408c4d998c5e561a5d4c1b51751364e38191b69137051471544d1846a226a220c44109a1001e017800684131b641044d8f8c6a51326c1c651214535b60c7819b1ad535a64ab89650abe25626b1c19503323aba6b0c17302de34425ced4db08c62e726afcecd1e7d355e0df9447020600aa677c03b19dd353e30c86230925352e308862308d935263a68d3c9a8b143420e83fa9a7b34f46a0cd4113a6157c4e24d418aba15a44f84d3d93fa271c2ba89e49a770a847404d338d8a1b246704d2f95f20b145a345afa49a16ba696caef128a2be2505cd2d141627142bd89d49a5b278c4f8856f13a5301e85b91e1233a32d24ddc9bb180d34ae8fa9033273e4de421d91909a53414482a83a69a4b0e5c691d29d037534862d385a50c3e185c7f94d1998022fb42b88be69a2f183430a82b89673154c2a38b3897132e24684c9fd1a0b29dc4f14b8995ce29dc5c44c7ba4c231ec8dc4cff99fe05c40bf8d7a99ff384c0b98d6699fb03f494782f702d51cee39d8cfb8e2e1d72671d15d20b5079e02081e717e530ce021938907e630ca66fc0f126e5337631686330d0d333681083249997379c6f2815c981b3ae41508f12953b2a740c781951dc9301e6068c06971f2e3c7dd4cb781e25162442c42b110932665e08377171531ce7d0844f1d312f7e85681f6971f11f476c4b27948a286c1be8a38960f1834aba400b81a2002a54dc555130b0a6c64c8f4e89c7138c670476380ae014c29a45d998e64552143c28728c1171e2f680648a371554593406da4f601b2080c1130202007c04e8c8c893320643be4451a84e40e40b29073130906262348558801704cc00540c38c2a146a036c06d01864de426a8c9703124f9c03980fd037e05920c4c14909c6135466584d5192e01b406193790ea2062426e867925ae143c2f78745037233320c4c1c103110a6614c829b8536338c74b816f1e410a6614c845119ba112e0bc81811cb50a6e0b8817f19bd0a665c7829902fe06047374299971e32dc0b98f1e8187030c26a925a81a7058426740c389c213743a88dc508ce1d8c14c84d509c6052408980ff2006007c94e900f00da143c15f8c4b0186112c06983bb0e9a51d414d94430bb1112e1d880d3a53a13542718149022603fc8018c4b09c213743a88dc508ce1d8c00f82bf01860a64807844b01a603dc0c88b0709322f7c54d8efd0b8e3e6a3b1d29d0292403c0dd81490ea233b426a84e3022603fc801929d0ec533be01b8efa88a33c0c7a784511cd91196307861f08c93236307861f08d92ffe6468f5097e7418c5b4892a97374a4c1818b9a971f3d9c7d3817b1d3d2c9e5ff8bf313c9295e4628f868933295c593849914c92a6601b8b8e85372a6414d489b83c2226a036c4dd00d933b6031922099c705f40b98e6099c30574187877c99bf05ec7324cdd993232da2aac83f0aa9326673981751e0d01b693d806c98ab264c4fd8379134d2a767758f59033e3c1a431cd9f1b1605e46ac4585a04e080214cc751031101b63a8806c85130c5c14a427d8c1e188414c40c784fa0a24314406d80da138c63d84d50292325c28780c7057e3714625853500c6453c2c28763877a31422c2c5850ec606ec4108c548ec7208480745858e8a32640dc858515321d8c54e8a9b06ae2a3c53a886314c933563078621052d031e26a8149192e1d1428783bf057e37146258535229e0b54acb80c71932333658381910b0a2a6c5478a8d14ea29944318356993332648074ccba042400a65bce6d1e963c0c2288f4e996332c465b8e9902fe3a9265bc17b02fa3eb2658ce751ea206047b74c99837e457c0b34c97a4b64a72649d3dd013d323679e867f1e95300e309917494071834a8c49bb8bb6175460149b38cf226ec501849b136531ce13f916a8b0b0a6c3b18f091ed23dbc2c28ec68efb0524899444b85361d8c639406d873219e428782bf072a0edc1c6941f2446112c1458c8d28b213840a48113253a14d401281bb00c610748fa877d03222c1c10e8a9d00da2a6c53a8a7f0ade2992646c07318f303f40b5444b8cf2507c911838d076e0e5415f84e102923714089900f253a119c00f81bb01861df45838191089631ce73a8f6f1d8e4e647844c6d849a4c5a62bc62d0da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c2e18ced179602ec1db8dfd1ce22e24909842306ae0efc3ae9261013e346460385db0e2e0dec6968a0318063fda38bcc731f51184e6e38c8e8b8725bc38a87171d0206c421fc48b083a34843b093d317a2170c2478613087d3a0638b871512de378c0ed814d0a6201941078e810382122c0929073091e18643378e89a04244a2740c1b3199939f630c8623091d39ee84783c89cf315ec5cf4e75a0e624aa4a5c94b197928de1ab8a3725f139b664881571785396e645854b17f5394e83f839c9c9f3c0c0d08ee69c4b0d4478281ab1db52c9e381875324122c9a711c80d1b61338e2c38e4e99632a245258379147d2f0636f8ce324e11f5601983d10fa9223635986c90d8e223249bc80d064a36c43658936964f018402c84c2943b094c96349478d661aec38f48b9845e22e20f1c1e32199186e309861b0d350bae1758b268f9f454480d935a8f8f0c840f98ba08d2f1bf47214425884a2aca1eac0f30d2e251a1a8c1a1034e3ba2175ca1d06ea0e0c529411f822a02ae08f80ab12de301c93095991f923464696860d171201dc17592930dca080c157891085d72e243ab835724c23f24306959912de01dc68c8d2d0112301c41787591bfa0dec7128e6d1d2a38142a5817305363f2c62c87cf0f8e176c2778911152632c4748833d001a17e49cd40ab81564a4c4b7811f1f9e20bc0af90731712433c1ea92691fbe3f545e08d2d0c2a0e1c74b80891a32388ca38875d163a0d441754bc1a4d240fc9bc9453091d0f5605580fd252620bc28d81611346388c1ea4ab9952a153453f49a3899e45c4015442188422ae44d140ab823e02ac417896f1bfa433c5c4837f037a02fc7378bc11e42055c64883a11f392f066fe8b89219e0dfc7298e5a819f2f044fe40ab823e1d840b3818712de37f48678b8908e20dfc06780ab219e34b431e8b8906fe25bc28d8e1908760ee457285431fe1033e08f8dfd1712433c1bf896f08e2059c0c38e5301573eac7a7813918f2019c03980791da2033c05590c503a939c67e58cc29cdf2b945a34e5392de55a46fe8b89219e0dfc70c8e5315ca371c7e54c99867a544262acfe120512f064eb857b138d261e4c38c71152e15f461f47c78dc613a407e87c697170e7c5a34ab988420e141c38ab895ef2e2c561caf7070e0dfc5614af795ee0dec5e04b5798aa326462a837f070a2d5a72dd3790536387272bc37f1b8d386670c8cc89ca7146c17294d70a5a026c1ec8e2b9c760f0270ece6d02ee3c0a0fcc33d03f200325eec33d2a5600325c5c9fb27e225ca58ed55b07812c063778c708ee31dc460049a393260e0c4b9442195ee27ec1c08b8a87931bf49f6434b949a2a5c54a8a23163a28c2142c34b050a0e0c872434b97162d5c1be8ab8850b2bdc1ba8bc083af0a141e0416d8db20bbc3b5411f8696047c0eb816d130a2e220ebce1d0696075c0b6cbdd0971047e25c8e1d06961d6471583c91c9a047c07e8fc924c2566458086130c2a2514137816d1c9d0f2670e81d79712162c2c381811ce1047e25c8759023d05b625d921f13460da420d8ffb017e05b208fc42124c23f2425d84c503ae0f24306811e9c5712e45ee834a96070e6c80e434b869612e471586990eba2c0c2b34e2b869643fc1e04b038dbe04847fe903686970d2c0dd856686970d2c25c929d21fe04f4373928907823ff45d0875c869b1a64956434b89720d2c1a692890eba03f458195e702d64a4c7158e529607059c25ad1ff1fbd0d36805834d0fad0d2e25c896f06964a241e087e916050d2e80587d7069612cc25a901e9ca74a4c181802a9ca34a9c56b4e2b899e38aa0fed29903fa4f3a727cf930b1e3d12726cea10b1e39ca581cb030eb9033e06a80cf1ca937562598dd4911f0e844474b038dbe2c0c7fe923e9c8b26bc4ce837512f92c6e4d58a1106fa25e21a8c4b1095a0d422c9cb1b23aa164c7a0434794321fd44bf42eb81e6500c17594a7046e0d1a71fcb4d16ba0dfc5cc45938b263d0a5acc0ed240117e602e85f8958b2b141c18b589c6b086c19045959c7e38d42c985951ea9390e373920297c32f847b48f6f0b263db24d1c9a3243d0996ad3929683d3576c13281e906310d361a6834b096d38fe71a8fb30b2e3d5a71dc3430682019255ac3871569262e1be8383131538d67db8fb50b323d62713c6d30e2131ee9aa807323dd12e671384b897bb3f2432092610976184c3068c7b25862f72717ceeb1ec213cc7b547838e4e1e0a3e3c1d70ec205ac96f80bb0f8d386e70d8e2e9c3b387471a4e39a622251a71acfab0b1e3d3a717cfab1e9e16647d344b98972163c2c88fbc89733dac2c68f66896f12e425b80649c37386c2ca85971f4938b612a802a9c571b7c8b84e278b0e162c2c48f649c4b34b44b7807729262e22711c72d12de5394a204e21a88225ba70ec5870b163d3270dcf4d0b263d2a70ccc910a9a27f26fed2a717851a263448dfc816f188436480b720fd385e3498bf280ef4de405084e700ee123a707cda102de344a628c5f1025619b46284e0981322fca703c5530a8e328a702cc010a963242701cc0101122be25f8c5470aa22fc269dcd3b053e0a8c7274d3b9a763942700ce01053e0a8c7594e019d6e0a847874dff8066114c2268d0a897b039c25e4dfd8d1e18a26f9c63d1be537e621584270d3537ce126876a9bdb) (ReplayFast.packedGroup 6 0x1741a286f90dbe1c7c2e585eb020a39c473782f1086b195c66e8437086a37f221bcd2f199232d470c9264886b0ee48674105868a20345ab9527022204140ed8ab285e339c47378dfd05e239b40ab861285e3093c32b82670c36249c6648cb51922386431786d710e2568c82c876b086a10dc178461b8de60e84ac986e48b632bcc66142f184520bc222ac62f077254a43b5420d8b621be402e83450dbe1c7c2f585ed101a16944b787610cde1154032820d1062040c326855907b654f4361921c8b631be402e83450dbe1c7c2f585ed0ec225bc406845500ca42f40ed820d0782040c1ca81128a6b15bc61f440b8cea16c214ccc8f0ade30f204fc2f50655017602e806d0ea601ce6358c8b0ade49ec61c405d88160a64313805d0c8213747e4405d8c4e027c14c807300ba25bc27084dd29aa2a6a02ec05d013e0a6403982e528d10176039809f28d201cc02e82990c4e191404f82bf0ec614d4334861a8a6b06ec0a185351bf219ac98e81bc8c4f0ed402e896f05320afc6768dc502922c6465c8dda8b871bac580409f85321d642e1805d0ec6027c0af8161252600ac267928f0292456429a86272211170e14c8759013e0e2c947443f88b61a2204fc05d057e170c9f28ac3087e027c6e284e108ce033204fc3b500ba0afc14c8ced1b8a052407e8cb9013e05ac03c957d12dd170e2e1805d00e6326494745c3872a4a3a24cc7770992324221fc05d09b60a6415f85c3087e01742a08299057e1d8c1ab80730a1e0b94349849918e233245e186ef0da20dfc8d8888712de20dc8a18dd28933017414c835700e6126464c8b570dd61b94a158ae48dcb0f8c488469385ca19149008a030c3737e4715443f80ba136c14c82bf087e170e9f285c30ab110fe1b9805d0a8205441ab8395222a10fc6388cc9178632445c686ef0da246c426482ef110e16d4a58443f8ab20a6426d843f0516170ea6a896e887f156424c83b50d2605ac081843e89332e9c2b88bae887f01741ab86eb072a0dcc039896f1222546c1f18e6e85330a64205cae713f90a662058299087e13741c7883a887f102c14c84dd0dca4a3a14cc43f00ba102c03984dd0532563c691429989ba22740de939f1a4a0a6221fc40b09ba10fcac7928e887f137402e889d081625bc94780fd240e05ac03c9382881701743ae43f385864134697434f9ece3cbc0b78e9e85b71cb424c42278de61bc463442138ca646ba082c75715ee42f4082420f8ee2380ca1e8e96821331642a68c6e820b0dcc5ab834f078103ce1a2880c80bb1d4402e40d3a9c23f6c1af40cd8a3650f40668e96819f033c888837f01a5017638c805c81a72e9c73c8bc280bb1d6c039896f068a1bf4084805d288e1d5c069842701e642f416d8c0f109648349c48af70209034e4b7807301a606f402e83450dfa04240728531181e40847eb40d392de3484039805d288e034c36f83b512450426a23805f0425034e37e834512de01cca2386df0b85017638c834500e6511c3ab83c10eb61cec38a80d312de02d4106805d0962146c2ac81090e5a02dc670410980e606f41e08761044e4a746998ccb062e203c205405d81a601cc4b780b5037a017438a875b07821cec07a9437270610fc084872d071a0d9c89490132879034e03987150eb6511c1f9842726e6516406981bb037a050c24180bb00ca04941078bf281a701cc1e0875b0e761c541f9937328b2109ca23853300ca083c30d80b701a5186e21d842700e61d842f481b50a76186a2f4d4470bd1186e3b08073036a355c67086190d8a1de410a91ea8427050ca8d821287e701cc30d81bd0eb6511c0dd896f017654c40928e710a6614c40328715041e00ac1e083730eb61cec4b790731a422f045c48e6f1bfa338430c8841091218bc1f983b9129639b46bf461b8a6601cca23853100ca1c543ad83c10e7625bc690820f0b86034e06992708b871d8421f81b500f236c2109c14308aa1e341f994b4836331ac6619235177a2d045c386f507c501ce1de8072813f312c30d4073813e4f7c3ad8072819b34640448d2c80e70efc04f8073019a39ec9ef41059ce239bc6968911180e50b4284894b0f7e222462a40cda7be4a1c05b8bc080e7027c21380f10986500421d814d020a06c43b08213084e03c42619401087614ec3b0908f27be1b7c3ab87510e1605341db8c4b0e2a01cc65c8dbd17a101ce21d940b2126124c6a79013240a37b40b5807314062bdc066840b9ce239bc1628d2c819b2a647778f891d0a3e047658f85081600b4066912c84270bcc7fd8ff1042632e2082c09f084e0534078928700ca130ca00843b27be0edc2e181c105b2041429dc6170efe124a082c7511bfa2e246258c071ce218b473786570a761c5436f84271796041229dc24f10820dfc43883b91ace14ec6484bcb9d121c5e10a9388820b1d447388dfd18961c5421d87570926353c3378105041e2fcc9a68af71a5a0b145fe8f830742252a2e1c09f27be1c540a680f1084e4a1c03284c328021b7c0d980bb09061c5c0e985c28e2f169c71145c3841e40c45f9409f813e53ac4b78669029a0efc625875b0c363fdc909409f829a170c625809e8b8749ec0368423987231ac2b78c8a813f076c4b78de3013e170c9098ced083a108c5e581b10176471c73a83b70605170e1db809f1cf63f3a04fc96f1bc6)) (q (ReplayFast.packedGroup 6 0x52fc3738373067a2034491875c874f433c37986e70e5a0e2c19e9159101a45744918b4906ae089c31342f385e2033c1798c6b18de31645b68adb0aea306c1d38b2b06ba3f521d3d42518cd0bce17980cf1faa033c4b7835d876a4132179cfcb05e22b94346891115de50948f042f1a4d2033a0d8c5430f11033e6fe81b10eb2033a170c2ef0daa07020d8c45506ae170c06781b118e2330c7368c9109920b845c6839724c23004a32882d0c620bd41cb8cb50bb6244a170c72706ee0bbc36a81c12aba3004930839915f209341b087e505c232d20e0c7270c0d06c622a83570b86033c02e81b1072e0bd419e8319101a07b40e081fd240e047c3068615203a0efc55782b906f60bca0e0c1b1019e0e5c93084550dc61ca427284d716920bc41bd872916920e5c19e82f5063207b418283570b86017455783890c9207e40fd86cd146e17bc1ae825305aa0a5c40583c1273e4ec418f81c086bb2b9410e83a129c23dfc7cc8fb91f62225401c813b044a00c420790f326ce0d745fd956d195d0d761648d29248618c45fb42f1819e0e5c19e82f5063207b41ab85c305e22abc179896f0966093439386532a660d742b88c6915962f9a1aec65317da32247ec859f0baa1ef43dc884d20d616dc21683dd2b150bce7388ae507425384a77827285e328dc2f78f9f07420e9c57241b188aa0d5c06781b103fa54d41ae81fd2a6a170c02e86e509320bc493083b5076e1f144b786e3017e19dc17982bd042e097c4d1812501fa06da20bcc591912558461442f18b8654d43728499155e09341788b8716be2de45c286532a66167c20b42f18b860bbc36a896f05e212ce7e68c6a85e31c9ca9984b302ae0d843f387e5109e20e441b857105e112ce3298c591912167c2ea84ed10c21dd4abc842d092a421224cd53509662c4a1aec0cf0dc6017424c835c89670f8c57244998e0e3f1c90585c90a86107c82983f883fb0e64acc41b1896654d424c80cf0aae11541ab87290e7a1d0455781b112de02fc33b82d903fa28dc2f78f751c2a52f474c808904da26245af44998e0e0d742e4854312dd0d7624c835c896712cc2bd8377149d15ee22a835703620e9eab4896e8363170c0d88ae5074e0f8caa444b3819e155c22a83570b8648bc57283a129c2224c415835d06ee2db45af8b79091f1324aae435d88aa0d5c2e18e7106ba244222ac757019d0d7682888930fc60f8c1ae8b3286bf1aec446421b973e15bc5d740cf819e37f2109c6f311322224443884f106e16c2082c7070436549a067c0cf020a31bc1098cc9124a15ec3268c3c842733243798925168a0e84a708895109e084c1b98ac316ae07e43ad833d05ca203c088810f06ae32640fd8cb303b601941228cbb043a216c1908c3d036619a483984b3091d091633287070bce504420d93da84272d141d086f329c2224c3f1835f02ae323a082c455020a32f4638837f019e16b41ab8213196a2264444884f10b6091461f421388aa041465e8b470b5a0d5c1bf8cb50da231c437a88990b9e2224443884f106e084caef424592521932082c70708aa31c449480cf0eb60d5c36881051cda3244264824512de34649f59527095e10ec092916e820b017406784550eb60d5c36885c306fe16d45a3861324161adc3658cb50b9617cc31a810510e916d622a8b8d05de31c41bf8e6d19223864a8084c90b69115622a80cf0c3625bc19e880d0c9b0b7405f953105b23fd46ea46138da2086ca1d956510ea1d9c309461b88aa186c31e864d15b655a460d857518b119362b88ae32ad215ec61446278ae2322230dc455019e0dfc2d683570b86186c1ab86d10e66221c41b8889109e170c31382ef16da2e142d88b828c4f0b741ab86d10e66222487988870b861c9c326859d10da189c6348b6d18b25434613956915b5189e264862716f11936444884f110e32b4633919b0af613d461a950b040a0bca313c57b110e20dc444884f0da216c461b95690db62bc230dc6d1043655943098887106e17ca309c8990e6618f434345f3a416172c388832d253a38d22d8c5cf0426574a2d6c75b019d1156067875b08aa12661d08ae488ab0d5c368837f15ca0ee41278635074a321a21bc5d50ce1089e36895ed1112221c4278837044d0e9e1d0953b06bd0bc6481890518d21754a4b949b19ca206cabc870f044a04ec2048772844f175440d821389de1c3a106c2ef1685033e067875c820b1b5c41e87670b5a2f1439c40cf868a041402e86fd041a0dcc5618b5703f21b84a9385d12ad2033a106c20d0426203437e93eb024a549c10b821100ba1b8408285f303e610a46da896e841b084c0828e7100ba083463782f1199215ec61e80bf1fea0b6498885f3200a10a4245420d8c5e08346388bc3171a32f436c859f0dea1262106c2270b9618bc10695ed111220e41d395790586125421ad53112dd089e02e82f084271bf4082805d04261b84a9385cb0ba2078440785b1086a39ba109c10500ba06c43f5821317862d1c5c6824f0db239b422a42138362084c11382f18dbe40da113c5cb044e18bc10695ed22ae2224443884f10720e9c1788bb9162a417c42a42f1844e0ee45958b3d167e2c4c40d84f50f05083636c86d7170504161a2880d041a041471a920b1f8e04842f585ed200a076c4414105820a31ac6378c71174e395c5954105841a) (q (ReplayFast.packedGroup 6 0x26ca3841b780ba00749349569076a03d41c985b5036e1d841ed900f0dbe2a4c29984e8836f01741c88345101a0e4c4a08401036e01940f28adc836f02d494e81b683cb1b7c1a286fd0e161fa458b85330242164c0f281b70f8e0b1c164939f19de38bc2bd88fb21b614442518fbc81eb0e441a2880d072625043378559087603d42dbc6df068a203437e8b170a66048436282ff05fa17643e38e168b6b156c59d40f580ca12c404d80f48803154c2a38caa879b0f3420045b1814256a405145ad8b5a16c40be81731cb916c678b816f1d1516b677f8f4502ee39a22bdcf470af605f40b98e5e8af73c040bb8e6a80ef19a49bc910700ed150e0448bf4805300a41fe45358da21b645b94515a2fe57c456744c1870a0e1c55b4283a86a085c14184c1056d14065cc8381162113b622a8c768967509462d44a996ea0e0456f44a7849a41e43dc88291ff20d4a24ec633049a055c247854b0862022433e4417886224ec1bd84168933176c5e444738bb6315a1b1c1570862152c1b184178d3e070220ac1771e390fce0df81bd024a521a1f6caa319a10f7e1bb837b15790e4e1f685eb29690e4637c85ed0e2d0b860ab8c85182e2e6437784c9091e2d3417043718da21c3a14cc707053108ce32885d5293616dc10283dd0465083664f820d1701057e1bf815f172e32a4178c88105de055c7fc9500819b1b44377854d05de03348bc42ab8dd62302154c20524190a662e4854283831a9c35186a9038214fa13bd047236109ce37594e084c349e4ab042518b3e1c8431786d10baa1bb4af686711112221c4278839106e526c2db8681292e1c3c11183df093a11cc09d876f10861edc1278251040d086e4448839109e1bc42db84772af1083e7d184f11de9057e5cb8c471899034e2ed8c9a819b220441488870e4213242a68604811b0dfc5aa405d80ba49ec03989d7138e15bc4f2407380e61d3402e407380e61d4c02e407380ba01cc04680cd00b9023610780d306ae0174046862f0da249ec38182fb02be551c399854d06e60e1c8328ae282bf1b444448887109e20dca91815e841f507c02e40cfa2b2457440c408d80ba0234066d27b01990236069808d00ba083c1bf80ce841f0d5c36880730c5e1ccc444884f0e0649eca9382052936507c0afc41718d215bc61b40cf974e2ebc2b7927b173d023602e80d316ae0234a3a805c811b0d5c93d8073019a0234107815f019d083e5b68b790ade2d920afc6d12bda22047fc8889109e0bbca808157283e105a069c75100b9033e10d8ba6819b0a64637408d96562ccc2b78b1e80eb0e84069405d971201d406783cf019e023402e9088810f1cb44b793fd220e09849bc802b07ae535202ec0cf00ea31c402e82f1011a38641b881511922332457c83870c7a11140c38cc3055214d42b78889110210ec1f987bf0f8620e4414846b0c12180413b86850d06021c24a8415094e172c8428817168e1e1465a894b2746176c33782ab06ae0814a2d408d80ea33241788af90c7a017463880cf171a324470c914b111243cc2b78c3f019a575c0468cc3171a2be47e795590b96468465a40cd9c3232446648af90c7a452c44088290ade30fc21d801d12521cb40a8815f02c211ac304808d1986190c9fe9107095e09849bc8b6908d102366648af90c7a38648a588890f7e0e1c1f9911b1969017603a80cf079e01d4664808d15f20e1c7018771019a300463880cf00ba061c648855904e62e341c5820f211109ce1c386792be215bc444888b12de204c3cd86690d4201dc75084a923810236067915f00ea31c40678c01192213246648257171a0234af841098c8a095c7f782e5071a09cc14b40cd80ea033c1e78075019e31c46488e050ab249a46648af9070e380c6008cc30c621cdc29a888907e6204c3df827728fa1a8412583b5092a54c45a3408d910220a4084946480eb033403a808d019e0dc64b791070176410c257838b2526457c813830326f200ac1eb80c2819b01d43ac80cf011a0e2c8af90890ab2433c5778387019909d61c98fde8213054482d408d80ea1d6403a82f1011a2abc13a8c59021215d460d8b6d18de441c9bc94d51b9e319a13ac07505e22abc04682750a823882179c08529a909d6321868d12de15c44889107095e10ec9bc846907a20dc4643408d819e01d404682dd209a25ba046c0cf00ea0bc469685590a36108402e8187011a31bc62c8be71656140431e91c50cc2092c44489390ebe343a046cd2d0842156428d868d12de15c468c8e6f0c7a4714334891712320224125888900ee3a8474b87bf0eb60ec41db827706ae3a347398515011909ce2ac932b2762047a124c75b06ad01d625982f3019e09cc03a8391287242240b092610722409c12492930e4654cc55784990ae2241c5958be70a02133c16284310e5a3dc45a481ed18d2522413a4499aa660e4481382490eae0d5c48d8b3317da133c16280890e5a3dc45a481ed191209d44338ce4874f515c1954075874e033c139946316da2b6c1c0838f2526498403a8c670406140473b43a785e609cc067838f2526498403a8203155e15c41d344558bb646821d3cb7917da0abc64342f384e6518c0674273819e0bc417983a718d631bc56d838702120aa444487bf04e645ec595427398de2b6c1c38c6b04e607b47b843a79f96033c17994bf074e) (ReplayFast.packedGroup 6 0x1742b18087021201742ad8c3082130334043805d0212377444388370ea2156c617877b185504263a9855b185903d62ae8c62819b021c4b740c7858a370a04dc4971821021e93d80c70136021c08487591222017406680f5212a083207ac0cd00ba07940af855f0dd6317c07a8be5053231742ea925910c2213411941e5928a0e3c3af92930406157c60382af17c903365708c83079e31fc0668bad05de0934632815706c21f9c87984ec821324440f3805d010e026c06381090462095460e855f18c60794875917884ab017408482310ab230741c8855f00ee2f940448e971a22344c1ce83b7076a0cd46918e731d163a6c59483670b223064151868f090a3952118c94500b9083621d855f120203d405f86772b160b64842415f8abe3182084c39100ba32145bb855322f22224445810902be2ddc8bc888921e62b840f2c07729aa0f447e98c0682bf3194409805d190a154c570863d0ab22fac044845912b6566c1e88bad092a0cd43af858316623a5c68783b5049624e41528e8a82130174642855316ee45e444490f319062b842768c7e810f01742b2808681a70dfc55a4087818e026c043891100ba156c02e83e111422bb436a80d3112221ec87984551935021e488805d018e0db402e809b018e1004084801d0e5a079c82193fd02be098c181808682bf0b24aac85cb02be1b54448887b10ea43cc3b387351622468466c415f99d62c3c7f0888921e6468466b41098136031c02e81090382057c23f41c18aa2151c5fa415f879e0f8406685130e5200741ed815f0eb2156c6528bf503ca127c59d87f30cee52f4a76889d1d25057e0af8759057e028c44e81c104aa127c56e41c18e823a7a0afc3e10a260f6c2d894f08213026c063805d0a360b242ac83e10a2604241ce8fab057e028c2804109818e1d7c02e851b05921564280805d0136031c28d875f07c2144c2ac8109076e4a3c691410987b63a82066d595088d031e0668759018e0334334809b00ba55a4084904302be02dc80a4109aad20174084815f8aca24442af80f482133fbc1c68c7b0211031e0668759003a033404d805d05ca55a40848e3f02be374c2e58401018e32145bb8bad166231941789178818f100471f80c717322e5c8d886ef0a261b4493f40c7880238fc1f086ef0a261b5438788750ece1cd4063415f803a042471f956902be32145bb8beb175a2cc429a863b05de093c3b5815718c9057e02e801d021255a4172847f00ba100471f85b505c219a48bc86d9110e220444588371ff21da41f085131122172ca0884950b362b5c0e182ef2a02054469141098cd21cb412b901502120e345dd82bf197d03360e08443019903d65d28b2905563182066c0cd0136017493495690aca0e4c10640cd8382110c934809b00ba38fcab480f50b6a057c6748c4d194a2e540668bd282bf2444200823102be031c36a9179019a221c06988ea82bf057c6754231976e2f5c5ec862f093208c20e0c09b00ba070413a95690aca0d8c106cc4d16e21bac1064363a54e24441bb83630dd623048f2436398c22fa4597863106c509d6a31875c841b2eac4608b2c8383026c02e827503ce0e64ab483df041a320c5bb8c6518fe2fac5d68b310daa0ddc1778157086218c4127865703824c5a106c20d08ff156c5c043df8a825662106c20d04ab156c5fa420d8732192439486e303fa2b7456983e10daa144c17783770e4e127c318855b1676093c32b820d09ba247c36a86ef003a3e943f4847f04a908362ad8727193e08342ea83de84ab19bc38382550c5111fe705842d08fe1ab427a8fa284ab096412a84cf24610f862ad8ca887bf21843e042e197b233ac1708caa84eb095c13a81e78eba026e3ad809b1f961d5c0f3809b00ba0f7c2af8ad916d6283c63183e109222224879829918ba197462d43e195b22dac63184b316510f7e7e5875700ba55a41c9c55f16d6318c594862f07c249a45d242d985b23fd4418841b00c90e4626084a886bb0b1c1ef8b5a858f0e041bb83851591079e02e856501371d6c04d87570592017420082c706ba079c6428b7718ca2b8463f917f11023fe42888b311faa2eb4177916283cf1d5c0f3836d8ab610045db8cab15da2e048bf86db1935079e3ab855b060610046558aed170232948bf888921e60e4464d8b3b234219741b68787226e172c64f81610d7e30cc0f3435d8eae0e741c98c8516ee2b8463f851106ba2cc2288d42518ed0e4e02e855b0eae0e746558aed170232941c8835d16750e46a128c9a858f026c3ab82c900ba10042ac8391058e156c6528bf50726127c74b84e71f4d140674b83db8ab60e4e2a18aec858f017404d875707220b1c1ce4391880232145bb8c6515c231fc5f5862f0a2a022424f88891026566a164c5010fea0e1455f42c786ba017404d83730ab62cec0f2caed194a27e45fa41b789de13dc77b409b8eae1d6c9348e3f2ad2026c07acbad190a2ddc6328b3118fe093c31782ef0db2055c3b5409b813655a41a286fd01ea4a74090c05f199903d694e878c818f156c65540ab8c5a16ba04dc05d068a203437e8401003a19bc1c983911282026c58e90bd162e048435b86c505fe0bf483980c701ea02ac947898481eb1bf42ac85330c96404c3e3825909ca24da04dc391072619bc1a2880d003a0ed407a81b70876192c2db80650962)))) (q (q (ReplayFast.packedGroup 6 0x47143289276800b0ed41a28741128e280420780110e1600cc31086c901be08a42798e53060a0cdc087844b0b7600146cb8db31be235c46ef88ad0bc9112e00888b5116e112c033905c866f1b241a286210e8213cc7298305128e280411480df02e2103c008870b006600c49bc85230b6200d484687db066e05c40198031006a54b499e45238d920d14310874109e6394c1828947140208a406f8171081e00443858033006222d484687db066e22d40b88638866f0cdc6c444f3872a05c406f8345128e280411485230e1616942d3929d0c9a366c69f80370be613ac27993b31b29193694e8171002200cc018933d271e192e6a685991aa1148e1ca803300620d142078011116a423441185a5128e1c2c2d3929d0c72366c29193d709d64eca31cc033006243720e3cd810fe2071c3434615a56a4c6445b46079b6e16646d94605806634046d589a91c2917b62c78e0c81af02546c280d719e9024e019934b012635c22ddd35119e916c668e8d310b3234d206fc0951b2e037c6c244c1898200ca291cd9b1a7e148c6ca453b80660f446c585e11a024c0c6b2444b82e20044385803300621db485a90c11c6e4ebc68642298c0a16ec1148da8881f181c4c08d9a82e300cc206840f1c6d004601983d10c2e187c30785a50b4e0044225814d02e2109c87d80870eb6500465b84dd08da14a40878bd1014a124a276c24310c5112e00881710c2e187c29484dd089616c446685f10a7625ba23bc03307a20c242d5817d19f1112e0088171084e14a426e85a50b4e2f4401986170c3e1b1c23b874f00da325c3a592192466112c23884451c66461c9b844778c2e187c4b7882f0926021c08780a4847f38f42c88d9e817700cc1e880fd09ba02ea0b8c0110a520044690875112dd02ee23293308023004435d86b327b2004405d823f010e1b241db83bf063209043c58fd681770ef400840838eb6215a008c0bb00222334041894702e2025c02f823b241a403a164c0330062103c30391ac82e300cc1e886bb0c3e1b1c307931908d2091c95d850300e604b48708a7518362f9c71494bb032a3472041c615002302ec38586bb0c3e1b1c31084770b620b243a085590faa0ec44a380971196087c908823b0022053c041810d2216140c09640118066103c35d86c70b4a169c28380110bda4ecc87085f281771aec30b861f0d8e1b0405d88cd256a41dc02b804319ce4384249835f120e13b498c40bb8d8205c44a380bb08c20d7a05dc6bb0d8e4c6411680730a06141c95d814f0176091a116c6bb0d8e08b40a7812d00e2140c12392ba845b4c6435d86170c3e1b1c2d285a70a0e4ecc24490e123ea064453a4171822a24c438d83b126421c2c98c8171232e021a0b8c6210d920dbc019803102b235646ba8d5d1afa02540b8822d0b562a344908c870ae652e230dc2410c35189e36485a907121d5492392b10c370c648074615867e402a2f9c033006246b409c85f288c311843f0423f8b4a420c8b9823e8c2715942b488f88c0f04ec09c8d888c0b16ec6e84171827235d40b88e0c8be704d469f45ed807200dc6a142c98fda0b2467a81751ab116c62d88cf51b3e05dc6ac44a786f6129a2f4c05700a213122ecc10311f9172667f8da11ab605e46c645c7a046003419087072581170e0b391ff204d16de19e800c8b6b015c02a86a48b6335846bc817d19e1079636881e4896f0b9c25b45af82de3a0a2cdcc4d0a2629e22c1c40d26cd150e1c08a448a6b1afc699452f85f61c245d143a7874e0c9228ad2cb06bd14461c283871435087619092950439140694e8d9289eb008400b801f04b246221f0c3e11ed513b623092c4898310142078e3089670e141bf8a388953016c02f92ea893338242ac447f8cc601b223dc4590ab111de6cd8d7502de34321fdd01707f504860908a0888b3535427294d6855f2ae42a38553151105865cd8161005508c6157823086c7132c9bb8cb90a0d072e095870909be56ec1b141c983960724a66444b9c0e33042a68c8a888f2bac1628b3688873ddc7c5826d1d350f860b78ea08557132c1554087810e0f84119c12b0e12076411943e1810e04ac1f0900b03750f8604384df0e1204ac0dd87610bd10f7e2e085d08383070470243db845e14ba1c9cf951e3605d474642af853e0aba1c8cf7d1f060a84767436d8e121e3213ac27523c50d9e01591252b850d8e282804323a10d8635786b50a0d0a6e4c2829b089638721aed29d02d10cd67ac816f1d350bc65c7847708f63b5212bc0e704ad0b1e09587090bd1034e1ae82c701a50b6638482d8818b534c062846884af120c12b42e18bd6171a16cc12b239e4122164c7ed1b150abe1518ec885574a7414cc4dd0a0d09e620992a484eb163c2c68f4a84c74a4cadd42578836130a12acbf11cb508ce1de8ccc84633dec765420d828a44ca0f3c66b29cd04260f7863904f103d6630855d184503361268727291d021e066874d010e017406680f502122d845ba8553283e2dbc3a88b730a6a07943a98b7083cb1754aa390571b31042602e8563010e017407a855b16c503d604380cd0212079402e80f5019a021c08481e500ba079c2ae820d0ea6317a106c3850caa126c6248c610baa507c62e41e78ea203320f2c05d184a1d440f287531841079661183850aa6507c60f85d50ca241c42c68c488213) (ReplayFast.packedGroup 6 0x760048033003a4ae4720844d0b2e26da00ec0630482087c00285a508564e2c2f7867900121f2c02f801d0b2e01a200ec6210c1e0a546ff8095006600c447b89b7159a05f42dc8d0b026e1034857801c80bf03c4051804d8712146a005c01500120014019803107a2367c04a81490016392c208804d088a119464684271b8a03b495a84eb00ca35e410f805f1aa600dc098912f0231017e2758009006610bc0a78e3300e24dc423e8d36809b002400a81490016392c6cf8097084e1e0405880091a22025c01980150292002c72584111b3e025401885a91bca013405293211bea04dc05b805b046a4dcc6e68679007242cc45c826700be384205bc60f0b52169c10081ff021e0c5c92240b1812a002401983d101da2d64962939f09ce01946bc84711a6e099c10f84a903f6062c8ef830506122f7c6dc40a5801200cc1e8830902e1025e00a80090292002c6cf823f001238f472580050066185c307819d02021a6c049844f1a2202ec1438242812700141ab85a517ee173c5fc400b8012367c04a8005006600c41e885a50f9617bc078842b00c6379433c938b1566087c1208df51b9a04dc01c800b216644c404985bd053a03ac296931c801700240198405081a38cc71e810d085e358c69b800b1aa5024e0048dcd007237940198031216644c413385bd237203aa031c00508bd012e4dc80051379007622684aa802b0454004c01500120ef485d40158012004600285b50086010401f86bb0d8e1694673876321c2243448389091216173c9a389328013002400a83890bba0044364827d0776002200ac00900920eec2e94011876a002635d86c9002a0e2400883bd125e0054025801100121d3400e814521f602dc1de8389012e029435d86c9136a0c640318604801300541c480110d761b241de892f00961b243108011002a183c1c480a5012e185c34d83690e9a00741de86bb00120c64031c2ab0309004600a8759002a1d041c480111a0e137405285a90162024c0ff806300b6155c262409380660f4452d89b50bda024c9a340b1800a06746f48da31a2a553c70a401189ba029400286170c1e1a6c98c819d1b46012c70a80df002205ec95b40a581ae0052025c741002b183c30b80a500921a6c26e8753002a012a052c0150161012e23d93f712dd005600286bb0c2e183c00a804b014a03a40a283b7113616a41de8189248e4b8c9cd810f0931029635d84dd002a001430b860f00964c6495a86bb0d8e08b402e82ab0a06043c95d80a5048d02c600280b10faa1562080c0052659012600286bb0c2e0122078c0050751025e93091be8127024c04b40df8c1e185c34d8005006627fc6f48e411c924c9c0978139116a304a06bc0052675025e00285a50d0e40d457e8b0481071884307829300660f440e34011800a4cd49a7819c80131f54002803307a216942f080df1c2a26ec60240058012004400283bd0106251a008c005012e053400880f1084e019436480d7046a3f5a06bc011000a025c3ad8cdf077e035c0a681070c1e0634078803307a21aec31086c90d820c641498100831b137404bc0d70d9200444a3809704763f5a06bc3bd0009004600283bf031a0734083803307a2119430786dd000a004430b86210d921c6434d853106d2035c14b851b1c2224fc58d40d780660f44232814d0c3e188430780e91926028c9db84a9003e035c14941cd89ba063608a80050eae0efc0028345128e041c01983d10c3e183c2d4875b267e4ac40ee855908d2062497192472736043c70441898c421b24307831905264a746d24185922234b41ba92a682e3188430782950b7a1a1a083c3b7000903ae6f28dcd054234da06fc0331b5616ac70a40d799aa07ec5e3409384d609bc67c400580120012033c5a90516017e18b8202801314a40088b89002201b43a789f713ba156c4f540058d820d144a380050012017c04b806706bd017e364805f0c35019e0028345128e0024313809280131b041af8345128e001446680fd081e004438586210b4a037c04b88cb020e118402a805f043e08ec9088e3901ae4174807931f08e21114033830522b2059c0c380090efe13ac1648d9b067634d2004c0330ff213040048dee81bf1d040028093802200cc1e8861f0c1e18540c440058d820d7c0028093068a1b244a3809704820c6411d929d23e5024e31086c9000a0dbc1a28947002200cc1e8861f0c1e16a406f8af5083e082c0c2828508d216ec0499247063237ac0758d971ab20c1c227835916a503ae01983d10c3e183c234933d0c0e08a41ac827104564bdc56040938b7600cc0b880931b2e35640758d948127099c2dd8095012643043cf933d081e07340c68dea850b0d1406f80050d9216a48e5827d863254ba105c0df0c421b24002836f068a103c4a385a9041609f492383190eae0a146c58d650a7606346fd427d868a001431086c906de037c10589470a82172c008838904fa07b44f995a313f5082e4a386950586172c00886c90b4a16a48e589f313ea269c4fb83190c5a19444c986830416363c4b9838913f508a60b8933d0a4a4a7432540df800a0d141e040058a820d144a385cb081e004401986210d92183c2d2837314021d040028495012e232c083846100aa087c71c80d7052a111472980df021e1fe4891810d1c62163c6ca40df93f625cc4fa89f70c7a)) (q (ReplayFast.packedGroup 6 0xd5c39681cd079107f608481410e8a19e4951414191c61b8c3a68a97028229fc2b88b9314e905063a68a970e5205040fe8a7f0ae229d4384819d0555050652681090eae0d5c4ac8a23049a05042ab8a7f2b1e290461d87e721e611545464141949a288c084874d152e194c4ac8a5914fe03b62a580ec82132a440848753152d0426548875b02122a443ac9269149a256454a837f02820d5c54a86d112b20abc39a414192b249a45268a9506fe0d5c44490f3028229044078a8d03da18d4a1983b90b96173c1a88a30828322047fc8889109e0b941ab8a9524d229341d68a3104a619ac91782b9151e0814a898a8c82132a4451182f3149a0d2c1ab8759152a2a340848a3112b20e1c368827d111243cc3968141151e54341098a41033a29d2084ca8d144625641c386d104fa22243968661021229041c581cd17b90d469058a8e86972a441798a4d021a0d1653a857114fd0426125863d12b20e1c1e38a59021229fa179c75b14461d6454a895906f609341ab86d104fa22044148ff905e629641a98a7e85e7288c3a28759152a0d541a5866b0c7a0934471816702b229fc2b8806714ea2904a6d870927d6549c25780770bc604a410b826e8213167412590f30f7e20047e98509021229941e882f315210cee02e8958866f104c9124333941a4dec4f8857713a50c9e278811c8613021c4c14029883e0f7c2e0802885230a445018a1c860f06cc0e642db88522aca16bc1032375048e09187090a56141a06bcb9d0a6d034e06980d6859300fc88942bf89be0172066c65b0b3e10cc393863d049a31b406686ad110214e442442a98ca210da150cbe517ce157c2ae8beb24f62f6a14bc1cd10410a560f685b685271bec36f84cb02290a2e2ce85db10a10a262898472850f1ca40ce40eb867a171a058c0eb01610a1600681e10b8d09f631e873284f73f84138d0eb08a9096612c8e2c81af035c72240958da24a02038cd47136202545db404b80e2012a137d0732b9a00aa132d0cd0631031e32b80c682ab0554528420f80f2501a0dbc1b7041d095626594c6848f05540ab8a52800b001427a4243800a10fa106c0050419090600287d2847f001416d40cf800a033a116c0050d2d08a60028264841700143444203800a390a0fdc00509c507e600294bc83c700143be41cd800a168a0e3c0052a79067600287b2801f00140074199800a12f20cac005113d0576002815c83270014920418f800a46220c6c005280906260029428802700140094185800a4ff20bfc005103105ee002848482e30014502416d800a48120b0c00509fd053e00291a6829b00147f2412f800a485208cc0051fcd045e0028628822b0014366410d800a3312083c97f22fe267a078c6d101e10406444884f29660aa442c40fbabc6021a078d431104903b60ab841681d70dfc1c38ac681d303a42a18a2681d3021c28840df82aa51cc5da40d7931625a41bc896681774a4c0b040b78c8a094c16b8289215102c65ea837b1619029e17a8326812f11544f340398da2551c4438837111220e43179071104a360c67294970072088c2508096814b1bb40494097827609e204ac15515f5024e328953e8123421c55540839c9e063c0ca8ede8097012c71281951dc101c60cd8e2480d301a40d3819b035a3ac2034c0691b823c12034c18f03323ada033c37902d9018e1bd849c80bf143c671404da9ae1f3a00ac1310029012e0c7835080930b5c6eb4045872a07e2019c27b03c5007667383ca802b064c08b4003826a000a008c4090ff9002e68b880a801318f41d94005801600540a680050c2e1b243078011077e00246fc869b24261fbc87d40098092002c004804480230054005814d000a1b242d280f108562c6481d938b2091002e008800900660f4400e8465191a03b400a8427088a001430f860f0b4a169c025804d1b4610440a48dc5256a0194275800b09da27fc29683fb1b2a0f0c1e987fb100a0f9c4998235181e020a005c00900660f4400e8c8d00964ad46ac804d1b46002c0338333014e00cc1e8804b009a368c004801d191a019c1998005002a11946e2866300c6002c30f860f0b4a169c2a38c950a5a0fec02f8c2a80c7012c0268da300660f44004801d191a11942228015000a187c30785a50b4e06742968dc507f613ac6ca937100bf365435d86c70a1a11f498a814e8097002401983d1003a119464680ed002a109c0058005009605246e292b500ca087c2c584eb012a00cc1e88009191a111400286bb0c3e1b1c30785a50b4e0674080852d048605cc1fd8d6f0a1a4dc43fc814f01f611f409b8071270e349a025c00b0b16012a026c00900660f4400e846501220052025c00900660f4400e8c8d002a002c23292b50122002495c8dd91af90076004800b003a00cc1e886c100be01340318cf508a6024c02585470a2a06046c5831706662fba031c00b003a017c026858b001200cc36080930202114c2a5851502fe340418b8477190d017e00e800b002a017c6ff80930096018c2c48d9680c7165c0be8d0a80bf00242e580050c2e183c359851b07121d0c0519461057e1a6c331825513fd0076005801d00be368c00492b90066013468a84530b1626da026c04d09cd017e00a8091003b0054005801d1b4600540318241000a00cc0058d97089a1f2c310860f00be177c14a85891599) (q (ReplayFast.packedGroup 6 0x20ba1e9c55f079d0f2e0c1882e878f19dc16a9448878715e4033428b8cae093c14543b38e12080a1d7cfcb15b90eb62c68ec2874b0cf4a9383210e1204b21b3c08717110d860ce82a0868b176c36986530dd616dc0f684730b1a02aa195d4d111110c2e3819526857726fc3a689c082db05b41a542978c92465469582ba8173019c05c89650abe255a05cc0b90e9a258c395830b24d20a5c4a7838312a10c2e3a6896301721cac4a98379052e254205cc74d12c61d4c3a8895f12c2019c31786d10e66222441c87032412507c4aa95a512b9005e00b80b88283005c0a04259802e0962137c01704dd02ee00b80ba85c3005c25b42c9802e0b82160c0171281033e00b80ce83eb005c704411f802e047a0eec0171c7506e600b892a8363005c6044191802e06c20c7c0172bd103be00b80ee82cb005cab74153802e063a093c01723f503ce00b9118814f005c8ae409f802e049a036c0172249019600b90bc80af005c8534055802e41ca029c017099d00ae00b802a80a3005c03240438b1e564201fc01709ca043c5b3403d8e064824a3a8703007e29bc516941f14d200f4020c75114d900f632b803f0da218bc033855320e21cc42898889110e29844278837007900fe33c872b010e49eca0f95e30e0651d492d85f105ea01b403995272b7e07c42db83b70026135c25c84bb160e22ec1f9403d89962d2a00cc91310c1005e00b874d0582413c1b3809f00e5005e160904f06ce01cc00b8019007e0b0200cd04f007a010c00c848b06ce236c2b188d8802f413c1b382c100a6014402a8057002e021c46d856511d9005e00b8040813f00f402180190916413c1b38153122a158c47f4041814e1d7201fc09f010d006e396819c8033005c029805100aa015c261801903ba4a1c00d8974803300fc00b85e90c8e00643718367288e0b24472866324d900661b3801911b6014c02a805100ae010447682c10aca01ca00cc03f002e0b0404385e92b1e00fc00b80188083005c0288057068a130a01fc01700a2015c261927b002e03cc3ae401b8582014c0288043007a0774043940b22b100662ab85e8802f005c00c83af1019006602982c100a2005c185803f03ba021c00d80ea802f005c00c8041288e05920a9c2c10c2601ca020c03d007e06e402082fb0ea6014c028803d007e015402b8191219223b438488db0aca019a020c15301e601020a9c03d007e0642020c7530082014c028805500ae23b446988e70da2054c0fa88d082a70b041d0824f074a2372039c07300cd01063ac8753058200f40a9865f003600fc0208087071603aa020c94d02a6010401f88e905f60cac384857f121d054e0a9875705821d4c1b088e9014e021a1b0c94d0af224720a9c30b0582010400c8017007a015402b875911ea250c47883ad11de0b941d9816311d2054c1b08935125a17d42e78c0d1e310ece3ac83ad11de0c2c160801b007e021c1ca80ea875b0c2c3ac88f1075a0cf440643ad8582005c13388f506f600641ce808702c623a40a9839f1e390ea631695c68713209c95543878dd6147a04fc041007e1c0c04f436f8a9e360a185c041007a5472053c041007e1bf419f80a68583006400b82c1070e05ac01e803f03220c2c45142c1858223241b783ce86cf00f401f818707120d9c0c8438980a601440ee4387877a2032160c2c1119e0dbe45b855f11610d9e0c3903886c3010c020866523b90b06160875311850b063a888c70dfe22fc328872f008200f41b088a710fa19d415b82c1114a0b0c12e8b4f086d0d8602a805706c222ac317805300a2010401e803f1042203445483bb07620de4118942286c30bec38190c886bf18f41dc898286a71954abd43518d8607ec2db434b906606ea02fc05f1f26162c7a14345807a010c6f190670bd10bce17a814e85b30d5c5be899b010e158452142bf8a0a0d8426595632299089e0d381a11de5078e0e681e30a0d084e2b08bb6827f038c0e840059a921ca4371813f00ba1d344fe822705221afc15f8983134e093c1d0821324c226dc26588b713ca10c4ae289f5177e1e9c4b9862b0c6204ac17f82fd13ee00141b342bf9a9204fc02e88b701dd0a4626587090229089e15f813e842704fc02e8759076227dc33182d883fb132cab841418e5219040c7413f80ce1d346d341098996496a041c1cd010504063e4873280cf07f4526895902822a541bf81090c5e019c51883b9152e0404a0f8a8e820304240338a310cae25640a08a9503fa29341bf862f11c2237c1dc8a970ea21c0c1ab920904a22992033c141152a07f452681090c5e04fc511824d020229040ac8066820304040828a8e8203050454a9475152e04fc511895903fa29341bf8213068a0abc8e285290201084ea3a8a970de204240a08a9503fa29344ac837f06ae089c1578a75104a1c24ade413fa8ea050409f839505aa042433c8b1d11360744071929e827f04fc0a08a9514821b644ac81fd149a0dfc084862f14fe05641578739110220a47fc8c3b0c1211ac29f8a75098e1c24331929d0a0d04fe4ac8141152a07f4526837f027e22f40ac8d66827f050416a81090cf2238ca3a922f163a420c8b98291025e4edc9ba9567027e261c886875c83fb49a40a08a9502122564511838703fa2a5c3a8941f06ae2a3c1578651086e209416182c5040a102c51841fd83fa) (ReplayFast.packedGroup 6 0x447c9ac808f041605ec7ae8445097d0746115822f048e14842d640dd88261e543c7908d066e037473941a98536038c10483070352021c0e842099a2605d470941a9860a082404e81a905620a12104c3bd0535027604e83bd04a2027410d832083530e4c0d48208843706cc1d241a9835205d452b8f9c813b086c124825105360c5c1238315061e412414d83150af60c5c18287a900ba0e541da89450b5a50642218137053e027210dc25105360c542bd8317048e08ac7078305039a2a7410d824084a3094414d929d07620c82128c087027d09262d78f38848f3cd40b78e7e848339640b78eea8413082472c421b81f204cc9b2420982ea3be20dbc247151106a672c8e8b1cca3a6c4628e8c834b27842a28a0e82730174033409f827203742eb409da6d61ed4110407780ee027439586b905560d9a04ec7290e5a01dc069839d013a1b0c35c86110d6213a4709929d034a56bc0a28d670226009400f883528e2340c87d8177013e0e3c43c81b6834b1cac36186b90a0e047a03bc09d00ee1cac36186b90d621ca40d287d70e3e4abc98881a909d21094a9342078b0e163c6d041a980ee1ac435c81a5013a1ca439587d70e3e4c449578611087606a427294d305b6549a0d4c6b90c32341c9bc848d03e6549a0d2c0770351027603b872b0e5236fc30c86110876027427084dd08da4de4249409d834a12b410380770c32184421d825710f221a404e84dd08d906961038611034a107443c83fd2392534a0d2c61108762bfca429379034a0312103c0770e5618640d48529106220ba0d4c72b17c5069626d947080ef01dc22c4107820e28620d0c429096201420cac31f02b9048e158913e821304240d281a11d55042675b81a91dc1040602484cb0e021cac0e682410a0d033626581cd053101260028109010d001600480490e021cac17980048093048c19d40099b5e001403395e30675001606689a707f601244fb862f000a2d5c004898302020ee44fe4101819a269c004898313260bbc1fd86d9000a2d5c02489f70c5e081c19d8701032a0402103c0cd134e002412889828013264c1fd804913ee03340028b570412311c4448839109e081c301800912e6094c317875110fa0d5c102949b213a27d2104c2070c0600244b983fb132603340028b57134e01244fb862f13fa311c91789f50de20824033833b08164b2410d4207801225cc1fd8993019a00145ab89a7009227dc317820713fa194c623869d11120e8c9178067067627d4205872513c9081e06689a713260bbc0028b5707f601244fb8c4711023fe4103835a801300244fe824904ab51d44c14249849202e406689a704a3264c1fd804908f227da124c00913fa03344d3824d000a2d5c4c9804913ee0fec390805d24f653244e389830caa0b144f2843307ca27ca004c0cd134e09341fd8993000a2d5c02489f70c5e194c7f0800906be2204033833b002e102c4f294d913e9081e066800516ae1c0c0cac0cd134e01244fb83fb116622d48c18983073e195c033833b24f6507c3ef89c713ea09441ab417f8df6132c0bf929c819b01244fb83fb24d225cc0ca8983019a061c1568993284a27ca091c12313ad0656a3a840f1711048e2b989e4809301243a989fc809301243a28da6819b019c26f833a80930cec03384df00ce06544c189a729d627f44f2833b000a0fec384812b002e578c20589f513262d5c37886d905de03344b995650092132c091821106c5065612494eb13fa269c1d0833b00ce0fec13988930b42578c4c940398caa1cbc01c8195068e267cac18c48832b00e450595e3066500e610381950caa1b44317872f0d02217c3b395472bda151457b80cf0e0200e2103c6550da218bc39781950d02217c3b395472bda151421041958bb615744f940938aea15a44f2400b9a7a1d4400540398712275a005d41f040e3524005803906ae15744f6403989d6111404983fb116627d428d80388127132c31880930a1e10442ea86ed2916218441b83710e1e1b3c36a819505ea2672049c25507ba024c208c55d13d1024e3768092840f19e40058411040e275a208c563071315f419d40938c6217540498809291509062958240801710ac4e88417083e10fc4e9844d1342002c21b898280170e244b6843f13a610ac4e8841f0c621114217957910c221341cc82d5245e112c0054389887e11344d089d30e46104420f8631049a0e244c1842f2af2271442e843127e6272c199801714150e261d082c507111136215801913a1112e102949b139510fe215874d13a1104621589d10ca61042215c42b139e107c4e3854f1b06272c21f941f13a510fe3a28d3c886f0e8491b89c8885f172c2ea920b139510ae3a88d3c883f11144d944178eae273a208c74d13a5103e6b480ef1a79102e07789c687f700144fd43e789fa1bf49cb43d389d62e221c7c9d706de278c93d89c30aba275205dc30301750dbe3a28b8880130e8c00442078ea2277424d89df0e9a507c4f0836f13b5064e52381ef145102a62ed8670814f081c3db87b080331d340c9882f0326029c1c792610eb20f3c3ab818728c602a402e83d307ce337400c82a18aca318200cc05d0aca0a844ea8c5b010e0bdc2ed801924b10f9e2b28c5e87a7064c1e9805c87bf05341e1cdcb191505362af83c2814f0e3c3718fdf0e0e029c0a6436786ce))))) (q (q (q (ReplayFast.packedGroup 6 0x15744e840e38aae038c0708a1901d249ec4e840e381c634f408980f901c600142a08121025e156c1c7412f86fa132c097855d139d04be38086d123622224443884f0aba20dc2f8864f0cda199c4e58b4b1399048607180050aba25b208ec75312f1044e3a880e301c200142ae89d281f3038c07489a081ef1d444d640e98aba0012071c0e301c2039e93d89b081c7150407080e301ce00141be927b142e46c453b888913c643cc265870500ee462c50391a1033a036a073d27b12fd038e07080e30ea225fa071c0e101c61d444d840e38a82001407080e30dae21242b080b924f61b6c06d833f05ea412468440e38ea2281a070c0e1000a1d142af89a50ada02e426f8b8881c300142ab80e10abe27ba070c09301ba00143a28971138a0df41af856d017203bc5c440df8ab6001206ec55f0009036e06d899f000a157c4c840db81ba263c3a687530ea22674002899905b2144c06f907101b5037e002874d028e267206ec74d0ea61d444c8899d05b2266400293ab131a15140f280dba83e265a06cc19d00b9027e2cc809e81ab0f2c06b40af8d2208a2053c08701d102763698876811f135411f406b887a4942024c04900b90186381812080b30bf4141401d80da0072028c0ef03210136298853300a101169498fd5043900ee52a8379155900deac18a16805f3204629856f194d00b64a2837b1ca100561138f1d03563b7a008c6eb074209dca704003800235ec00185c91a72000c6d0818b0c4a186439683b51c3e0af46f382a31456055c51740038e5a34e43128619077e0edc70f8de7057a384c0d182a306b228aa000c011000204bc00180150762074a00ac00126f2056c001401180024de40018395010d000e00093790006070c67f812f0022021a001c00126f2000c6bd8f07025e05c40438c432bc60114016400380024de48e180150006021caf18045104200b607580bf12dd000e0978d2b0d72387c6aa8e1327d6000c0cf84b2802b00040708015025e02bc2e44015a6f2021c0d980118b6e0cf40eb400381be06da000c00300223c1c000808705360c5478d8137062e3c2c1158e6501aa0c140c383310fb21e840ea8f071af6163c2c881bb1e623cbc09e83e703f5004600a8001010e051407180031af60c1c0088ee5006e0c14732802d026600ec27b84f11e5a3cc40178cb909c23cbc10f8f2b01b2160a01dcee502660cb41828187023a0c849f588210e0e1e5c4b787dd017e0cc40f8822b1e1500560008087000635ec0ce4001827e0002008c3bd1e3500060018d7b039a3b947328f07053600441828317062a3c2c78d803b0002013400a85ac809b0ac443f40018076000c14d8011062a3c6c18b8f0b04560c147838d7b039a3b9473280011e6207ec00a8f1701ca08dc158870726b9005613680151e4d00ee001829b00220c5478d83171e160c147328f071af607347728131006e3c440268f3103f600ec02c8f2f09062a7479684f7023a505c3cb405980b210342708f2a80b308ac06a802d26cd00ee0ef8ee504563c1c06a8131006e0164797803b080e10347968f2b09f2454202ccd7b084e0662026cee51e2208ac7328f0701aa04c401b802d0002013479790fd053a08843d78765080601aa026c1df0456104c01dc0a7100e0a7443f8f168003399478380d51dca04c401b802d08e2000479684831e5e2a7406e83268023000c7328f0701aa0a6c6bd81cd1dca00b401d8023003e40240898f1b00c205247988059009a35ec0e68ee5026200dc0358f2f0b3209e400884eb07f23cb2035cd7b03310136238804d00023cbc2418f2c80b30894115822f1e223c2c2908f168077000c7328f0701aa35ec0e68ee5005a00ec80481131e3601640a480c11e6201ac112822f1e220ac478b406b809a3cbc3d58f2d0b1e0042026c131006e104c2cc84f1254900ee07b80031cca3c1c06a8d7b039a2a74026800309c23cac14d8d7b03f603dc0e68ee51e0e00dc732802d0e2a01ac03385911e5e00ec6e28f2d09d610140e4406b8536000c6bd81fb0e2a138479581491cca087c5848f2f08ce113c52e8a3b065e023a026ca9d1dca3c1c0988f310b1e13c49da85fc805f106c017403b884e13e4017c257009a142a003c1552ae62eca001c1a9076e06a4001929d062a0c3c18b86e7060a0274707833502ba091c2bd802f032a0f84035813b01ce13ac0b0914d1ec20f441da803b081216b406d94190ede4a948d6800721661eb42c682a50f2607da073c195039a4a74373813d063e004c08a84cd00ba12e407382db278a09a47b78ba11ec21c342778c7480d705bc0018e0f039a061c0d4929d062a15ec1828e4d076a04dc2d680db2599000e0d483b7153a090407c806b07c204d41d8857b0006225c739878f0f3a39340ea83b501b505760e8808f876215ea035c09d03520edc1d8857b03a202740d483b71c1e090419a83b501b616b429a815d0d5e13540a480f9153a15ec44b88c50f2e1e5418287cd010e044c035829d056a0acc16882cf04ce394c94c873f048e506408b8067065209b488f84a3183101ae00f95dd24a9000e0d483b5013a06a41db8e0f048200dc2bd813301f22a7444b87950f2243040e8806b02de1e3c19b834f011e091c01687970f9a16b406d941926da000c16984451ec219e40e7408f81ce0c5c2909299010e036c133827f051a) (ReplayFast.packedGroup 6 0x28a42b08aec81230e64043874d01320f3c3ab807102ce02441098a548123021c24f844501222a2c5c081c506ee3c0c5e68f1e8123021c24f84450ab615845238a7d06ee132c78f84bb0e0a024479185f7200d04563a68b0b194a04540438561155104563a680350e520454289819d18fd045604c874d073200d41e7959917a63294394819d19a631fc26b848f169220b47f68837013903465d695e314a902663a687590e5e026415d80d1010e297c5fa85611801034604c8bf501321ca4600855b06c1026604c80d1194a284c04380c5955203062b08cc28133191c2ab9261240e0ec41b38663253a031201ac74d0eae00d450b875706ae157c3ab89ed006b030404c8757006a0b643948115150e15c40ce8a7a822b1d5c06083570abe03043ab803505b20d5caf182a081a3155cac740c18e9a1d5c6548099155600d416c83572bc6156c64140a99e523c9433f8f1481331d343ab8357030e328201ac75706ae1d341828087194100b6119907c801b04ac02e800d023a2e22006c05d03660efc00682b7005a06bc0439089061602a4728803506b20edc11840359c023c341538eb4801b0edc0064031854602a2006c1b3077e04ac092831f06360174018800d042203a41608035036225ba029c6192aa500d6095841b086900360ec83bf02560174018831b063a0c7c0ed8053042a086416083670dce003404c8035083a106c5d0814b1692135c581875d048a07fa01ad3db0b8a183430c8b49015e135c01a409985b6179c164814b0eba40745a4864909ae481a029c31b025607c4006836680630c6ca3a941f03e20034043811c805b0484043833d035e04840439089076e06cc1df80310256017417a8319021e0c2c19186b90dd2014c01680c080a70adc054402da41a0c2c0f6839102ea014c4b7802d1ca20be4147828102ae301c0a983af013215948d28c60813331941448ca880a734ec7c18f1502ea3a1a018c12b006100d6903875c8063048404383b7036606bc1df805d05ea045418c82c1063e00c464b820312de052c20d8d4e8063100c0f0901d060a135c02984d509b2045c1cd8099107e3e2c7698f971f6e3ebc01a80d1045e00c42434121800a04740958b88823b49ec08e812b071d04762b1855b1389045e08b8f271d3605d47ce4117822e3a3c0bc8e62822f060420a40a9a47202a208ac239046a0c62084c6b905261bdc08f4107810e053207fc553017103e604380da81d30bf4a8a40e1821206ac0d681a71d4d031638491cf064903067008f14815f1b7c08a84d50e3d01ce805900901fe0daa019c033077e0ed434587530d3202bc039811f0182021c94e806700960afc07e845081830efc17482e500660ed43a98073023e132c1dd82e70dce04440b2914d28c2106414d850304c643349274073815e0efc1da8149014e0174039812d009603f42e1900e815f0efc1728033076a1a64348868b0776052c25c80af053606340a4900f04c633f413240a78a56149c02b40338eb203040198087077e137403382e5014e1a641da8274806700cc062812d05ca0ed45ee40c58eb2030401980670222135c2ac82e102960eca019c75901c21a6401983bf05ba0ba407481bd09ca156432180c481d30b9405740e18eb200cc1df82e50ab2139408882e128d236ea019c2e5281a00cc39488bd0ab2021c272811105c236ea06fc75908f500ce060803300ce03ec0394033877e137407e80c105ba0b941da83bb0d161a443ac869904ea029c06f82f7204e00cc18c40df831a07a46ce81168183061c06082dd227e059c00c92850ab2441c06b40c1877e01a40c383bf05ba0ba4060887f0042007c03d81410ab235b40c240438086331c7ab40dd81ba30b42ad8c2081bb158c2ae8c5e8153214c59d40978256498c0434093812625fc00980050aba533a049c0dd002501de4d6837d1429004e00989ef00ee1d344f8401380ee27c4395801313da03844f589710126275438080a9111243cc179809701b502a67f082f301b5024e04980a901be260a071c107108e03a2054c97101c227ac00989ed00ee27c4054837d070603e44d240a9858a02a44f340df92e203844f5801313da037c8bd80db0706311c13889e681bf004c4f680e113d61b444b88633134a0df43998887106e03a4002409381c227ac03b89f10cae095203bc01301c200e403b89d50aca001203bc9ed0dd61d1403b89ef24c20064ac78373134a036c1f1840f130501de3a295068027004c4e28751012627c2009c0df0dbe00e4002856513aa1e940b485290df60fdc94e914d00ee0bd400940e181c200e4a2040e18ea634f201cc0e1007227c43a9803912e2155c4f7800501c627b42a086d12302221c41b8889107203844f889eb01d2275408393ab1389041ea3d89e681d31dec4f340e381c200e406fc75113e100e607080e30072037c002872d033a341206fc0e32a0600e607080050072037c2ad89e281bf038401c8541000a038c07480db12fe1fd42ab810701be285c44387d10db21cb414982ed140e07bc18640df911243cc503950d011500e607480db01c200142a08751007245fc44490f3023a157406f84550ab627249d589d881bf037c4e793ab13bd0476002855b023a1d4c4ee411da7561d4c089c55d139900e608e897b24f625b424d803881f3540c06d40e9800a155c0708a1924f6)) (q (ReplayFast.packedGroup 6 0x31c623415d82ba058404381af20f6336ca2183b7076a44d404c415f86ae19e401782d902be06a40d7839f24ae1f9c41c818b127906a6043816082bf0b1431993e1284a031e444883924f60d4c620402f858a1c0c1ab872b04ce4fac101952703e216dc1a881cd0996482426b800d005e06a40638495076a164a07ac35702be49ec07a41b7849e0e84330874682bf057c64141b380ce03fcaa341af806a31320d5c37f017106a62a98076834f144c01a859a80ef01dc0bc40c9819244d483f41a5a2c2438c44493712b81009e17a833d2092000c0ce401f804e007c0948e22834737840338c8b0aee30e20cfc0dd0845066692d923d0105042635f87150211032612e80c880ef00142a280128033006403b402f803200ba01ec0190079064e00c8cfa8163006405840d38032034a0c8c0191721063600c82ae8137006404d418b80320fb20c2c0190801060600c8cb082fb0064175417b80322ce20bcc0190a3505de00c8b5682eb00642aa417180322d320b7c0192a3d05b600c911682d300646124165803229ba0b0c0191429057600c8bd482b700646604157803227ba0aac01912f9054e00c89e0829300644d74147803227420a2c0191421050600c8a88827b00645da413b8032318a09bc019155904d600c8a18826700645a2413180322a9a097c019164904b600c8b508243006463e411d8032313a08bc0191621045600c8ca2820f00641ce40fd80322dfa01dc0190076291a076c04b030e35b40e640d9910a1c741e040d180321562052c0a51ab605dc67b40a582e605f46794003917a000a037c019183a0692027c8371072213c31e824d0ed61c8432886ed0baa0aa49f9919b014a525c38787c105960b341e2806f0a7a102409d8439009d024e049896a8157154c39b403586ae00d405c80ab155600f42ae8a8681570d5c3a28ca08153110401540378b2200da051c2ef0daa21b2050c675209502666af81ad03363aea044c41b07fd020e00c875c806f163c76b402d803200e42ac4019803200dc044855f0eb2020c0168087006e022404c856d1495026601b8089010600b40438dcb006a00dc0448083005a02641bb82ef0dd61b8c04387290ca64b4c2b28a7309961c240f14099810e15b451f409181aa2a0a044c083011200b40488759191502460838036811300dc01a86eb0ca600b40418087012202241bb814d16f102460a68bae8113021c03385790bfe4b4a041c729033a00dc3a2808300ba20ba041c0370aca00d401b8729033a0e5c3ac855f18be0d1462d402d8dc6006401b87451ad200dc3a2872901060d9c1198709025605b40164083806e1d14af18b8880c700142af89ea806f0f3c031874d13621c9c01a808301b6022404c8d3d0c621d5c503803712fe0e6432489f1000a10c424f828b1306094cab582d52ad219dc8168296806f281c01b82ef06ea1e8a044c75900c61d3450940838e9a018c00289f10e52156c034c19d071d018e034874d00c61d64661406380d21d3464883cf178602640418af901da018c328865518e232f40c18c3e81070f3c048806902ce1d340338bc301121ca41cc808306ee20bc0ce8b8c812301a439480d9010d02261e780690122059c044409184660172044c0690e9a0f3c1db87571cda32443ac8cc317860efc04c844500ce420ca008577187e02240488649078e2e2a048c0a901aa17ba044c1c117862be48df8e0306f60452034c75901321d341e78729012202240508bd306f601a439e8741014632940ab80ed1cc2193c07e81c681470f3c3a68bd30132099c222872903f2193c0768ca480d302441e7874d01422f4c1bd82670132154422280a3273e46fca1e80691e42055c65240698e9a0e5c04380691551028e04883cf0e9a02845e9837b013202242a88e97072e0edc0438e73038a2aa2050c0990122022413385510e9a111401a8757093e02ac09080d101421fa427380a3272e3a842898c76814702441338099088a1544044849f0156034405084e7079e045c3a683cf1cca03ec03840a19d3e3de405180a100b600840ff40d1879e0474068811781f6059a068c11d0996045c04c84450e9a034425d803501220f3c382812d0baa19ec64f80ed10a904b62658099088a1d3425d87050122099c6838089079e1d5c01680710bde399a08ec091013200d42a8849f011202ac090874d0259045e04880d1013211143a684bb006a154424f8089015604841e781170b96175408e91a30259047664f84a710a903463a0873d006a02642a8849f01220224055812104ce1d3422283cf0e5203440fc864f179203b464d40d18132127c04880890e9a0f3c749837b07022edc5ae855b0ac2034208ac07102ce0ce473240ab879e02643a68091006a02ac08b849f0112099c2a884450eae04541cb8741076e021c0b3811d000201a40c9411584d6099c08a80a309ce17e47d44117893e022431f85510c6e217c40887bb2b36115c5db86092a9504560f6826b115e3a642fc90068157172c2ed85d5199e326c5e4812d234652340764091813215443a68035022a02441cb81170c920a1c09682950bb61b4c24f8121015655b404286570fee43cc430887b0c6e1dec1619195166104b64378c9a824318c436985db015655b43008814823b326c2b08a9e822f1d34048872915da156c0ce8ae0812304543a680870122) (q (ReplayFast.packedGroup 6 0x10601080392bc600e40438a13010e018a01cc067004203149d58de08043001c01080670ab629e2010c041075e017200dc2330041001e01c84cb00ae026c65280071766043426f801b023249a46268c95150a2dec3678ae9070609f444490f3234254342c085cb2aad001e6528355011e0674af188bd150a27ac1d180071ad5023e652805716f60de41e18c8b011e22040db8b3501de15a4616409b93d6015c01c84cb24b62dec36c8751189a322c3848ddd0be22224443941f0c9e213c41b8c9d24fa40d464a403998be322c01c80dc811f015c44c8c948107221c8bb4073958a0de41be8aba804753249d5812b298a06eca6f820f00b6008c1d88c5080af01cc098805701f60512039c1150ac2056a02bc11502b6156c0904041a4f6067a01cc4eb24f60eba011c0210e021d2433a93ab0046507c3a2804100ae44d401c813700ce1c843a881af0da201cc24d8aa1146a2894125863d04fa222423a949080af040413a80570ea2040413a80410046531424d8c4d0a1e1c043a48675275605bc45d849709361c043a4941f09963054237809b1816027460240418e021d2433a93ab004601040418100808344d401c804081074eac38087490cea37249d58275283e1d4406c850f07820cb4039859117fe16246268c45023a1bb436891d280e709d402bcf4b0b1613747d3403980ae3d240d68ebc804301cc01193ab00421c0445d8039283e510ca6285d928de3512039c02300421c0401c85070206510c38093ab1176531447e40398d96134c8b3948680431c043a48a030a3a00e401082df0e021cac1008311029d00e6380874914060b7c1dd851d0cea1874011941f007201cc26585070206058c949858480e71c043a48a030a56149c032403994060b7c0a04023804606eca0f94750e064a74a9381f10b6d008ea7585f1004619cc0d1402381da1d1409b85f10ce6008c076804f283e00e43a2813700ce01ae31788891072561c2ea855d150501360c680b88047008c36880398ea206ba011c745036604da004c0230606002438180cf20121402011c00924f60efc03094c91b91002601983bf077601340118061099601ac01c808300121b7c2948bcf09d20f648659273069a386caf180d280d7008c03083bb00660efc04180090dbe14a45e780d107aa12e2011c04d00660efc05d80730046034404186df021214a40bf90532905008e01192970072207c1eb806b069a119a039c0730066020c0c98715011d01ce02683bf005a047a026c2df05c601cc02683bb00661b7c832903700c2132c1d581f30f3101ce019808280d7132c1f4806a80670ed4019405783365482019c0570ea6029c1728033077e00241dd9289005a12e202bc03300ae018403982e7253a011202bc2e500660b9c1dd805700c24a4c17b81ff0631015e02b83bb05ca0b9c94980f303fe493a02bc033000a029c34a87530d320b94065818b05ba00cc4c180a70eb60efc088805707de13945f085950742462a0c5c6e7005a4532091c1b5024505c61198060804b0bfc012870903060e9a0b7c1b5226905960da82d682af29545238a290db2055a0afd5e300c105063848994818b0f7c0628ca4815302f40544137828204da0abc37d1be5050603380b902ae04c40a0855d0079055e33c816e809f29c43a880b900822984033804f0cf2069c53681650aa641c40ab40418082006c51e804f00820594086926914da299c13d8a1e809f29ac033875308c501060b28a71009e1b44020404f94e21d4c535806702ca06cc4438837009e29843a88a6d112217540abd41f14d1013e4408ff91492013c516824f14e21cac0ce815f1479013e0b28a710ea629ac317872b1492019c46b88d5053a1d4453686d1036622244438881107220dc0ab889114c206745318a3d0a8a0bbc1bc817114d2194483882a9104a013c34085170a32088c252913882af29c43a88a6d0ea629ac2e585d502ad05c65248165245e287c7f086db14cd057e5318c3b0171055e9058a6880c301841c74149817203de0ab80e78ac20012034c55b02ad01861e98753000a018493d80e3139a1d4431789cf0da201a43998887106e1dec4e440e38ac60012065c0cb0009027644c913d0139032e07180cb01cd038e06589b101ee26844d280cb136205242a294eb019626c40a489ab283e079442a4069800a01a44e2872b008e036c37382f50522038c1c74069808e036c00286d10a8a551c2ae8887106e1cac4e4877b00d10576189912a808f05741bc804710aa507c0b889a50abe00220aec061035102b60af813480c3055c002927b0aba051a023c15d02e2011c19694750b660c1494e8060808f011c0a482ef0e4e1bb42ea86510b3e1b5492e8873292e081443a886b07ba055c00284c90ac20e3c82280b8808f1b543178379000a011ca4b88750ece02b4398404786f206a43958047060a0dcc196870303160b0c10683c0831718bc2ea86510d06062c43041a98e1600ba0c5c305109a526c102929d0641057e0a9857102ad05763858745005d024e4b881550a92024a058d2690161031e19e8821001a0f02058c02f06ae006493d8ad50aba111a00cc019005f19e4041401980321c0c1ab92091646157459b40198e06099c33c82c5005e031c06780b10031031e16c837507060572017d41f005e057c16283570c6619e416c815d284a) (ReplayFast.packedGroup 6 0x36c0658061002e001c23c8983000a15b42b094c913e1006e0a48017810e018400d810702e204ac0dd95e703960ed43318017003a00941a5401d825606ec010870929ba016c9bb83b102560b1c1fa836c802f018c0108709025603bc00b80b300b201dc00e80a1013207740e9401b8036021c004801f0009006e043806101a603e400d81910012032c1bc802700460012013c08700c203e40658379008e0d740b0402382e2032c17780610782023c19681610256008436a86eb2bce06ec0e581510a1e1c4c43a87e3111e15a44c180bf028d007e0438061003e021c02081710045007e043817100c20084095870907820d0c1a0801f016a0d8a00fc0871a81004608b82c50259001e008802b153e00ac0088a8b019e0044015801f154a001c03385451762222441c80b90ab6157453e804f033a009c0a580d1092a0ea4021401f8056004454585b30116019a003c0110056001c06a8aa4800f00ac0088a4700ce033c5458545006a023c555800724d228a48b48a9e800f00ac00880cf003e297c31d8006803f019c067801100562a2c2a28a47006a023c01d9177009a132453e84c715561b6400f806b0b9e2a7a00fc067019e00440158a8b0a8a291c01a808f007645dc4408ff9110e20dc444884f14aa01342648a7d0e12131c55580330db2027405c85cb1876180c93e4007806a015403380cf002200ac5458545148e023c01d917711161e6c44388371112204c8798a55009a132453e84c715561bb401986d914be2a7c2e791472866389c1e881ed065a007c035844104b2001c04295a1017101ae44388371112213c384804f0cb649f202ac0cf002200ac52a804d0d56351c0ab404d802200ac01a808f15561bb403380cf151615142cf8a470e42013452a803b0146020a026c02b002200d40478aab148e033c9348a291fc22224879950d153d00d6033801100562a2c2ad8011005600d42e68a9e806b00ac0088a7d00ce033c5238a8b0a8a00d4015801100ce033c328862f15161514248888910721a0455586fd009a0434294807102ce35dc0668f30809b1634033403580ce033c0158011148e194431786d90dda079483885d50a2605740d28a9e8057033c0208751006a1b44033927b009e507c03581b2802300ac1568011029a292a008c067019e015403680b90aa6157c517801107720134543406d8356033a02ac0cf035600ac19e80670e8a01b404885670e12007ca9380e900a902460678899023501b6015810501c50156444884f040a1d1432c86f10b7e0f7406b81b100aa0acc05e806d01d900ae3a2814d005616cc048404d8c5e023a015c067019e03fc03380e3019e037436c80df009a05f439a8569009e222442790f3110e1bc432c859f029a1d143908a4b1442159c17791f10c7a09344368a2f1086131c21680ed04b6097c054870907ba0fc42df8127005608142fd40a98cb21bc4076825b0e12053406e940b0a1a04a405483d11fa62a02076c6770e1203b428184930a1a12240a18ff7161208440c740ed8cee0f741f585bf040a063a026c0e30de219642cf814d01be033c06e86d900ce1d14390818114960bbc8f88a2f05aa094c02687351112221c427886d098e035c2b386772ace1c2415c80bd040a084410b85bf07ba140c286814302522c2413740e3829a2a0a06fc74501ae033c06e80670172377444490f324d21d140a68a2101be060c541810d1942543454040df8e8a0d9a06ec0670abe28fa06cc10f03e9033e0b68136819300bc02140198cf20062011c6790045031633c8198800f545c00340338066001a05bc0b7000d030606f80068177090c00340b183ce001a053c20b000d02866fc8006813b374c003409ba9ae001a04cc189000d024e33c9232811f1d6c003407f8d1e001a03bc66b000d01ce334800680c7191400340498c86001a021c4af000d01063a98006806f1d4c00cd07b008600dc4c18cdb0082001c3a887032a06507ca218373071a0d94031804900322ac2024d41f0e921d1402481370ad604ba024c62f0aa601240558b21110e20dc078406382662c7c0808b1306ae2cac59f8261188d01260f2856b1465010e7ea87030cea01041da83b10142426403f906102ca388a020d455006e1c0c0678308806f010401b83b51f9d010601b83b5008212d401b83bb1b5901060049503010d00de031800700820b1414e870300e648243a4941f0c3a012493482fb06d241fc064847f0762010c8d48b27006e04e456d857d15a1010e22e941f0e06482414e8101006e4844432403780860a8c01b83ad1d8101ce039929306021c0c5d14049853a001c02087510162540c162808724d20124049815512da07944bb40738e06112414e941f28ae364a020c041053a018c0c382fb19b6032404c4063876e510a020c04100c6001c05c80670aa618bc3818751006a1b4490487310656013a031d503009249ec003862f0cae021c07c86d90ea249a403b849120b2222441c8353139e1754a0f89ca80831d1409b927b09be540c043814701c6054a01cc6bd06a1008611994c4803f1c2400f40078082001c01080390181015e2a2854d0009010601080070ae615840c381a3275631aa01cc0210af2001a010c007004200e4020927b00c6015ca8180870226040202bc2330e56015c0ce80730045018e01c80410042006c1b982330045)))) (q (q (ReplayFast.packedGroup 5 0x742708e468003182c9bc80a50001008617a884502961b9c26e8ba10476068486b401d8aa6151c037818502f605cc09e86f300e900666d08d911b0e347c151817a802b0b242e8401380160ec404382f5076a0edc0098015037e00643a88fd7012e017404380d102f200741168e1f00a634e40188de6803b06f4092816b01021d84add809700ba021c17a86fd01a21b0c00e93bf00a202bc21485d1005219bc049401d832a12e200cc00b0762025c0098015010e061c017925b0e0649ec401803d01a24efc1e6817905e10056043817901a2000403c8ba902d6042c06240138016004c0ba80d1000201e463c4013801605d400d83b70026061c1d883b5037a06fc081801500e6008406881c71a26387c6fb8d3907b6379a00ac0410762025c4b74013a73e50f40de4009802a021c0038003830e000c009818700120ef48b983b70089002600983c9006e00bc0c382ad0066006400483c08033061c156900a8027061c39681cc80170e2c005400fa2420f02005c087000900260028087006e1cb40e6852f105d00160028007001203da002c00502be0052002c009000a137c03481528013002c1b780088017002c26f801d00170014004856d000d0026004804113e2002c0458004801727c402b800b142e1bb42d989f1001e25fc31e8a0723160d2406d86e7000a00b42ad90e3012a07f44f1400f801649a400a85b3140e462ca3c880e8017023c004c01300320184396800b22f60e2c844800925260cf4075800f0781006600595e30027002c00982ad0195004e1aa801e801700549348015003200bc005802b0029002e005898301b6009400a801912fe5094503400b802a00640058d69209a0ed4004400b802a006401180050016274c4e0855d0025008e00a8027004600ae086836e804727b42b88579004603d2013c015003206a2012c025002a006409a80050ada008a012c015003202b2011c4df000d008603f9382803f059c0014017803e501c03d80a68007005c0e6872d002a008c01080071a361cac06b80230906008c39586c30d72001c6d3882f0a06000c021866309ba1722011c72b0c4618643968017029600140ac8d73105e035c27584711cfa122427d8d771292356c04f8445000703440bc80028043044487d4017802e001c09f80e0803f01f4240940680370e5400d401dabc6005200dc38d0029005e02581bb000d005600b8167002e005494e804b000d00561db801b002e001c94e8014803705dc00b80070036158400e808d01f900761c283770279006e00b80070196036c177801d011e008400d86d906f2039c4f6801f13e1008600e8040803f0e8c1c3401d8036) (ReplayFast.packedGroup 3 0x2e000801300160ec404b8087076e006c0088019002e00bc26b925a802f006c1db83b1010e002c04b80130002004400c82f50082012400e8317021e135c06084e50696071c5a48203037a0c7c01080bb08b6022400b825b00f606e2010c4e5018607ac01f401d80e625ba00cc0190082026c4b74019805e17c492d84d9160d00469bc83f28003004c00583b1012e017404382f5076a0edc00d8373011e1d447eb93e30dfa2114000822d09ae337480e8039015e12e402f85cb047612540d0842911e6041440e868110be1d9c05580110aca04ec2ae81688003049404b805d010e0dcc01082070002014c1f980191a96)) (q (ReplayFast.packedGroup 2 0xba005c5f109a20c2a003c33d078216dc11e82f50dce483442281e1000e06f40cb80e5056214c400a8ba0800f48f419e86fd0b6e48340f082f5108a0f0437387ff0246001c94f8065001e17ac2988ba0800f16dc80e920c80030004001c0070006007a000c3b1012e0174009800100161cac0a580c912dd) (q (ReplayFast.packedGroup 1 0x578c00680c7247a0c849f581d3005e078438385c717ba026405b956901623f1406c400780120ab400f400380060004043833d078200cc2db800b000e) (ReplayFast.packedGroup 0 0x140008009067a16dc00183bf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33086 : (runProg 6 (evenMask 217) (s33086,get4 s33086 0) p33086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h47 h64 h74 h78 h91 h95 h96 h106 h109 h112 h114 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s33086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z4890 u78 78) u114 114),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨Z1817,(R Z5692 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6542,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,(R (R Z5030 u109 109) u114 114),Z1108,Z1108⟩,⟨Z2007,Z5814,Z2007,Z2007⟩,⟨(R Z2880 u64 64),(R Z6809 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4592 u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1279 121),(R Z5181 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u121 Z3037 121),Z7296,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z672,(R Z4773 u78 78),Z672,Z672⟩,⟨Z1517,(R Z5396 u109 109),Z1517,Z1517⟩,⟨(R u47 Z2421 47),Z6294,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3378,Z7633,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4913 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z5721,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z6594 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3958,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1135,Z5047,Z1135,Z1135⟩,⟨Z2046,(R Z5832 u109 109),Z2046,Z2046⟩,⟨(R u57 Z2918 57),Z6874,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4651 u112 112) u114 114),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5263,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R Z2266 u42 42),Z6046,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7358,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4815 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1568,Z5537,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6336,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,Z7746,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4945 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R Z5740 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),Z6666,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z328,(R Z4035 u78 78),Z328,Z328⟩,⟨(R Z1181 u95 95),Z5103,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2080 u112 112),(R Z5848 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2939 121),Z6940,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4720,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5294 u112 112),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2348,Z6178,Z2348,Z2348⟩,⟨(R u128 Z3200 128),Z7428,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z4848 u78 78),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5570 u112 112),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2649,Z6410,Z2649,Z2649⟩,⟨Z3534,Z7838,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z5003,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z5793 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z6769,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4095 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,Z5164,Z1221,Z1221⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5867,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2976 121),(R Z7179 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,(R Z4748 u78 78),Z639,Z639⟩,⟨Z1472,Z5364,Z1472,Z1472⟩,⟨(R u47 Z2405 47),Z6246,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3319,Z7470,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),(R Z4874 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5661,Z1782,Z1782⟩,⟨Z2680,Z6472,Z2680,Z2680⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z4894 u78 78),Z940,Z940⟩,⟨(R u4 Z1827 4),(R Z5697 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6548,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3877,Z248,Z248⟩,⟨Z1118,(R Z5034 u109 109),Z1118,Z1118⟩,⟨(R Z2024 u111 111),(R (R Z5818 u109 109) u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u128 Z2893 128),Z6824,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4600 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7305,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,(R Z4783 u78 78),Z706,Z706⟩,⟨(R Z1526 u32 32),(R Z5400 u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2456 47),Z6306,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3385,Z7650,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4920,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R (R Z5725 u109 109) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6610,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z302,(R Z3988 u78 78),Z302,Z302⟩,⟨Z1150,Z5053,Z1150,Z1150⟩,⟨Z2055,(R Z5836 u109 109),Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4672 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5277 u109 109),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u106 Z2271 106),Z6062,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7368 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4820 u78 78) u114 114),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5554,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6358,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7757,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z6682,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z333,(R Z4044 u78 78),Z333,Z333⟩,⟨Z1192,Z5113,Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z5852 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6961,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4729,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u91 Z1430 91),(R Z5298 u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,Z6202,Z2356,Z2356⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z7444 u95 95),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z771,(R (R Z4853 u78 78) u114 114),Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5576 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1077,Z5007,Z1077,Z1077⟩,⟨Z1973,(R Z5797 u112 112),Z1973,Z1973⟩,⟨(R u117 Z2835 117),Z6781,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4116,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1228 96),(R Z5168 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2183 106),Z5871,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2999,(R Z7193 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4754 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1495 u95 95),Z5372,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 Z2409 47),(R Z6258 u95 95),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3337,Z7477,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4878 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z5677,Z1793,Z1793⟩,⟨Z2699,Z6486,Z2699,Z2699⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R Z4899 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),Z5703,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6554,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z253,Z3881,Z253,Z253⟩,⟨Z1123,(R Z5038 u112 112),Z1123,Z1123⟩,⟨(R Z2028 u111 111),(R (R Z5822 u109 109) u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u128 Z2900 128),Z6841,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4617,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u74 Z1322 74),Z5192,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨(R Z3074 u64 64),Z7328,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z710,(R (R Z4791 u78 78) u109 109),Z710,Z710⟩,⟨Z1533,(R Z5407 u114 114),Z1533,Z1533⟩,⟨(R u47 Z2463 47),(R Z6316 u95 95),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3424,Z7674,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4930 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R Z5730 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z310,(R (R Z4020 u78 78) u109 109),Z310,Z310⟩,⟨Z1161,Z5070,Z1161,Z1161⟩,⟨Z2060,(R (R Z5840 u112 112) u114 114),Z2060,Z2060⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4691 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5284,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),Z6078,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7388,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z733,(R Z4825 u78 78),Z733,Z733⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5561 u109 109),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3500,(R Z7774 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4975,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1939,Z5749,Z1939,Z1939⟩,⟨(R u53 Z2807 53),(R Z6722 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4056,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z5141 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5858 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6997,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4735 u78 78),Z599,Z599⟩,⟨(R u96 Z1438 96),Z5312,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2363,Z6214,Z2363,Z2363⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7451,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R Z781 u32 32),(R Z4857 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2669,Z6450,Z2669,Z2669⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1093,Z5011,Z1093,Z1093⟩,⟨Z1977,(R Z5801 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6788,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4248,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),(R Z5173 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2196 47),Z5966,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3010 57),Z7246,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z655,(R (R Z4760 u78 78) u109 109),Z655,Z655⟩,⟨(R Z1499 u95 95),Z5386,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2413 47),Z6270,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3353,(R Z7522 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z885,(R (R Z4882 u78 78) u109 109),Z885,Z885⟩,⟨Z1802,(R Z5683 u109 109),Z1802,Z1802⟩,⟨(R Z2714 u114 114),Z6510,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R Z4903 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),(R Z5717 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z6578 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1127,(R Z5042 u114 114),Z1127,Z1127⟩,⟨Z2033,(R (R Z5826 u109 109) u114 114),Z2033,Z2033⟩,⟨(R u128 Z2905 128),Z6846,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z515,(R (R Z4623 u109 109) u112 112),Z515,Z515⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨Z2261,Z6038,Z2261,Z2261⟩,⟨(R u128 Z3095 128),Z7341,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4795 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u96 Z1541 96),Z5417,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2472,Z6328,Z2472,Z2472⟩,⟨Z3430,(R Z7703 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3757,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4938,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1893,(R Z5734 u112 112),Z1893,Z1893⟩,⟨(R u53 Z2760 53),Z6656,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z321,(R (R Z4027 u78 78) u114 114),Z321,Z321⟩,⟨(R Z1177 u95 95),(R Z5081 u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2072,(R Z5844 u112 112),Z2072,Z2072⟩,⟨(R u121 Z2935 121),Z6930,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4707,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5290 u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2302,Z6088,Z2302,Z2302⟩,⟨Z3183,Z7419,Z3183,Z3183⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4843 u78 78) u114 114),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1649 96),(R (R Z5566 u112 112) u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2635,Z6386,Z2635,Z2635⟩,⟨Z3527,(R Z7789 u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z4995 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R (R Z5789 u109 109) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z6760,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4080,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R Z5157 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5862 u114 114),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z2953 57),Z7023,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,(R (R Z4744 u78 78) u112 112),Z615,Z615⟩,⟨Z1450,Z5336,Z1450,Z1450⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6234,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7457 u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4870 u78 78) u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u106 Z1749 106),Z5586,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,(R Z6458 u95 95),Z2675,Z2675⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1101,Z5025,Z1101,Z1101⟩,⟨Z1984,Z5810,Z1984,Z1984⟩,⟨Z2859,Z6799,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z4520,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5177 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨(R u121 Z3027 121),Z7253,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z662,(R Z4764 u78 78),Z662,Z662⟩,⟨Z1507,(R (R Z5390 u109 109) u112 112),Z1507,Z1507⟩,⟨(R u47 Z2417 47),Z6278,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3372,Z7553,Z3372,Z3372⟩⟩,⟨⟨Z895,(R (R Z4886 u78 78) u112 112),Z895,Z895⟩,⟨Z1813,(R Z5688 u112 112),Z1813,Z1813⟩,⟨(R Z2718 u114 114),Z6526,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u66 66) u114 114),(R (R Z4891 u78 78) u114 114),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1818,(R Z5693 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6544,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1113,(R Z5031 u109 109),Z1113,Z1113⟩,⟨Z2010,Z5815,Z2010,Z2010⟩,⟨(R Z2881 u64 64),Z6814,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4593 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5182 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z5992,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7297,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z676,(R Z4775 u78 78),Z676,Z676⟩,⟨Z1518,(R (R Z5397 u112 112) u114 114),Z1518,Z1518⟩,⟨(R u47 Z2423 47),Z6298,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3380,(R Z7643 u95 95),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4914 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z5722,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z3976 u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1137,Z5048,Z1137,Z1137⟩,⟨Z2047,(R Z5833 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2920 57),Z6876,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4664 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5265,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2267,Z6050,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7360,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z719,(R Z4817 u78 78),Z719,Z719⟩,⟨Z1569,Z5541,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6342,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,Z7749,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z4949,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5742 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),Z6668,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z329,(R Z4036 u78 78),Z329,Z329⟩,⟨Z1182,(R Z5108 u112 112),Z1182,Z1182⟩,⟨(R Z2081 u112 112),(R Z5849 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2940 121),Z6941,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4724,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5295 u112 112),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2350,Z6182,Z2350,Z2350⟩,⟨Z3209,Z7429,Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4850 u78 78),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5571 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6414 u95 95),Z2658,Z2658⟩,⟨Z3540,Z7844,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R Z5004 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5794 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z6770 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4096 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R (R Z5165 u109 109) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5868,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7182,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4749 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,(R Z5365 u109 109),Z1473,Z1473⟩,⟨(R u47 Z2406 47),Z6250,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3325,Z7472,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),(R Z4875 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5662,Z1787,Z1787⟩,⟨Z2681,Z6474,Z2681,Z2681⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),(R Z4895 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),Z5698,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6549,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨Z1119,(R Z5035 u109 109),Z1119,Z1119⟩,⟨(R Z2025 u111 111),(R (R Z5819 u109 109) u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u128 Z2894 128),Z6825,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1311 u10 10),Z5189,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2240 u111 111),Z6006,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3052,Z7316,Z3052,Z3052⟩⟩,⟨⟨Z707,(R Z4785 u78 78),Z707,Z707⟩,⟨(R u96 Z1527 96),(R Z5401 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2458 47),Z6310,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3386,(R Z7656 u95 95),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3735,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z984 4),Z4923,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R (R Z5726 u109 109) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6614,Z2753,Z2753⟩⟩,⟨⟨Z303,(R Z3996 u78 78),Z303,Z303⟩,⟨Z1152,Z5055,Z1152,Z1152⟩,⟨Z2056,(R Z5837 u109 109),Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R Z6908 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4676 u114 114),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5278 u112 112),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u106 Z2272 106),(R Z6066 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7373,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4822 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5555,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2576,Z6362,Z2576,Z2576⟩,⟨Z3491,Z7759,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4971 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1933,Z5746,Z1933,Z1933⟩,⟨(R u117 Z2789 117),Z6694,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z334,(R Z4045 u78 78),Z334,Z334⟩,⟨Z1195,Z5114,Z1195,Z1195⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5854 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),Z6972,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4731,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1431 96),Z5306,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2357,Z6206,Z2357,Z2357⟩,⟨(R u128 Z3291 128),Z7447,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z773,(R Z4854 u78 78),Z773,Z773⟩,⟨(R u65 Z1698 65),Z5577,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6430,Z2666,Z2666⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1087,Z5008,Z1087,Z1087⟩,⟨Z1974,(R Z5798 u112 112),Z1974,Z1974⟩,⟨(R u117 Z2836 117),Z6782,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4119,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,(R Z5169 u109 109),Z1231,Z1231⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z7198,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4756 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1496 u95 95),(R Z5382 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 Z2410 47),(R Z6260 u95 95),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3341,Z7479,Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R Z4879 u78 78) u109 109),Z859,Z859⟩,⟨Z1796,Z5679,Z1796,Z1796⟩,⟨Z2700,Z6494,Z2700,Z2700⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,(R Z4900 u78 78),Z950,Z950⟩,⟨(R u4 Z1836 4),Z5704,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6556,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z254,Z3882,Z254,Z254⟩,⟨Z1124,(R Z5039 u112 112),Z1124,Z1124⟩,⟨(R Z2029 u111 111),(R (R Z5823 u109 109) u114 114),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u128 Z2902 128),Z6842,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z4619,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1325,(R Z5201 u112 112),Z1325,Z1325⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨(R Z3075 u64 64),Z7330,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z711,(R (R Z4792 u78 78) u112 112),Z711,Z711⟩,⟨Z1535,Z5411,Z1535,Z1535⟩,⟨Z2465,Z6318,Z2465,Z2465⟩,⟨Z3425,Z7678,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨(R u4 Z990 4),Z4932,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R Z5731 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z6638,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z315,(R (R Z4021 u78 78) u112 112),Z315,Z315⟩,⟨Z1167,Z5072,Z1167,Z1167⟩,⟨Z2062,(R (R Z5841 u112 112) u114 114),Z2062,Z2062⟩,⟨(R u121 Z2932 121),Z6919,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4692 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5285 u109 109) u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u106 Z2284 106),Z6080,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),(R Z7402 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z736,(R Z4838 u78 78),Z736,Z736⟩,⟨(R u96 Z1646 96),(R Z5562 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2613,Z6378,Z2613,Z2613⟩,⟨Z3501,(R Z7782 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4977,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4068,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5142 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5859 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),(R Z7005 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z602,(R Z4737 u78 78),Z602,Z602⟩,⟨(R u96 Z1439 96),Z5328,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2364,Z6218,Z2364,Z2364⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7453 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4858 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1734 u42 42),Z5583,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2670,Z6453,Z2670,Z2670⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1098,(R Z5021 u109 109),Z1098,Z1098⟩,⟨Z1978,(R Z5802 u114 114),Z1978,Z1978⟩,⟨(R u117 Z2846 117),Z6789,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4388,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R Z5174 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z7248 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z656,(R (R Z4761 u78 78) u112 112),Z656,Z656⟩,⟨Z1500,Z5387,Z1500,Z1500⟩,⟨(R u47 Z2414 47),Z6272,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩,⟨⟨Z887,(R (R (R Z4883 u78 78) u112 112) u114 114),Z887,Z887⟩,⟨Z1803,(R Z5685 u109 109),Z1803,Z1803⟩,⟨(R Z2715 u114 114),Z6514,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),Z4905,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1851 68),(R Z5718 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R Z6580 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z3930,Z270,Z270⟩,⟨Z1128,(R Z5044 u114 114),Z1128,Z1128⟩,⟨Z2038,(R (R Z5827 u109 109) u114 114),Z2038,Z2038⟩,⟨Z2908,(R Z6852 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4624 u109 109) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1375 91),(R Z5251 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2263 u42 42),Z6040,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u128 Z3096 128),Z7349,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4796 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1544,Z5521,Z1544,Z1544⟩,⟨(R Z2480 u64 64),Z6330,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3456,Z7721,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z4940,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),(R Z5735 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6657,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z322,(R (R Z4028 u78 78) u114 114),Z322,Z322⟩,⟨Z1178,Z5084,Z1178,Z1178⟩,⟨(R Z2077 u112 112),(R Z5845 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2936 121),Z6934,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),(R Z5291 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2310 47),Z6094,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u128 Z3197 128),Z7421,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z4844 u78 78),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5567 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2636,Z6394,Z2636,Z2636⟩,⟨Z3528,Z7819,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z4996 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,(R (R Z5790 u109 109) u114 114),Z1952,Z1952⟩,⟨(R u53 Z2818 53),Z6764,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4088,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R Z5158 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2173 106),Z5864,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),Z7173,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R (R Z4745 u78 78) u114 114),Z618,Z618⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨(R u47 Z2402 47),Z6236,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7459 u95 95),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4871 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5654,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2677,Z6462,Z2677,Z2677⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1103,Z5026,Z1103,Z1103⟩,⟨(R u47 Z1986 47),Z5811,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2866,Z6800,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4524 u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5178 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u121 Z3028 121),Z7274,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,(R Z4765 u78 78),Z666,Z666⟩,⟨Z1508,(R Z5393 u109 109),Z1508,Z1508⟩,⟨(R u47 Z2418 47),Z6280,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3373,Z7568,Z3373,Z3373⟩⟩,⟨⟨Z901,(R (R Z4887 u78 78) u112 112),Z901,Z901⟩,⟨Z1814,(R Z5689 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6534 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4892 u78 78) u114 114),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5694 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6545,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1114,(R Z5032 u109 109),Z1114,Z1114⟩,⟨Z2013,Z5816,Z2013,Z2013⟩,⟨(R Z2883 u64 64),Z6819,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5183,Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R Z5994 u95 95),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7298 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4776 u78 78) u109 109),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1519,(R Z5398 u112 112),Z1519,Z1519⟩,⟨(R u47 Z2425 47),Z6302,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3382,Z7645,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4917,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z5723,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6606,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,(R Z3980 u78 78),Z281,Z281⟩,⟨Z1138,Z5050,Z1138,Z1138⟩,⟨Z2050,(R Z5834 u109 109),Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z6879,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4668 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5266,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2268 u42 42),Z6054,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7364 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4818 u78 78) u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1573,(R Z5551 u109 109),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6350,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,Z7754,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z4950,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨(R u117 Z2783 117),Z6674,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z330,(R Z4039 u78 78),Z330,Z330⟩,⟨Z1186,Z5111,Z1186,Z1186⟩,⟨(R Z2082 u112 112),(R Z5850 u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2941 121),Z6942,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4725,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5296 u112 112),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2351,Z6186,Z2351,Z2351⟩,⟨Z3211,Z7430,Z3211,Z3211⟩⟩,⟨⟨Z762,(R (R Z4851 u78 78) u109 109),Z762,Z762⟩,⟨(R u1 Z1672 1),(R Z5572 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z6418,Z2660,Z2660⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3830,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1070,(R Z5005 u112 112),Z1070,Z1070⟩,⟨Z1971,(R Z5795 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2833 117),Z6775,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4108,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),(R (R Z5166 u109 109) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5869,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2979 121),Z7184,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4750 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1479,(R Z5366 u112 112),Z1479,Z1479⟩,⟨(R u47 Z2407 47),Z6254,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3327,Z7474,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5672 u109 109),Z1788,Z1788⟩,⟨Z2697,Z6478,Z2697,Z2697⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R Z4897 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1831 4),Z5699,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6550,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨Z1120,(R (R Z5036 u112 112) u114 114),Z1120,Z1120⟩,⟨Z2026,(R (R Z5820 u109 109) u112 112),Z2026,Z2026⟩,⟨Z2897,Z6835,Z2897,Z2897⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4612,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1313 u10 10),Z5190,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2241 u111 111),Z6010,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3072,Z7320,Z3072,Z3072⟩⟩,⟨⟨Z708,(R Z4788 u78 78),Z708,Z708⟩,⟨(R u96 Z1528 96),(R Z5402 u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2459 47),Z6312,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3390,(R Z7658 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4926,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z5728 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6622,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,(R Z4008 u78 78),Z304,Z304⟩,⟨Z1154,Z5056,Z1154,Z1154⟩,⟨Z2057,(R (R Z5838 u112 112) u114 114),Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z6910,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,(R Z4688 u114 114),Z541,Z541⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨Z2276,Z6070,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7379,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4823 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1643 96),Z5558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,(R Z6366 u95 95),Z2581,Z2581⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z4972 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z5747,Z1935,Z1935⟩,⟨(R Z2805 u114 114),Z6716,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4047 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,(R Z5131 u112 112),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5855 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6973 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4732,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1432 96),Z5309,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2358,Z6210,Z2358,Z2358⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7448,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4855 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),Z5578,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6434,Z2667,Z2667⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1088,Z5009,Z1088,Z1088⟩,⟨Z1975,(R Z5799 u112 112),Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z6783,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4120,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R Z5171 u109 109),Z1235,Z1235⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R u57 Z3001 57),Z7200,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4757 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1497 u95 95),(R Z5383 u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 Z2411 47),Z6262,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3351,Z7481,Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R Z4880 u78 78) u109 109),Z864,Z864⟩,⟨Z1797,(R (R Z5680 u109 109) u112 112),Z1797,Z1797⟩,⟨Z2701,Z6502,Z2701,Z2701⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R Z4901 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1837 4),Z5706,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z6562,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z257,Z3884,Z257,Z257⟩,⟨Z1125,(R Z5040 u112 112),Z1125,Z1125⟩,⟨Z2030,(R (R Z5824 u109 109) u114 114),Z2030,Z2030⟩,⟨(R u128 Z2903 128),Z6843,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨(R u74 Z1326 74),(R Z5228 u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2250,Z6022,Z2250,Z2250⟩,⟨(R u128 Z3084 128),(R Z7334 u95 95),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4793 u78 78) u114 114),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 Z1537 96),Z5414,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2467,Z6322,Z2467,Z2467⟩,⟨Z3427,Z7693,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3754,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z4933,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),(R (R Z5732 u112 112) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z316,(R (R Z4023 u78 78) u112 112),Z316,Z316⟩,⟨Z1174,Z5074,Z1174,Z1174⟩,⟨Z2066,(R (R Z5842 u112 112) u114 114),Z2066,Z2066⟩,⟨(R u121 Z2933 121),Z6920,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5288 u109 109),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2293 u112 112),Z6082,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3181 u64 64),Z7407,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z742,(R (R Z4841 u78 78) u109 109),Z742,Z742⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5564 u109 109),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2623,Z6380,Z2623,Z2623⟩,⟨Z3503,(R Z7783 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4978,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z5751,Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z6727,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4077,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),Z5145,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5860 u114 114),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2950 57),Z7018,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z603,(R Z4740 u78 78),Z603,Z603⟩,⟨Z1447,(R Z5332 u109 109),Z1447,Z1447⟩,⟨Z2368,Z6220,Z2368,Z2368⟩,⟨(R u128 Z3301 128),(R Z7455 u95 95),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4868 u78 78) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1736 u42 42),Z5584,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z6454,Z2671,Z2671⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1099,(R Z5022 u112 112),Z1099,Z1099⟩,⟨(R u47 Z1979 47),(R Z5804 u114 114),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2847 117),Z6791,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z384,Z4416,Z384,Z384⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5175 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2200 47),Z5970,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3013 57),Z7250,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z660,(R (R Z4762 u78 78) u114 114),Z660,Z660⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u47 Z2415 47),Z6274,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3357,Z7529,Z3357,Z3357⟩⟩,⟨⟨Z888,(R (R Z4884 u78 78) u112 112),Z888,Z888⟩,⟨Z1805,(R Z5686 u109 109),Z1805,Z1805⟩,⟨(R Z2716 u114 114),Z6518,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z4907,Z966,Z966⟩,⟨(R u68 Z1853 68),(R Z5719 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z6582 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z3950 u114 114),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1129,(R Z5045 u114 114),Z1129,Z1129⟩,⟨Z2040,(R Z5828 u109 109),Z2040,Z2040⟩,⟨(R u57 Z2914 57),Z6869,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4644 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1381 91),Z5257,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2264 u42 42),Z6042,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3098,(R Z7353 u95 95),Z3098,Z3098⟩⟩,⟨⟨Z716,(R Z4797 u78 78),Z716,Z716⟩,⟨(R Z1551 u78 78),(R Z5525 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6332,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R Z7737 u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4941,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),(R Z5736 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6658,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,(R Z4031 u78 78),Z323,Z323⟩,⟨(R Z1179 u95 95),Z5086,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2078 u112 112),(R Z5846 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2937 121),Z6936,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z4717,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5292 u112 112) u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2313,Z6170,Z2313,Z2313⟩,⟨(R u128 Z3198 128),Z7424,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z4846 u78 78),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5568 u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2637,Z6402,Z2637,Z2637⟩,⟨Z3530,Z7833,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z4999,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,(R Z5791 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2819 53),Z6767,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4092 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R Z5159 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5865,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z2973 121),Z7176,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z619,(R Z4746 u78 78),Z619,Z619⟩,⟨Z1470,Z5339,Z1470,Z1470⟩,⟨(R u47 Z2403 47),Z6238,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z7464,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4872 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1765,(R Z5655 u109 109),Z1765,Z1765⟩,⟨Z2678,Z6466,Z2678,Z2678⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1105,Z5028,Z1105,Z1105⟩,⟨(R u47 Z1995 47),Z5812,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2869,Z6801,Z2869,Z2869⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4528 u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5179 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z5982,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7281,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z667,(R Z4766 u78 78),Z667,Z667⟩,⟨Z1509,(R Z5394 u109 109),Z1509,Z1509⟩,⟨(R u47 Z2419 47),Z6286,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3375,(R Z7588 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4888 u78 78) u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1815,(R Z5690 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6538,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z938 u27 27),(R (R Z4893 u78 78) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),(R Z5695 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z242,Z3876,Z242,Z242⟩,⟨Z1116,(R Z5033 u109 109),Z1116,Z1116⟩,⟨Z2016,(R (R (R Z5817 u109 109) u112 112) u114 114),Z2016,Z2016⟩,⟨(R Z2885 u64 64),(R Z6820 u95 95),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4596 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z5184,Z1299,Z1299⟩,⟨(R Z2238 u111 111),Z5998,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7303,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,(R (R Z4777 u78 78) u112 112),Z705,Z705⟩,⟨Z1520,(R Z5399 u112 112),Z1520,Z1520⟩,⟨(R u47 Z2455 47),Z6304,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3384,Z7648,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4919,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z5724,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6608,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,(R Z3984 u78 78),Z291,Z291⟩,⟨Z1146,Z5052,Z1146,Z1146⟩,⟨Z2052,(R Z5835 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z6901,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z532,(R Z4671 u112 112),Z532,Z532⟩,⟨(R u91 Z1391 91),Z5267,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2270 106),Z6058,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7366 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4819 u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5552 u112 112),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6354,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,Z7755,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z4951,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,Z5744,Z1929,Z1929⟩,⟨(R u117 Z2787 117),Z6676,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z332,(R Z4040 u78 78),Z332,Z332⟩,⟨Z1189,Z5112,Z1189,Z1189⟩,⟨Z2083,(R Z5851 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z6944,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4727,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u91 Z1429 91),(R Z5297 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2352,Z6194,Z2352,Z2352⟩,⟨(R Z3233 u64 64),Z7440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4852 u78 78) u112 112),Z767,Z767⟩,⟨(R u65 Z1689 65),(R Z5574 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,Z3546⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,⟨Z1076,(R Z5006 u114 114),Z1076,Z1076⟩,⟨Z1972,(R (R Z5796 u112 112) u114 114),Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z6777,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4112,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1226 96),(R Z5167 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5870,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7192,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4752 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1481,Z5368,Z1481,Z1481⟩,⟨(R u47 Z2408 47),Z6256,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3331,Z7475,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5673 u112 112),Z1789,Z1789⟩,⟨Z2698,Z6480,Z2698,Z2698⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z945 91),(R Z4898 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1833 4),Z5701,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6552,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3880,Z251,Z251⟩,⟨Z1121,(R Z5037 u112 112),Z1121,Z1121⟩,⟨(R Z2027 u111 111),(R (R Z5821 u109 109) u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u128 Z2899 128),(R Z6839 u95 95),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4616,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u74 Z1320 74),Z5191,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2242,Z6013,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z7323 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4790 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1530 96),(R Z5405 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2461 47),(R Z6314 u95 95),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3422,Z7673,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4929 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R Z5729 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z306,(R Z4016 u78 78),Z306,Z306⟩,⟨Z1158,(R Z5066 u112 112),Z1158,Z1158⟩,⟨Z2059,(R (R Z5839 u112 112) u114 114),Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z6913,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R Z4689 u114 114),Z546,Z546⟩,⟨Z1409,Z5282,Z1409,Z1409⟩,⟨Z2278,Z6074,Z2278,Z2278⟩,⟨Z3158,Z7384,Z3158,Z3158⟩⟩,⟨⟨Z732,(R Z4824 u78 78),Z732,Z732⟩,⟨(R u96 Z1644 96),(R (R Z5559 u109 109) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3498,(R Z7772 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R Z4973 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨Z2806,Z6718,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R Z4048 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z5137,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5856 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2946,(R Z6992 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),(R Z4733 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1433 96),Z5311,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2362,Z6212,Z2362,Z2362⟩,⟨(R u128 Z3295 128),Z7449,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z780,(R Z4856 u78 78),Z780,Z780⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨Z2668,Z6442,Z2668,Z2668⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3839,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1090,Z5010,Z1090,Z1090⟩,⟨Z1976,(R Z5800 u112 112),Z1976,Z1976⟩,⟨(R u117 Z2844 117),Z6787,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4184,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R Z5172 u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),Z5962,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3002 57),Z7228,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z654,(R Z4759 u78 78),Z654,Z654⟩,⟨Z1498,Z5385,Z1498,Z1498⟩,⟨(R u47 Z2412 47),Z6266,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3352,Z7484,Z3352,Z3352⟩⟩,⟨⟨Z882,(R (R Z4881 u78 78) u109 109),Z882,Z882⟩,⟨Z1799,(R (R Z5681 u109 109) u114 114),Z1799,Z1799⟩,⟨(R Z2713 u114 114),Z6506,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z4902 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),Z5707,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6577 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1126,(R Z5041 u112 112),Z1126,Z1126⟩,⟨Z2032,(R (R Z5825 u109 109) u114 114),Z2032,Z2032⟩,⟨Z2904,Z6844,Z2904,Z2904⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4621 u109 109) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u74 Z1331 74),Z5230,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2259,Z6034,Z2259,Z2259⟩,⟨(R u128 Z3090 128),Z7339,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z713,(R Z4794 u78 78),Z713,Z713⟩,⟨(R u96 Z1539 96),Z5416,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2469,Z6326,Z2469,Z2469⟩,⟨Z3428,(R Z7701 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z4936,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z5733 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,(R (R Z4024 u78 78) u112 112),Z317,Z317⟩,⟨(R Z1176 u95 95),Z5079,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2068,(R Z5843 u112 112),Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R Z6923 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4705,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u27 27),(R Z5289 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2299 47),Z6086,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3182 u64 64),Z7409,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4842 u78 78) u112 112),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5565 u109 109),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩,⟨Z3505,(R Z7787 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4991,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6750,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4079,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,Z5147,Z1212,Z1212⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5861 u114 114),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z2951 57),Z7022,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z609,(R (R Z4743 u78 78) u109 109),Z609,Z609⟩,⟨Z1448,(R Z5333 u112 112),Z1448,Z1448⟩,⟨(R u106 Z2391 106),Z6226,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z7456 u95 95),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4869 u78 78) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1743 106),Z5585,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,(R Z6457 u95 95),Z2674,Z2674⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1100,(R Z5023 u114 114),Z1100,Z1100⟩,⟨(R u47 Z1982 47),(R Z5806 u114 114),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2848 117),Z6796,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,(R Z4487 u112 112),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5176 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2207 47),Z5972,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3026 121),Z7252,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z661,(R Z4763 u78 78),Z661,Z661⟩,⟨Z1506,Z5389,Z1506,Z1506⟩,⟨(R u47 Z2416 47),Z6276,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3359,(R Z7535 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z890,(R (R Z4885 u78 78) u112 112),Z890,Z890⟩,⟨Z1808,(R (R Z5687 u112 112) u114 114),Z1808,Z1808⟩,⟨Z2717,Z6520,Z2717,Z2717⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4910,Z970,Z970⟩,⟨(R u68 Z1854 68),Z5720,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z6588 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3954,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1134,(R Z5046 u114 114),Z1134,Z1134⟩,⟨Z2044,(R Z5831 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z6870,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,(R Z4648 u109 109),Z523,Z523⟩,⟨(R u91 Z1387 91),(R Z5261 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2265 u42 42),Z6044,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3102,Z7356,Z3102,Z3102⟩⟩,⟨⟨Z717,(R Z4798 u78 78),Z717,Z717⟩,⟨Z1567,(R Z5535 u112 112),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6334,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z7739 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4944 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5737 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6660,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z327,(R Z4032 u78 78),Z327,Z327⟩,⟨(R Z1180 u95 95),Z5087,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2079,(R Z5847 u112 112),Z2079,Z2079⟩,⟨(R u121 Z2938 121),(R Z6937 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4719,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1424 91),(R Z5293 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2320,Z6174,Z2320,Z2320⟩,⟨(R u128 Z3199 128),(R Z7425 u95 95),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R Z4847 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5569 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2639,Z6406,Z2639,Z2639⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z5001,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z5792 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6768,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4093 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),Z5163,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2176 106),Z5866,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7178,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z637,(R Z4747 u78 78),Z637,Z637⟩,⟨Z1471,(R Z5356 u112 112),Z1471,Z1471⟩,⟨(R u47 Z2404 47),Z6242,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3317,Z7466,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4873 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5656 u112 112),Z1771,Z1771⟩,⟨Z2679,Z6470,Z2679,Z2679⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1107,(R (R Z5029 u109 109) u112 112),Z1107,Z1107⟩,⟨Z2004,Z5813,Z2004,Z2004⟩,⟨Z2878,Z6802,Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4552,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5180 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7295,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z668,(R Z4767 u78 78),Z668,Z668⟩,⟨Z1510,(R Z5395 u109 109),Z1510,Z1510⟩,⟨(R u47 Z2420 47),Z6288,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3376,(R Z7603 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z4889 u78 78) u114 114),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1816,(R Z5691 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z6540,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33086 ok33086)
