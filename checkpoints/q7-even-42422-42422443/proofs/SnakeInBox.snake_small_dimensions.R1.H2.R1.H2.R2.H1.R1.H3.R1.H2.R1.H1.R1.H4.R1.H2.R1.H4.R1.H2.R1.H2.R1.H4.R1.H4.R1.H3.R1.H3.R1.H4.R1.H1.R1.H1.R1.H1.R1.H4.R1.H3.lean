import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36732 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 8191345268403510935620) (lf 90117)) (node (lf 1368103) (lf 14227767342) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 846754801915494414) (lf 5302231115) (lf 5302231115)) (node (lf 1071984270166999238) (lf 7674701296663068655630) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113810124955787) (lf 3178857) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 9371783759039157452854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491791) (lf 1022420480244023328) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 126457528238156) (lf 34638710399003) (lf 34638710399003)) (node (lf 65426915254343) (lf 972881979761164350) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712016089) (lf 8191345245313766752282) (lf 16712016089) (lf 16712016089))) (node (node (lf 52231030431771) (lf 7527082324569524437036) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 14630649946) (lf 1564861) (lf 1564861)) (node (lf 139103053766869) (lf 8191237151226128269324) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326223) (lf 7010609516003201613862) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3440973) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 126451354222638) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140427) (lf 1022408384810631188) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016103) (lf 8191029990041315360788) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 8486529194683838267446) (lf 3691405347) (lf 3691405347)) (node (lf 14027448525) (lf 1022424878559035428) (lf 14027448525) (lf 14027448525)) (node (lf 7584161873) (lf 8560081966206000955414) (lf 7584161873) (lf 7584161873))) (node (node (lf 14698111115) (lf 810734797835321374) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 119860592590926) (lf 33539064504365) (lf 33539064504365)) (node (lf 999917878962176198) (lf 1022438075651555408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 114852565098911132447113276) (lf 8560081971703559094304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87421577519247) (lf 8486421102795223040044) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 7305586271203111387150) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522847) (lf 8560136023695180660784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 335897) (lf 3408215) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1022413882503069718) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 8560081965106489327636) (lf 1941731) (lf 1941731))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785700) (lf 117660227125306) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8043744303020015894674) (lf 1022439172344627238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 8560226081394077073430) (lf 2056419) (lf 2056419))) (node (node (lf 10805747853) (lf 7600878300367170224158) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 8486466160781729382484) (lf 12685058221) (lf 12685058221)) (node (lf 136354006221012) (lf 7674485122781442850828) (lf 136354006221012) (lf 136354006221012)) (node (lf 8523817073) (lf 8117504229121800667168) (lf 8523817073) (lf 8523817073))) (node (node (lf 1297054836638023696) (lf 11543642156) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369609413) (lf 1144040757645934694) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915530088654) (lf 6493974567954688507918) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3375405) (lf 7969849227131725791292) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7453250302387237781643) (lf 3277149) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 963869283820683316) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1022413882771505178) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 8191345242015231868948) (lf 8389533805) (lf 8389533805))) (node (node (lf 84022336846697872777953286) (lf 1026922976333217797) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 1135009369001164858) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237829) (lf 1022425979681292348) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 7674638252865355120666) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 125358687682646) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733439131) (lf 7010510422517748121612) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 7674692301558441803812) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 12214255662) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151171) (lf 1022421578413490188) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 7674593210272011567118) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 8560280145480326545468) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 8191345275000580702288) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135024762163740718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214667) (lf 936826794463068174) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 8560145012202737745934) (lf 1908841) (lf 1908841))) (node (node (lf 13825720463) (lf 3342697) (lf 13825720463) (lf 13825720463)) (node (lf 62125695688745) (lf 918834387058524214) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 1022431475360464928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 6936714444521079078934) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738707979) (lf 774706000413687838) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 139651667968076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641372183) (lf 1022431477776384068) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 8117306070738196004896) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431759) (lf 7527091331768779194412) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564833) (lf 8486529214475047567450) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 8191345237617185357836) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 7969849215037097885734) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3440975) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 138546787516462) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 1022421578950361108) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 7231844334202947633172) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 9372080996614564446262) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1022438072698765348) (lf 6107603027) (lf 6107603027)) (node (lf 111225344864161882050265136) (lf 8191201127926667378710) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 120409073901723) (lf 981871586225537054) (lf 120409073901723) (lf 120409073901723)) (node (lf 1423205656064114732) (lf 13825343566) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 999917328870719638) (lf 1022438076188426328) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 8117414157129253093408) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122606218076303) (lf 8043708252224643252268) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 69825364353055) (lf 8191029986742780477454) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277089) (lf 8560145030894435418160) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1812045835) (lf 3178841) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350181) (lf 7600977391653600460852) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 1022424877619511318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 8117414150532183326740) (lf 1958115) (lf 1958115))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170917) (lf 9371927876426256826426) (lf 12148170917) (lf 12148170917)) (node (lf 51133264076821) (lf 1022424879364341808) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 8191345243114743496726) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 7600896314765679738910) (lf 14832377997) (lf 14832377997)) (node (lf 16980091053) (lf 981901274516242516) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278171) (lf 6936651388628737638412) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 8560280130087163756576) (lf 3162371) (lf 3162371))) (node (node (lf 158331889188880) (lf 9371972904725949218860) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1144052852273938544) (lf 1630279) (lf 1630279)) (node (lf 1144036915261587614) (lf 7305631307199385174030) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3408175) (lf 8117450201319434911804) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9887797105876965343236) (lf 3514795) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 12080513076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1022424877887946778) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 6936669408524805292054) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782145171) (lf 1035940071326973957) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388631) (lf 113263388508236) (lf 12282388631) (lf 12282388631)) (node (lf 990910679573217476) (lf 1022435875286089788) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800679) (lf 8560081968405024210970) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165851) (lf 10604118046) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216607263) (lf 138552827412566) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956933029675210) (lf 7674638245168773726220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 7231979450987862016036) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 12482723886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 1022435872064864268) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108474179749) (lf 7231916388498450808846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 7969885257028256448574) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 15301640238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 990869989991612430) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642343) (lf 8560226076996030562318) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3457387) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 9298122883533751631926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 1022439171941974048) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 6936723451720333836310) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404369013426501148682) (lf 7600833264370896437278) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105016045559987) (lf 9298185946023162839116) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110882003) (lf 1044959921273897028) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 8560036935707285307424) (lf 2056411) (lf 2056411))) (node (node (lf 88521357615255) (lf 7527109346167288709164) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685025441) (lf 126459138850916) (lf 12685025441) (lf 12685025441)) (node (lf 16980353229) (lf 8559955861018387841038) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 8560226090190170095654) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 7822239241346715402292) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 1022435872601735188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007727) (lf 8560009907512451268628) (lf 1007727) (lf 1007727))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9371864826031473524794) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 846767996055027750) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 8117423158830949711894) (lf 958515) (lf 958515))) (node (node (lf 12684894363) (lf 1134993975837835294) (lf 12684894363) (lf 12684894363)) (node (lf 1548475) (lf 9298185947122674466894) (lf 1548475) (lf 1548475)) (node (lf 1549287205854937112) (lf 1044959922616074328) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 115457101795695841518534718) (lf 7674701306558673305632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592727) (lf 9298086849239174463532) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940561512599404548) (lf 9298194966416557129828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 122610245099679) (lf 6936669404126758780942) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10403029131) (lf 3293529) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 927840486801653812) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 972859989528608790) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 8560145015501272629268) (lf 1859787) (lf 1859787))) (node (node (lf 117110136283283) (lf 3244417) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 136351925076026) (lf 12685058197) (lf 12685058197)) (node (lf 102762974708232082422267924) (lf 1022438073504071728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607381) (lf 112160789856286) (lf 14832607381) (lf 14832607381)) (node (lf 16980091061) (lf 136353669906516) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 6493974566855176880140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 6936768495413189017636) (lf 3293443) (lf 3293443))) (node (node (lf 87650737709102135901454371) (lf 9372080991117006307372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736546106338197510) (lf 1022399588180606988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811043) (lf 8191075022739054264334) (lf 811043) (lf 811043)) (node (lf 3522863) (lf 8191246184813662093372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13758472331) (lf 3457381) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 9371972909123995729972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 1022438072027676698) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315497005) (lf 8117261029244364079126) (lf 7315497005) (lf 7315497005))) (node (node (lf 117659959222418) (lf 14227767303) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642841255) (lf 954875278705459276) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573102740) (lf 1022439173821022268) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 7674701303260138422298) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121423) (lf 8486529181489698734110) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819292319) (lf 1035945569556414550) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 7010609501709550452748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 8560172045895129923620) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565667) (lf 13690830894) (lf 125905692565667) (lf 125905692565667)) (node (lf 1908935) (lf 1044959917515800588) (lf 1908935) (lf 1908935)) (node (lf 1044961022799544484) (lf 8191147080333092323342) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 8191291221909447508030) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 16912449582) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893197963) (lf 1022399588717477908) (lf 13893197963) (lf 13893197963)) (node (lf 13282196226605860044840) (lf 5903633724897170210836) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 12214730806) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010252525584) (lf 1022413883442593828) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040911055) (lf 7674638250666331865110) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698143899) (lf 8412490003615593103390) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150619963546) (lf 9372081008709192351820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 1022439174492110918) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566525) (lf 7674638256163890004000) (lf 8389566525) (lf 8389566525))) (node (node (lf 105014166282391) (lf 837764096207568940) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 6493929531958414721038) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7674692308155511570480) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204807) (lf 3375445) (lf 204807) (lf 204807)) (node (lf 11611234467) (lf 9297978767246163886132) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 1022401787874983958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 8560036929110215540756) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 927843785336537146) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1022425978204897318) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7969876227838769135638) (lf 811091) (lf 811091))) (node (node (lf 14832328853) (lf 98966650126366) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021045) (lf 9298276019115222040654) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384981) (lf 1044959923018727518) (lf 14564384981) (lf 14564384981)) (node (lf 140204511576254) (lf 7674728328156437577760) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 8191210140627843104918) (lf 954857686519414828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 9372063007504822370404) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 7674539167076483022862) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 8560226095687728234544) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271347279) (lf 1044959918186889238) (lf 61029271347279) (lf 61029271347279)) (node (lf 1663147) (lf 8560181044298291658772) (lf 1663147) (lf 1663147))) (node (node (lf 47830836387863) (lf 12214255623) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 1026922977138868282) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 1022421581634715708) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 8117288053041151606810) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853200020) (lf 9298086841542593069086) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576148511) (lf 1117009263874408532) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825607806998102042) (lf 7010501415318493364236) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 8191147092427720228900) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 12080021550) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 1022408384273760268) (lf 14430036163) (lf 14430036163)) (node (lf 1859747) (lf 7674584203072756809742) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 8117540273311982485564) (lf 3375413) (lf 3375413)))) (node (node (node (lf 25840603766799) (lf 3408231) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 9372062981116543303732) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 1022407286104293408) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 6936696430122569564182) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 16643981319) (lf 2214797335) (lf 2214797335)) (node (lf 2039991) (lf 119860458373196) (lf 2039991) (lf 2039991)) (node (lf 48934106587159) (lf 1022424880303865918) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 8117459189826991996954) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870935) (lf 954857684640055340) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866551) (lf 1135024762163953750) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718605901) (lf 7674701295563557027852) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211535) (lf 7305703377987562766374) (lf 3211535) (lf 3211535))) (node (node (lf 125355869642914) (lf 1035941170838618158) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777873) (lf 1022405085873045518) (lf 1777873) (lf 1777873)) (node (lf 57731273252903) (lf 8117414147233648443406) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 8191345265104976052286) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155653) (lf 3359043) (lf 8117504250012521594950) (lf 155653)) (node (lf 30239724216359) (lf 116555749425198) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107537483) (lf 1022420479036063758) (lf 6107537483) (lf 6107537483)) (node (lf 1071984270166999206) (lf 7969849201842958352398) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10604372106) (lf 3211625) (lf 10604372106) (lf 10604372106)) (node (lf 91277957943849737030778894) (lf 112162400469046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 1022421579755667488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 8117288050842128351254) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 138546787516421) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 13691125836) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106488855) (lf 1022435875420307518) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712007896) (lf 6936714450018637217824) (lf 16712007896) (lf 16712007896))) (node (node (lf 34636696838159) (lf 7600869300864496861228) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819341489) (lf 136354072559706) (lf 12819341489) (lf 12819341489)) (node (lf 14832853205) (lf 8117504218126684389388) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7674692302657953431590) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3457357) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1135033558256893998) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688581) (lf 1022413882368851988) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016101) (lf 8559964871516177481748) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 9298194941127789690934) (lf 3691405331) (lf 3691405331)) (node (lf 14027440332) (lf 1022425978070679588) (lf 14027440332) (lf 14027440332)) (node (lf 7584161841) (lf 7010609507207108591638) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698373275) (lf 918821190502826014) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 9298140911126400680014) (lf 68723570860085) (lf 68723570860085)) (node (lf 999917878962176150) (lf 1022439175163199568) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105000063196) (lf 7010609512704666730528) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 105014032031895) (lf 918828889500385324) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 16643981424) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418639) (lf 7674521152677973508110) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 7674701315354766327856) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740061028098951397380) (lf 3424599) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 1417261) (lf 8412553066105004310580) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 846759199962005526) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7010609506107596963860) (lf 2056429) (lf 2056429))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716799950764785684) (lf 963872582355566650) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1044959919260631078) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 8117540252421261557782) (lf 2056403) (lf 2056403))) (node (node (lf 12684894357) (lf 100066161770526) (lf 12684894357) (lf 12684894357)) (node (lf 1548469) (lf 963886876006727764) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (node (lf 8389599345) (lf 8560226086891635212320) (lf 8389599345) (lf 8389599345))) (node (node (lf 1297054836638023696) (lf 136350985551916) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369674949) (lf 9298276032309361573990) (lf 15369674949) (lf 15369674949)) (node (lf 1004422578034032798) (lf 6936696425724523053070) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440941) (lf 8117423179721670639676) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 119858847760436) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 846761398985261082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 8560280123490093989908) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 102262098051077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 1144016568390123578) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237781) (lf 936852083230507068) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 7969786158045244817434) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454295) (lf 119857371365406) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638307647519) (lf 126458199326806) (lf 34638307647519) (lf 34638307647519)) (node (lf 122610245066955) (lf 6936768482219049484300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8117414159328276348964) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 1035927976698888238) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 1022424876948422668) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 8117315068041846112270) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 7674728344649111994430) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8560280156475442823248) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1144031961552699438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 1022431474152505358) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243941) (lf 7969876223440722624526) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113260302033034) (lf 3359083) (lf 113260302033034) (lf 113260302033034)) (node (lf 62125695672361) (lf 113261912113206) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125265038) (lf 1022435873407041568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 7674584207470803320854) (lf 8523735143) (lf 8523735143))) (node (node (lf 10404224882845061103626) (lf 6641602572536254922782) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550600218) (lf 8486529206778466173004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151174) (lf 1022435875822960708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 6494001599448057430048) (lf 1007675) (lf 1007675))) (node (node (lf 86441664369572614550798350) (lf 7822239236948668891180) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819243169) (lf 9371972930014716657754) (lf 12819243169) (lf 12819243169)) (node (lf 139103053717709) (lf 6493920524759159963662) (lf 139103053717709) (lf 139103053717709)) (node (lf 3293461) (lf 8117423167627042734118) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 139646433361966) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1022424877485293588) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 7674566191972782178324) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 112162668904506) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1022439172210409508) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 8560136009401529499670) (lf 974965) (lf 974965))) (node (node (lf 8043618172539877081226) (lf 10603577374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1423205656064065580) (lf 136353267253326) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777753) (lf 999917871176597592) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 8191201133424225517600) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122608365592731) (lf 113261241024556) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042021443) (lf 139654620758136) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913288357382309134366) (lf 8559964868217642598414) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326241) (lf 7674728336952530599984) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2885787659) (lf 3211609) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1022425977131155478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 8191201126827155750932) (lf 2056431) (lf 2056431))) (node (node (lf 10182981059645284720644) (lf 3473791) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148170901) (lf 125356808634426) (lf 12148170901) (lf 12148170901)) (node (lf 48933972254741) (lf 1022425978875985968) (lf 48933972254741) (lf 48933972254741)) (node (lf 137454121795762) (lf 8560280124589605617686) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14832607393) (lf 102265185058846) (lf 14832607393) (lf 14832607393)) (node (lf 2072765) (lf 125358553464916) (lf 2072765) (lf 2072765)) (node (lf 51133398212635) (lf 7010438364923710062604) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 8560289137286418513952) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 9371981911925203976236) (lf 1319071) (lf 1319071)) (node (lf 56630151012419) (lf 138001326563388) (lf 56630151012419) (lf 56630151012419)) (node (lf 827491) (lf 7674566188674247294990) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 8191237177614407335996) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9887797121270128132100) (lf 3375461) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 136351522422836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1022425977399590938) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 7010456384819777716246) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782210711) (lf 1144026463994478597) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292327) (lf 927853680941187148) (lf 12819292327) (lf 12819292327)) (node (lf 990910679573217428) (lf 990895278759051324) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800663) (lf 7010609509406131847194) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 136350046027806) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325111) (lf 139652339056726) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 8117360102938608271372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 7674701308757696561188) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 102262098051118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630405) (lf 1022438071088152588) (lf 1630405) (lf 1630405)) (node (lf 1062977070778040516) (lf 7674638246268285353998) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359035) (lf 8117459209618201296958) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 15435874350) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 1022438071222370318) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 8117540248023215046670) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957263) (lf 3506539) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 119858981978166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 1130525562998865952) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735087) (lf 7674593214670058078230) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579283) (lf 7822194193255813709854) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 1035940071998275660) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 1022431477910601798) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 6936768493214165762080) (lf 2056379) (lf 2056379))) (node (node (lf 88521357615247) (lf 7600896322462261133356) (lf 88521357615247) (lf 88521357615247)) (node (lf 1450145) (lf 15301738596) (lf 1450145) (lf 1450145)) (node (lf 1135028616763703500) (lf 5682272792713718054926) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3227927) (lf 8191345251910836518950) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 3154468899) (lf 100067638165556) (lf 3154468899) (lf 3154468899)) (node (lf 100344237589254090412032012) (lf 1022438071625023508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909387) (lf 7231862348601457147924) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 8043708259921224646714) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1022420480646676518) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 8191210135125922136086) (lf 974947) (lf 974947))) (node (node (lf 14832378011) (lf 6715425577628246376478) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 9298194954321929224270) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601495457816) (lf 999920070199853148) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140203773386943) (lf 8117423164328507850784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 7896161321232462676012) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940565910645915652) (lf 9371981942711529554020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202699612367) (lf 7010456380421731205134) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260709) (lf 8560181059691454447664) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 9298086853637220974644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 1022435872735952918) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859755) (lf 7674728321559367811092) (lf 1859755) (lf 1859755))) (node (node (lf 14295670933) (lf 3309953) (lf 14295670933) (lf 14295670933)) (node (lf 12148056213) (lf 138550948364346) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726246480931749908) (lf 1022439173015715888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131061) (lf 7010483408616565243930) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607373) (lf 9298077834343338311710) (lf 14832607373) (lf 14832607373)) (node (lf 16980091053) (lf 138552693194836) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 6936696424625011425292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 7010555471708161441828) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 819754091852234798) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 1022401787203895308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (node (lf 3211569) (lf 8560181066288524214332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13758734477) (lf 3506533) (lf 13758734477) (lf 13758734477)) (node (lf 26941189349415) (lf 1035926877858742324) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945487) (lf 1022439171539320858) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484325) (lf 8191048005539336503318) (lf 16980484325) (lf 16980484325))) (node (node (lf 117659959279767) (lf 15301640197) (lf 117659959279767) (lf 117659959279767)) (node (lf 855784546461073558) (lf 9371900864724097204300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 1130525564877914172) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8117423161029972967450) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 1026907583976079390) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325175) (lf 9150621006130030886998) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 7674692288364302270476) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 8560226089090658467876) (lf 3293453) (lf 3293453))) (node (node (lf 125906229436579) (lf 112157702848558) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712325) (lf 1022398488803180558) (lf 1712325) (lf 1712325)) (node (lf 1062975421309026468) (lf 8560081961807954444302) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506491) (lf 8560226103384309628990) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 15436529831) (lf 17046683694) (lf 15436529831) (lf 15436529831)) (node (lf 14698504387) (lf 1022401787740766228) (lf 14698504387) (lf 14698504387)) (node (lf 13282196226605860028456) (lf 7231799298206673846292) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540220432) (lf 846766896543399972) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114718415) (lf 7969786155846221561878) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 8486276979910565527582) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 116562057658446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631447) (lf 1044959921408114758) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389501021) (lf 7969786161343779700768) (lf 8389501021) (lf 8389501021))) (node (node (lf 122606352326807) (lf 9371783753541599313964) (lf 122606352326807) (lf 122606352326807)) (node (lf 97322144410151951708749891) (lf 15435956326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909938719) (lf 6936651389728249266190) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277083) (lf 7969840213335401267248) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204805) (lf 3424597) (lf 204805) (lf 204805)) (node (lf 12550774955) (lf 9371765743541136310324) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1022405086409916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 7231916391796985692180) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 9298086856935755857978) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134419) (lf 1022431475763118118) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8117450180428713984022) (lf 811059) (lf 811059))) (node (node (lf 12684845197) (lf 810734801861902366) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 8043744303011894837332) (lf 12685107373) (lf 12685107373)) (node (lf 136903762043093) (lf 5903597691702104670220) (lf 136903762043093) (lf 136903762043093)) (node (lf 1148555359906676926) (lf 7969876233336327274528) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140627843104910) (lf 117659287601196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311491) (lf 9372081021903331885156) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609976598687) (lf 8117261024846317568014) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227943) (lf 8560280138883256778800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 954862084565925940) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 1022405086678351898) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 7969930269934786052116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 30238650327059) (lf 918836583665713157) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 9298185936127558189114) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 882808887701962812) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564565) (lf 8191075029336124031002) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282853200012) (lf 116558836432926) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705591) (lf 1144030862041284692) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350227) (lf 7231862344203410636812) (lf 122610379350227) (lf 122610379350227)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 98963563118638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101703) (lf 1022413881831981068) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 6494001589552452780046) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8191327249606954909756) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863667727) (lf 3424615) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 9372080995515052818484) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439694991) (lf 1022408385615937568) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484269) (lf 7010483406417541988374) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 2039989) (lf 9298140910026889052236) (lf 2039989) (lf 2039989)) (node (lf 52232775721031) (lf 1022425979815510078) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131097) (lf 8117504225823265783834) (lf 8121131097) (lf 8121131097))) (node (node (lf 52228882915351) (lf 11543101484) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551866527) (lf 1144031961552912470) (lf 140200551866527) (lf 140200551866527)) (node (lf 68725718556749) (lf 7969849200743446724620) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244303) (lf 7674638259462424887334) (lf 3244303) (lf 3244303))) (node (node (lf 125356406513826) (lf 113257214492718) (lf 125356406513826) (lf 125356406513826)) (node (lf 1908945) (lf 1022407284896333838) (lf 1908945) (lf 1908945)) (node (lf 108203214782563847118798918) (lf 8191201123528620867598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 8560280146579838173246) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548869) (lf 3490115) (lf 8560226107782356140102) (lf 548869)) (node (lf 56628003266595) (lf 14362001454) (lf 56628003266595) (lf 56628003266595)) (node (lf 5302214723) (lf 1022424877082640398) (lf 5302214723) (lf 5302214723)) (node (lf 1044962122311188646) (lf 8117423154432903200782) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 113260302033034) (lf 3228009) (lf 113260302033034) (lf 113260302033034)) (node (lf 1450033) (lf 8412634131997808754742) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 1022424878290599968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 8191075027137100775446) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738740763) (lf 138546787516423) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 136353133035596) (lf 32439015923739) (lf 32439015923739)) (node (lf 47834326425623) (lf 1044959920871243838) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 7010501426313609642016) (lf 1024123) (lf 1024123))) (node (node (lf 52228882882575) (lf 98967589650476) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819341473) (lf 138553095848026) (lf 12819341473) (lf 12819341473)) (node (lf 139103053766861) (lf 8191291194421656813580) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195157) (lf 8117414160427787976742) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106663500726410) (lf 3490125) (lf 106663500726410) (lf 106663500726410)) (node (lf 3288670245) (lf 1144040757645852718) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 846758100450377748) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 6493947549655459119124) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 9371981917422762115126) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1022431475628900388) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7674692293861860409366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776339) (lf 927828389891784734) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860077) (lf 125358150811726) (lf 68723570860077) (lf 68723570860077)) (node (lf 972895731106496662) (lf 1044959922079203408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105000063164) (lf 7674692299359418548256) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 122606218076311) (lf 9371864818334892130348) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161633475) (lf 16912449648) (lf 14161633475) (lf 14161633475)) (node (lf 52232641437727) (lf 7969669057857863204878) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 837768494254080052) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1022420479572934678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 7231970434992514236436) (lf 1941707) (lf 1941707))) (node (node (lf 10182981044251920580612) (lf 3383707) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11363716796102272647188) (lf 119859250413626) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 846773493613166640) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 14832378005) (lf 8412535039611866890270) (lf 14832378005) (lf 14832378005)) (node (lf 16980091061) (lf 119860995244116) (lf 16980091061) (lf 16980091061)) (node (lf 52233044189211) (lf 7010429357724455305228) (lf 52233044189211) (lf 52233044189211)) (node (lf 211114689265784) (lf 8117540257918819696672) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 158331889238040) (lf 138550008840236) (lf 158331889238040) (lf 158331889238040)) (node (lf 125908377247941) (lf 9372063008604333998182) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144036915530088606) (lf 7010483402019495477262) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3457325) (lf 8191210156016643063868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217707533) (lf 3244383) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 125356405981236) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 1022420479841370138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 5903651740395191353366) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 102262098051079) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292339) (lf 9372062984415078187066) (lf 12819292339) (lf 12819292339)) (node (lf 119311307415701) (lf 1022431477239513148) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 8117360110635189665818) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022454287) (lf 125354929586206) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672815) (lf 14362214486) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 7010555458514021908492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 8191201135623248773156) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1144014369366392878) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 1022425976460066828) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 6936768483318561112078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 7969876249829001691198) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 8560289163674697580624) (lf 286731)) (node (lf 88859811120682653817520134) (lf 14630469678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 972855591482097678) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 8117459183229922230286) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3391851) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 116560447045686) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 990879885596262432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 8117306065240637866006) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404368998033136959498) (lf 6715389548831227346974) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178115550791936065562) (lf 1026932872743518284) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151126) (lf 1022438074846249028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 7010510433512864399392) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572614550765582) (lf 100067101294636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 1135026961187209306) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 7231790287708884205582) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 8191210143922015158310) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3490127) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 1144052852273938478) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 1022425976996937748) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 7969714097152671875092) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 918836586081779770) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 1044959919126413348) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 7305766419586253045782) (lf 958563) (lf 958563))) (node (node (lf 10805797013) (lf 1026907583170330654) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 138552290541646) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882133) (lf 1022439175700070488) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 8560136014899087638560) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 8412643133699505373228) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 139654889193596) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 5903651735997144842254) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359011) (lf 8117450194722365145136) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1812062219) (lf 3227993) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350157) (lf 8043708256622689763380) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 936831192509579286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 8560136008302017871892) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 3506559) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 126456320278586) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 1022431476434206768) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 8560289131788860375062) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684796045) (lf 837756399626174494) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 126458065109076) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 7674521151578461880332) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7674593222366639472676) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1144008871808729132) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1022395190134030348) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 7969714093854136991758) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 7674737350748855124028) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9887797121270329483268) (lf 3391845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 138550545711156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 1022431474957811738) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 7231817313704694988822) (lf 8389501005) (lf 8389501005))) (node (node (lf 100066162565266) (lf 1144026463994478599) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819292311) (lf 7896161338824648720460) (lf 12819292311) (lf 12819292311)) (node (lf 972894631594852500) (lf 1022438074309378108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 8117414153830718210074) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121431) (lf 138549069316126) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819325087) (lf 8486529212276024311894) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 8191147079233580695564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 8117423166527531106340) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 1135009369000722478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712327) (lf 1022439170599796748) (lf 1712327) (lf 1712327)) (node (lf 1062977070778040484) (lf 7969786151448175050766) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391803) (lf 8191246185913173721150) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 12215181474) (lf 917550) (lf 12215181474) (lf 12215181474)) (node (lf 13893198019) (lf 1044959917650018318) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227497) (lf 8191345238716696985614) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 3539307) (lf 2214731789) (lf 2214731789)) (node (lf 1450156) (lf 125356540198966) (lf 1450156) (lf 1450156)) (node (lf 62127843434513) (lf 1044959918857977888) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 6936768487716607623190) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671579275) (lf 7895981169550786134046) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 9150621000632472748108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881991) (lf 1022435875957178438) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 7822257251347178405932) (lf 122606352326811) (lf 122606352326811)) (node (lf 104466222547104) (lf 136354743648356) (lf 104466222547104) (lf 104466222547104)) (node (lf 1826911) (lf 5903633721598635327502) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7010609521500759752752) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3260753) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 8412535051706494795828) (lf 3959808043) (lf 3959808043)) (node (lf 100344827885064449117683724) (lf 1022439171136667668) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 7010510426915794632724) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 113262180548666) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1022421580158320678) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 8560145016600784257046) (lf 974931) (lf 974931))) (node (node (lf 10403094669) (lf 6862999530218191224862) (lf 10403094669) (lf 10403094669)) (node (lf 103916399665325) (lf 1135020364117442638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1549304248486510616) (lf 1022439175968505948) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140204511707358) (lf 8191210140623480274976) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7010483411371519295630) (lf 116559775957036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953940565911115702276) (lf 1144039658134306916) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 122610245034143) (lf 7231817309306648477710) (lf 122610245034143) (lf 122610245034143)) (node (lf 3309861) (lf 8117504237917893689392) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 8043735278220454035508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 1022438071759241238) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056395) (lf 8560172037099036901396) (lf 2056395) (lf 2056395))) (node (node (lf 116560313360530) (lf 11543085061) (lf 116560313360530) (lf 116560313360530)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510599237843) (lf 1044959919931719728) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566565) (lf 7231844337501482516506) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 113260301500446) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 7674566187574735667212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 7231916400593078714404) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 927840484519739438) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854511622) (lf 1022405085738827788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892579) (lf 6493992582353198022670) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 8191291220809935880252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 112161729912970) (lf 3539301) (lf 112161729912970) (lf 112161729912970)) (node (lf 34637904994343) (lf 9371981916323250487348) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 1130525562596212762) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 8559982887014198624278) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386419851410) (lf 15435874309) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1499317) (lf 117661435084876) (lf 1499317) (lf 1499317)) (node (lf 52232775721043) (lf 1044938474623098940) (lf 52232775721043) (lf 52232775721043)) (node (lf 2039929) (lf 8191210137324945391642) (lf 2039929) (lf 2039929))) (node (node (lf 52231030448159) (lf 9298194927933650157598) (lf 52231030448159) (lf 52231030448159)) (node (lf 17114325151) (lf 9298194958719975735382) (lf 17114325151) (lf 17114325151)) (node (lf 51133398294605) (lf 8191201122429109239820) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326221) (lf 8560280132286187012132) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 1144026463994478638) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777861) (lf 1022399588314824718) (lf 1777861) (lf 1777861)) (node (lf 65427989127239) (lf 7010609502809062080526) (lf 65427989127239) (lf 65427989127239)) (node (lf 3522875) (lf 8117540274411494113342) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 126456052375714) (lf 1035953265466703918) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698504331) (lf 1022405086275698708) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 7674521155976508391444) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 138550679928886) (lf 3557187619) (lf 3557187619)) (node (lf 1513271052884099088) (lf 1022420480512458788) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139654017630414) (lf 8117360108436166410262) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14698111123) (lf 774706004842872862) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 954876378217087054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 118211661586583) (lf 972891875365814352) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389500989) (lf 8117360113933724549152) (lf 8389500989) (lf 8389500989))) (node (node (lf 105014166282383) (lf 7822338316140471222316) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 136354877866086) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 7010438366023221690382) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408159) (lf 8117414165925346115632) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3473749) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 7600896326860307644468) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1022407285433204758) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 7674638249566820237332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 116560715481146) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569923) (lf 1022435873809694758) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8191237156723686408214) (lf 679987) (lf 679987))) (node (node (lf 14832328845) (lf 9297969747952281223198) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021037) (lf 117661971955796) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711885015) (lf 6493893502061884063756) (lf 16711885015) (lf 16711885015)) (node (lf 8523849849) (lf 8117450185926272122912) (lf 8523849849) (lf 8523849849))) (node (node (lf 8191210140627843072142) (lf 119858310889516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182403) (lf 1117019159479058534) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579551) (lf 8191048001141289992206) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 8560289146082511536176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 9298113875234985246772) (lf 103915728511141) (lf 103915728511141)) (node (lf 43435743043599) (lf 1022407285701640218) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 8560226080294565445652) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 954865381221548037) (lf 47830836371475) (lf 47830836371475)) (node (lf 65425170161703) (lf 9371972912422530613306) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 1022424880169648188) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 6936714446720102334490) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282450497676) (lf 8412670147600688250910) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 34638576082975) (lf 9372081013107238862932) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610379350219) (lf 7674584201973245181964) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 7010609514903689986084) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1144013269854748718) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 846753702403866636) (lf 15503843527) (lf 15503843527)) (node (lf 59930430971941) (lf 6936723447322287325198) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 8560262131081817030716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 81604190059559036492267526) (lf 3457383) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 7527109351664846848054) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 1022413883174158368) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 7231844335302459260950) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (node (lf 16644489396) (lf 9371927886321861476428) (lf 16644489396) (lf 16644489396)) (node (lf 65427317923927) (lf 936853182742134846) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121032793) (lf 8560226083593100328986) (lf 8121032793) (lf 8121032793))) (node (node (lf 34636696870927) (lf 94565516558380) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551833759) (lf 125358956118106) (lf 140200551833759) (lf 140200551833759)) (node (lf 1567320846287667276) (lf 8117423153333391573004) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3260687) (lf 8117360117232259432486) (lf 3260687) (lf 3260687))) (node (node (lf 1026919682631049378) (lf 1135020364117164078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1908953) (lf 1022408384407977998) (lf 1908953) (lf 1908953)) (node (lf 108203214782563847118798886) (lf 8560136005003482988558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 8191291225207982391364) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 8191345269503022563398) (lf 90119)) (node (lf 56628540203047) (lf 117655261069358) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 1022425976594284558) (lf 6107553867) (lf 6107553867)) (node (lf 1071983720075411622) (lf 8191210130727875624974) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13825597578) (lf 3309929) (lf 13825597578) (lf 13825597578)) (node (lf 62125695688749) (lf 8486421108292781178934) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 1022425977802244128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 8560009908611962896406) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738707987) (lf 1144052852273938439) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 138552156323916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317907527) (lf 1022425980218163268) (lf 65427317907527) (lf 65427317907527)) (node (lf 1040507) (lf 7674584212968361459744) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431767) (lf 810742498443296812) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 139652607492186) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 8560226075896518934540) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 7674701309857208188966) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 136347495825454) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688525) (lf 1022420479438716948) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 8559982885914686996500) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1144014369366868022) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1022435873675477028) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 8117414151631694954518) (lf 7583965233) (lf 7583965233))) (node (node (lf 102815008776331) (lf 954849988058660894) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810925) (lf 126457662455886) (lf 68723570810925) (lf 68723570810925)) (node (lf 999917878962077846) (lf 1130531063778312272) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139104999932092) (lf 7969840204539308245024) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 105014032031887) (lf 7822347323339725979692) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 17046683760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364418591) (lf 8117243010447808053262) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 8117423173124600873008) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898317) (lf 9371783757939645825076) (lf 33538124898317) (lf 33538124898317)) (node (lf 8117504253868195217548) (lf 855766399216762902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 7969840197942238478356) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 9298140900131284402234) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076869) (lf 1022420481317765168) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 8560262110191096102934) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 8486322015906839314462) (lf 12684894349) (lf 12684894349)) (node (lf 1548461) (lf 8412697198885266473044) (lf 1548461) (lf 1548461)) (node (lf 51133398278219) (lf 8559955859918876213260) (lf 51133398278219) (lf 51133398278219)) (node (lf 211114689233008) (lf 8191345248612301635616) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 158331889238032) (lf 139649520484396) (lf 158331889238032) (lf 158331889238032)) (node (lf 1026937276964839618) (lf 9372081023002843512934) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144036915530023070) (lf 7231844330904412749838) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522861) (lf 7969876248729490063420) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 126455917625396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 1022421579353014298) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 6493947550754970746902) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615985488019) (lf 13690830855) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388647) (lf 9372080998813587701818) (lf 12282388647) (lf 12282388647)) (node (lf 121510330671253) (lf 972880880249536572) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 8191147086930162090010) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636831121435) (lf 126454441230366) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216672799) (lf 136353804124246) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 7231916387398939181068) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8560136017098110894116) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 918836583665713198) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 7010555459613533536270) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506487) (lf 8117450202418946539582) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 8191345279398627213400) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1135026961187029038) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498665) (lf 8117504219226196017166) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731791) (lf 3441003) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 117659958689846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 1022438072430329888) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 8560027923010472411158) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404369013426501148690) (lf 6862963501421172195358) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178124557991190806554) (lf 9150611993433217990732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 1022439174357893188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 7674593220167616217120) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 9371765739143089799212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548449) (lf 9372081016405773746266) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 7674512145478718750734) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 8117504232420335550502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3178833) (lf 122887) (lf 122887)) (node (lf 3020251171) (lf 7527091336166825705524) (lf 3020251171) (lf 3020251171)) (node (lf 51132458639373) (lf 1022431474555158548) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 8117288049742616723476) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 9298077849736501100602) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 1022413883576811558) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 7674701301061115166742) (lf 958547) (lf 958547))) (node (node (lf 10805797005) (lf 86868935163934) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 139651802185806) (lf 12685107373) (lf 12685107373)) (node (lf 1549304248486510676) (lf 1130525566756962392) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8523604031) (lf 7231979448788838760480) (lf 8523604031) (lf 8523604031))) (node (node (lf 122606218043535) (lf 8486430109994477797420) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868503918561476612) (lf 9150621013826612281444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202699612375) (lf 6493947546356924235790) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178789) (lf 8560172052492199690288) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 113261777895476) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707854109071898083468) (lf 1022431474689376278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 8117423157731438084116) (lf 1958059) (lf 1958059))) (node (node (lf 14295408787) (lf 3539327) (lf 14295408787) (lf 14295408787)) (node (lf 12685058213) (lf 12483166266) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 1022435874480783408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131109) (lf 6493974574551758274586) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 9297996769550045495326) (lf 14832279693) (lf 14832279693)) (node (lf 139100905971885) (lf 14227996756) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909840411) (lf 8191029985643268849676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 9372062976718496792620) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 1022398488668962828) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 811075) (lf 8117288046444081840142) (lf 811075) (lf 811075)) (node (lf 3506479) (lf 8117459208518689669180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11610988683) (lf 3424613) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 139650057355316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 1022435873004388378) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 7674539171474529533974) (lf 8389500973) (lf 8389500973))) (node (node (lf 117658348609682) (lf 13825064967) (lf 117658348609682) (lf 117658348609682)) (node (lf 12282290327) (lf 116561923440716) (lf 12282290327) (lf 12282290327)) (node (lf 990909030104334484) (lf 999902478013808700) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 8191201130125690634266) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 139648580960286) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325179) (lf 9150611998930776129622) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 8560081960708442816524) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 8191210142822503530532) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499043) (lf 1144016568389681198) (lf 99517413499043) (lf 99517413499043)) (node (lf 1777863) (lf 1130525561656688652) (lf 1777863) (lf 1777863)) (node (lf 8707908163813707907236) (lf 8117360104038119899150) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 8117504245614475083838) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436406946) (lf 16643981358) (lf 15436406946) (lf 15436406946)) (node (lf 14698537163) (lf 675621314609987604) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757368004648) (lf 8560289127390813863950) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 126456051843126) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 1022408385884373028) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 7010555464011580047382) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 94568603549726) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 1144026463994773580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110881943) (lf 1022438074980466758) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566557) (lf 7305703374689027883040) (lf 8389566557) (lf 8389566557))) (node (node (lf 88521357582479) (lf 102266124582956) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 138553766936676) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 6124994650483552600078) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 7305757426680649449520) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139271) (lf 3342673) (lf 139271) (lf 139271)) (node (lf 3154468875) (lf 819754095744565300) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939107644646129676) (lf 1044959918052671508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 7674593213570546450452) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 8412643141396086767674) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1022424878693253158) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7674728322658879438870) (lf 974899) (lf 974899))) (node (node (lf 12684845205) (lf 7822230222052832739358) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1144027563506401358) (lf 12685107381) (lf 12685107381)) (node (lf 1549304248486494232) (lf 1044959922884509788) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 140204511707326) (lf 8560145022098342395936) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8191075032088930599054) (lf 8486457131592242069548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295802051) (lf 9298276031209849946212) (lf 14295802051) (lf 14295802051)) (node (lf 140202699612319) (lf 7305604285601620901902) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 8191291214212866113584) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 116560312827956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 1022439171270885398) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 7674737328758622568468) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8486529196882861523002) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 855787289937690684) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 7674566195271317061658) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889287708812) (lf 8486430102297896402974) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638576148527) (lf 9298185950421209350228) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584816600607743361050) (lf 8560009903114404757516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3482023) (lf 7674638258362913259556) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 954862082686615598) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1022407284762116108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 6936714440123032567822) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 8560226102284798001212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 1144013269855240244) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 1044959918455324698) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 6493974572352735019030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 16643981317) (lf 1677910037) (lf 1677910037)) (node (lf 16711606453) (lf 963882477960216652) (lf 16711606453) (lf 16711606453)) (node (lf 48934106587207) (lf 1044959920737026108) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147481) (lf 8560145018799807512602) (lf 8121147481) (lf 8121147481))) (node (node (lf 17044242358287) (lf 1134993975838375966) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911309471) (lf 1117010363386036310) (lf 105015911309471) (lf 105015911309471)) (node (lf 68725718605909) (lf 7231979437793722482700) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162383) (lf 6936768496512700645414) (lf 3162383) (lf 3162383))) (node (node (lf 98967590576290) (lf 13825065006) (lf 98967590576290) (lf 98967590576290)) (node (lf 1908933) (lf 1022401787338113038) (lf 1908933) (lf 1908933)) (node (lf 65427989127207) (lf 7674692289463813898254) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195197) (lf 8191327250706466537534) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1144039658134208558) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022407285298987028) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 7969669061156398088212) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 1513271052884082704) (lf 1022421580024102948) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 62129856913489) (lf 8191147084731138834454) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 9297933719155262193694) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 117661569302606) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 1022435876628267088) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389369917) (lf 8191147090228696973344) (lf 8389369917) (lf 8389369917))) (node (node (lf 122606352326799) (lf 112161729380396) (lf 122606352326799) (lf 122606352326799)) (node (lf 14161584323) (lf 138553901154406) (lf 14161584323) (lf 14161584323)) (node (lf 52232909873183) (lf 7231799294908138962958) (lf 52232909873183) (lf 52232909873183)) (node (lf 3490079) (lf 8191201142220318539824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3490133) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 7822257255745224917044) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1022408384944848918) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 7969786154746709934100) (lf 1958125) (lf 1958125))) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 954865383100809274) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 1022438072832983078) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 8117504223624242528278) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607387) (lf 6863008537417445982238) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 8412679184486756958292) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 6936615359831718608908) (lf 16711885013) (lf 16711885013)) (node (lf 8523849841) (lf 8117459193125526880288) (lf 8523849841) (lf 8523849841))) (node (node (lf 1318945) (lf 125355869110316) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 1135033558256975974) (lf 14295867589) (lf 14295867589)) (node (lf 140202699514015) (lf 8559982882616152113166) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326247) (lf 7674701321951836094524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624369291) (lf 3539291) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1022408385213284378) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 8560262109091584475156) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447049751) (lf 12482723845) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 1035930176393625658) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 891816086956720188) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 7010555466210603302938) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282853150860) (lf 9298113863140357341214) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 8191093036038052151308) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7231970443788607258660) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 918834384642424878) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503909063) (lf 1022420478901846028) (lf 15503909063) (lf 15503909063)) (node (lf 57731139018789) (lf 7010510423617259749390) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 8191345264005464424508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 81605370651179753903570950) (lf 3506535) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 102266795671606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 846764697520144416) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413527748780) (lf 7674566193072293806102) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 1022431477373730878) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 8117540254620284813338) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52228882915343) (lf 1144008871808188460) (lf 52228882915343) (lf 52228882915343)) (node (lf 1144019321196298398) (lf 126458467762266) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 121510733455565) (lf 8191210129628363997196) (lf 121510733455565) (lf 121510733455565)) (node (lf 3293455) (lf 8560081975002093977638) (lf 3293455) (lf 3293455))) (node (node (lf 125356406571173) (lf 1144027563506122798) (lf 125356406571173) (lf 125356406571173)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 7231979438893234110478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b28b3c65100c2426a8b2c15f02b2458e0288074a2c3016c0424ac78e121c2c563515f8cd6079c129515d970a16844b64b8f8e121c1c5c74b758dd21bac5ba45eba07217aa784cf3d0bbe3c227f8c419010201827f6c3ef07ea0e9a76ac4b10d9539f67038ff108ae3fb26e3cdc71cfa05dc76a515b9db23a0c0bb8dcea2b314fc38147eb8b9a1a3c37882070bf91d763ae87eaa2af425c13e51558fb20b028a9c6d50cce172c382886b0fb222dc2f282c7099a1c828a8c7ef0fc722bc3f182e0a29f0b04129914d8fba1f1644e87c4a297101c80e5029846a40a28a4c4ab0b32154a415c89d1055451e15b86caa28b1c2c11a8357060d450e25884eea2830b04438c871113a1f7289fc86f115e1f0a89ec7cd0fe1412e82586bea277087c6615125a24a010a89cc53b0a4144de44e88708f571eac24e476391561d8c02147ab906e070c3ff87aaa1f343e4021513590de22bc45d5133a21214d2898c8490f1f22cc3c748a19172228435f510783861e4e8838792a25f026c0e4512d805a132c29b80c52257212c3c2c8b50f0944a65c385791611213642688ab2245449e1918996a24b44043b051238f4e0722890cb450af62be288fc5790aee2bba88ec0a301c5446e88d8b2f0b2e2daa88dc5990b3a2c7a88ccb210b462d7a88bcb85160e15d45a95115975a41ce5c2859916d11db6839876c94730a6c14f8a38a22722bc3f151118dba228e45788a30d7d443e455884ca21b1e8c3bbc8b30eed442e0e19109909a441e45587a6a13b1ba434585250a4616541e48731213a17ea882c87d0fe1440e3d381c2a11f1bbc285908f0bf520c64189101916a1db287fc3f90e0543f602181eb0f621d823b2c0430eca213a87cd0f90ec543ee42690f9915620ca87bc231064a0c2a87ac7110ada193439d50f3a1ba15bc32d84bf097a08f411c802487470e8c1ce84e8a083045c82050f1856a0acc84f50ef8e120a7c08290370aa643b63fa880110bd43ae38786970e6d436e37990daa1031c4484050e98e1a163c3914843915e210a446c687092218f44468460905b21a441650e790021fd2872c7e510fb227443e508b8c7a422c3f850898e160d6c84450e38e160a7c1ac8306a1c3411c45b50df8e261c92848c5cd2121437632886c50add436e06f82e2a1b30f342fd50d7856613a486ac3b90049434e38982ad06d60c72868c411096215fc2b750178e26405418d901705660ad485150cf8e261c9a866c10b21971e8c3ccc8b30f3143263d490c78eca010a80ac7130cb208fc1209014a18b0cc4858488d911a22e4413475d8eba1f02448c8910c79428638986c905660ad48508570a1871c4c2b586c9063943061e28444a163045c85850ada15a210a85fc6c909d542ee33e90baa17b08ec19d90bb80e609b242ac8c510a942e62c78726a16f0cfc38986790b221ca285ac0b101e942ce2c8844aa1631c4c1568377062d42be25984b5004904a63898129213142b645788c8882b106420a80248bff17342ff50ab8baa1a641f38606a15317542ec821691171d74445863c8f9318f413e888d11721f22811c63d116e23144455019a046414a42ec85d2032414a3acc75910b9429e039826ea14b22e442b50a3883a428620d8024a13f104c2078024a08b411442b509d90f6232284dc5d70bb2009284cc4b70b6215c2411c89d1045419e33e90668fdb12a42ba85508eaf174c33985ec8eab174c33b906688bb17343f687f10eaa1d5c3e4887911220a0c2ff845d0c791f4615683310c951d6e3ad87d0a12f1f2c43dc8af10f54256116828704f94086810863ca1270d2482a5091879a17fa847c87d113a2112325c64f0c960dac18a507d8e6241f413e508d8c7a216c845c89d1121422614f8306a10f08d414f830ea10b129c2855083896e16c40758528a10316043914fbd8d4e1a847de507f90aa231445b47cd913a1f3283ec7cd113a232a83dc0a901a91d9644b8764a0f3015421d8074a0ef03f405280c3038a41d63c29073916a1e92088c4b70ad5043e088800b021d41c604a81c0a0df02bc05686caa0db0a9c18a506b8a221b2a834c1d303f111de23b901187d60fb4222447788ee4042833c7130476196a788c22104523c42832c6a30d4e3d0a831c5d520c31c3c365505f8282051c16a47b1916a1ec2003c1d30431000600780070002010c1e7875f102722cc409505d861e063c3f688b90f39416e38290590aaa0c2442a86b10eba22dc39050598e0a1fac3f9875d0eb222dc42e85530aaa1abc315872083170d7403d818aa0af08ec137813d0635415638686730e49414e38386ed06ce1cc2828c6d70e0e1bac253904f8c4e1c8445b875d0fd6227c18386390d7d189e313862d209b1afc183904b914622bc3f7504986da410a823c8c50fd541163aa88c6a027404c2b850438e26410611d832f0631409e2e586dd0cd6409a81fc5d30bd540f638884110add40ee06981588e571c3433c872aa0730fd43815037820a0c3a81ac3bb004940ce38884b70b5a105c2b450318e2212dc2d684170ae140be2e983c50be540b6463902b91721fb2814c29b060d409e0f385e4a04b0eb47e450238c7a231c810c8b91119407e15682b30431407638484a90aee154280dc709020a0c2a461c8c5118540663ac88cca02f15bc364831aa02b15bc809c4bd097e0092808c3a107d1) (ReplayFast.packedGroup 6 0x483625584a91685482e203807b0d2a118a904c29f0611481e82c8308a40b0d8c1ac89eaa40710342e152018c7e1cda8ffc2071f0147f606984eaa3f7034c0af5195867646528d5c4a7235547e60fa86770be547de20891d8a3eb08c414d830ca3e719ec1a9c3530e5147c625384cea3df08ec18a51ed8822161c2b751eb854e1b2a87cd0f9093547a6039844ca3cf08ec83651e5847e478e12090aea3c30f9c24151df865a41b28eec61d2291476e34b8734a3b319f4039844aa3af1b7c45150ada15a14328eac8011065474e3048702a3a3006c15b51cf8c3a470a8e6c4b109d1472e30e87030a2a46bc30251c98246405a8e3c1d503ed47160918331202d142e30e87030a56142c1e491c38c02181431f91c1842a074c2f651bf8792181a2bfc57f07fa45228dec3ad099e10c48ddc823107946e6423888ea36f1b3c255852d212946d634b83ef07fa18028d9c4af09d146c60768524a35f075c10a51ad875e1ffc02151ab8a5a142a8d4c6730e45469e02c84868bd7188c2f551998a7a12bc8ac83f107ee46621e0c675078240fa8d2c34b2347162439351a18e0e0d8414d8731233f228446342bb8576178a8cec759111d42561d69094a337015c041519989da14948cbc0a901d9465611d831aa3270cdc18d5191895614b480e918f8a16210c42c47d78fae1d828c6d1830aa9215e1b087f510ad404e0f39012a31712bc1e2858d09d146263b087d70521461e306905d8cd2417284ac575212a1fb28c2c8c7214a1fb28c1d07f0e41460633787208aff12c42bf83c509d1430633a90c0a2ff19e4391517d80ae02128bdc57f22f312c42b4517785360c3a8bac5e122e7133c8b8c83f10e545561a59054a29319d41e2903ea1af101c86b901ca23b19e42c58722a1ef164439550f38cf2164439150ef895615e486cc4030aa1435e42d882b08c5429e254909d880e154284ac4cf10762162010c02101d9423e05880eca10f1f5c149507d896e15a282ec3ad0bc1415e3338720a09f08d418750378d361cd2814c8291086142a242c64d0909037645188590aa5036606c80dd0e921d4a3f6c4030fd9404e36e91549dab1c1c84e48d3856a435a22ec69508b9231638890f2911b100444648b98e0e41f245ac71320ad22ce385905c915f1c1482748ab8b9a423a454c35921dd18a638890128c4f18a431345eb8ba617aa453c6ef21b122963859036913f1c4476a489d8e1640a244dc0312239225e3839148912b1c2c87b48918d124252442c67d214d21de1ab90868fdb1c243f6430b8e160c2a2f0c5cb0bc1030e01480c28bf717342fd41eb805607aa0f6c02b03d907a601581e8876300b41d843af805a0eba1d9c02d076501ae013806a80cf009c0334069804e01a2036c02700d9039601880e481c700c407140e180620382063c029018d01f6017807c80ff00bc03f420b8066082a106c033041908260198208842300cc10840cb8052032a1dac02d0769083e019820e819300a406440c5805203121e8c03507a10f4e01a83d2879f00d41e743d7806a0f5a1eac03507a917f62e685fc90db22e44364803918a200a3b3c8c50ecd074646281d090d3231443b474f912e1d3a406c89710191ece44b87b28ee3225c3b8477d912e1df241ac8971069206644b88188e9b22ac3a6481791562212405c8ab10151eee45587ba8f0f22ac3c348019156205a3f4c8010fd11f7e40087de8f8f20043e347a190021e821cdc8690735211e4348846907f21a441f482590d220923cfc8690f3d222644e889090df227444d47db915e1f6a41dc8af10752046457886e8fff1ffc40848878ffe2222429c7ff10a520de3ff8836903b1ffc40e486790ce221a3fec8670ff91f5e43387d68f7b219c3de47b590ce1ed2449c86711a51d2e45a874a901322d440447f7916a1fda3a4c8b30e91218e45988628f6f22cc3db46bf91521afa447c8a70d7d201645286be9007227c35f463d912a18f23d6c8930c791da6447863c873720141cd476790060e6a0e8c7ad03a1010e3b480428ec31d9c021475f8ec2010a3a9c75f0085005e3a980168e9f1d3c00b47518ea2005a3a6c74d002d1d2e3a58016a2df0eb433486db086e018c13781dd0bc91fd63fa8801119e1cc242bc5a106c2041418486bd0e0e0c2c31d86b70c6a1cc446388b910ae1562183c70b060d0c3e385830e86131c2c184430d8e160c32390c7050e411cc638387308aab1c242aa45598e1215622a8c7090aa1154e38485528aaf1c242ab45e38b96178a2f2c5cb0bc93fb62eb8feca17b19f485e50418e264102325c2ad0c9542e638690b8a1331c4484c41118e220442836c71320d91ce638787388e6f1c3c39b47358e1e1cd239dc70f0e7515b6388856c8ad71c442b5431d8e260c722b8c7110ae115a638885688adf1c442b745858b0a1caa393c70d0e4d076e2ec81da874f175c1d346078baa181a2f6c5d30bd917c62e985f08c0b175430246038baa180a300c5d50c010c563898314862f1c4c18b43198e260c6218dc713063517be2e985ee8be7174c2f947298e1a1ca2392c70d0e491c8e3868722958f1c145634b8f8e0a2e3a868c71121a1437638890dc8e931d2400b405ba27a0a0a02cc08300b2016c32d516d8d461a9c7c8516b8d9602ec8b351698ca6090411f86cb097312e425d8024a2cf194c8b3512d81fe)) (q (ReplayFast.packedGroup 6 0xc5c099924d852a0e52925c759119a2e9c82992498d262852922c1e70dba178a91cc2991145485631d830e96b3093c5ac46b78d6e1cc2906c32311392d660b0854316b22e94900c2f924552c7619791ee95ef0d5439b424f849e0b5c2a1857302c2037445f9201163a16e4567810515ee154c2c5920c963b15cc2c78b1ca4030b5c0b0854301ba1c2442f90e724020d6414f810510ee0c24452831f046225f433d8724a4030b5c0b0854301ba2b3c45fc36f06660a4e9008724849f22fc90a816115321c3c2a1837321d61cdc31f86810c921a6c91c9245020a0a4c12784af0b850a4e2b98af70aaa162c2038b34849f216c42f87a121ce093c14986caa48b43a4570523995320dcc39b869b0d0218fc87588bf242a15cc58e885b10be1e848738acf049e24161a5872492071b8c4514345868a1c92149c105052e1c94905831f06920c34118897c849f20ac3e68709120a240c5148bbf166a0d7411a85cd080e01ec149901b1112093c13f520b86ba08d445248bfa42a2a6445f83730e6e1a6c324870f0a8605842e184af0d9615cc14b858d159e041450a8af706ba08d442f90e711490a4e1ae8292917f485445f47d7812a01b2149c235020a1a5403d920b0316484c0c78283013a088414980f90fad48c6082830c917f2a641b987370d3615cc58e8759117e217c87382f5248a2b3c082922d0e4218b4186901b05360d744ed522d864629a258ecb1d020a2afc8538ab8a43f0414556521983ce0b0290aca9907970de415683cb0e6d268e33689a2a42312a42a95207875a17928f0c1f505a92bde57b85550b7248628cfc3372459435e153916920d9421e203869508cd2ef610082070c0e2e6a58ec5530aaa12a42038b1c96e30a7c1ac923896b30a045d24a27840e436a3f4c7e90d7d1d6e03d840105061d6c31e4281970225a41408a27246a2a642b98367159e0a7c082920715bf0c8c539c2fb14d1289e513828101ba163491a833105f61c1454c8b0314d20a6436c8a7316ca12ac91b90ee94e71c4c257853b0a4603b405882b514a345a418d4a27850248d41408a9905f61c142b98a69233e2d3a140c28112d1239634c91e091c718dc2a8432d8db219bc9184281974e037454c832d11c6239414049eb8cda2c0a140c28108bb0d5439c4281a3b615cc39a90370d020a04513921b0e0a163450a8b9b16522b3c5818235040e0414336845d061d23968ed90370e0a15cc54c92152332493442c885f1086439c52884ab14e5238e06e875186de1ce21e5c64f063a04fc18a432d81ba0bec19642a1809e0092140ca270e0a2d6414084a9163a280c55f8407020a487a140c705242223944718adf157e27ac55c8207080e429c03d885b10b2435c3e6882b10fa48bc141828108ce1fac15082a3046e08b404f83cb0452421c3a84a278de21b9c5de432d865a476c2b98a9924922dc4925924f0e0a15cc928885f21ce2b3c082887724221b3451352518ae615442a98403020a1634556524da49a493e2558b64a49b15cc2a8858d2431492e3828b59241a4844567432d86de0cb439d864f20d94926387857315321cd4324873906de485492484af0a461b2c05980eca4932a642b985392429491e345922f1192414a922c6d90dae296a921d053247e1a4c4fd524185321b64917523f8d22414a91ec66d0e4148ee06f852d0a19486e14f921a94e72b0c503810510ed29463828a730db22942539cb7124222ae4561923b15bd2986336918294a32dc45288a6114e648ee06f83cd0a1d2dc637886f316e103764b480dd174948e642f875921ce2334452863520a5217608288a90aa618d442e519f89521bb414c86df246e467c2a840dd81ba2e0280ec1f50bd9037606e85c5171e2e9c91a8a99203a46645a7501d8dda1b5c25482fb14d20a6491b901d233f18cc31b919f20a548de37688590eb2228c466862f20a5268e33789a2a46b1cf45d152338de2081c3f590e5a1ca0b7a918c3270e4148be2e686f1114548b61538316a4572e8c914c73d174d489e06984eca447090418c52218c12180a57bc5550aa6100c2558af6a433101c2018aeaa42f08c419290e2a42701ec34a827ea423041414f9216a37331448dc4b598d9a1b5c5ac40dd81ba25a2864d0c9038103765c0921921d615cc54c80dd0b1a484450a81050e1208d443b88a9174a2c0c5cd87f10d7219b4201868f1111484650a8acf06c643ac198922517362ca439b820700f6193c18c831522fa407c6ef40dda43243ac2b98a99242648445149211020a0a7c3848a0314421b5c25485cd0de20372909d219174a2854384857315320d8c910833124254886875857324422b3c5a78b9b17461b5c3719223244b1a6c39b5223a1d62e6c2e684a90e122ca4853873710b2193c45182970629488638490eb0ae62a6439b864f0d3648848ef831514d20a5c5a78b9b16521b7c25490a70b9a1bc48ce52218e122afc56f8ab90dae12a485385cd0de22164451829905f6291290ccb8106de2b1c2b98a99243216345678a1516060414201921f90ee48768768554a4370a64522521986de15cc90a8a98a42f22a42a98639233948565678a15242348445a75213863e0d0c1a39213053e04149035213957e29144cc86d709520a643378721116e215480e90a70c6e2ae440185b90de62b0a908c235095222a2907c65904d9) (q (ReplayFast.packedGroup 6 0x27c0488c0a96df174c2ea8b7716e62dba9c6c2bf14b14e2e1138223192d4e2604a809d17cd4e1e3b1875f0ede4aa63c292a8a70b139c22083c6a7070b4c9ac4caf995e33541108cc2995f08a41118caea7031e54071537f985a140c60c5371812a01249b8537d814a44b29bdc8890fe20c329bccd210d4a33429bbc54518a94dd607191310a614dce04a804902c64dc6033936f8eda070a9b6c78f01c14dae21484c715dd4da69b38b910c262e6a9b3c60d0c222e4a9b2d0470fb14d8e2ef8c84a6c303e4071535f806a00c46254b418ba617545a0860d167d4d762668a58a6b718ec2ab53598ba617640fd51758cd20eb48ba5357990a132c645535588e64a52433c8670ec14d4e69286a719a943fe1fd90fea6a30fbc381534f8b4625529a6c5a9163d4466396911b22314d2e68c8d2d0a06315a9a4c0ab268f014484d534590be439c1845343970616dc4b5534182420474012533f8d3616fc39d533d8b322b023b2c7650a614cee0eb82b6a67319dc81f53378a3203c299ac80d109d4cce20b84888a3b1474365533183a607da7bbc27b1eed4cbe159823f06294cb610a8606a65719d41dd85f2a5f319f41374f9f8d9e4be27b2cd751eca092c7cf50178246161c80b50a18d924282314c659047e0904314532989561562983c3ad260d4c9e2088568a64b06ac2e3532386721c92990c4af0d952986877857914c1229e2e688a6a02b1b242ad8565202a0c7283fd07f0aad4c7e3508460a63b0dbc39b50fd844e43f298dc5af0e7542862b8841d21414c661f38520a62f159480b51238ec6448a98ac67704d94c4e199924aa53708e411e929a851f025c147806722021f4a988c2ad06294c3e4448804a61b1a14829530ba26e216a984d039086d4c1e2f084312073209443947e387ee40e2358c29910051aae35886ab0fc54c161e688aaa6071c3c152c2a50d954c061188306a5ff074c10a51e38d924b748f1831aa5fb16341e2914925f70ff427852f98c26178297bc4b10b0647f297ac60b0bc14bce25b91eca03b19dc80e50d78e26435a978d1af0c0d4bbe077837d01e14bb64da89bd0aee2712104c27b04114bae07892e9816a02cc36552e7879e4b9640e8780a5c7006c970c19701054b7e28c80ee889f18fc3268448888f113c3228446a5bb0acc11f831aa5b70e6406292bf075d082e2fc820aa5b319dc2f652d785de0bf296ac78f01c24b4e0b08082a5a34a7c3af52cf8c8e196422552cd808200fc4268530a5970b4c06a448b903a1e5a242c48509154b2634b873aa1fb00cc01581cf21fa082c3db8752a58f0ebc3ff8774a58b135436552c3a57e03128bdc41122f54b0631f864d08954afe3ff878c96e7182c5b950fd8056182c87e52bd8c8a196413452bb8cf61ca295cc0ff0146140c07244d789ae1b2a95bc287122d4ad60278086a5670aa415782fca56302dc36552af88de021a956c0a301894aae0ea81faa553030c953c00b00cd4a9617e87b585d21b2a3b9c7b50ee54a8e05280c4a5431e4494fc78501894a7610687b70f5d4a660239298a4e3030c93880e2a5370aac012529980fe1de48808068a52f0124033810d0f321daa94ac04f01094a4e20b85b50ae14a46069928f83f20b52946c04f00e94a2e5a6857716fd4a2625b8522a50f42bc27652858b322df2941d04b11394a0637386e5152149fe379829f115d49f605380e0a4f702440478f18a4f3013403f5277813a024c6e04e33805200b40158e32a48f345465e85f91a61490e17680f28c371d84433861aa40312e429151cb846a09fa0f4c1cf03d12ef612f81f8849f30dc15f8cac81bb093c2c48ba50b062d3c36b870501ba2e9c2af833105022a6450a86ed24de2324463923510862ef45b284a705f629a414c88a1248e172c5cd850b17252ef612780dd174e157c198828115321bb450a926f1192444c465882b104644dc2c48ba50ae6161c5818583169e0d9c91a86930b5a0bec594920114d2100403d823b232a0a6423383c905be081c5de8b9b0c7e472c8b78b9293731c4c4dc5201974a29a44e0832d116e230c9219201153149d634c92738426181a938c7850f2149be1b4926d8d261cc206ec0dd0b12093a935c1771b8949a63ed82c2a4cf0ce415387250c8e0c6a932c299245d093e1278b80a487490c5d3523d86660a021e5c6d724790a06156836b062d0376127816107960374140855f24c70dbc198926081bb16bc06e4281971a170c140869b16e148ee253923aa3031b5c8c052618632497e3278736a4bb19a4903525b8ee21e2292cc403086d495e5348b9303ce270292ac0b101dd493e14c82e0a43f08b4909501b81be0b825b8c3790e6d2d6611a901a93730ab4365485d8a56474a127c24f16b2163c42e43498cf60d24392485d937215cc42e8591169e12a43f6921f0aa521764dc857310be439c5d3885d14d22b3c14d920b1429217642e8abf16e20bd454c485d89520bd454c885d159d22e634988b8a4970ab41b583149373492c2c7924f15320ccc82a857324aa1bb42c8925720a6231c39283330e12191c32e867b24b21ae42548af11372100c810822d1405496638485530aa2040c31b840306362bc458682970db6228292bc6330d2615442548a02a4ab2d6c3f68591162d494e0ee85e2a4a31a641f38600a497493c9258a98a49f0ccc156836b163a) (ReplayFast.packedGroup 6 0x42342ab54ad8c162f1a8d3c64f0ca619648d34bb38c222ecaa55c4a90aad0e961d284c0a187430c32c856ca95352841fb81f70bd9529e84f844aa94b1c2425488a0a94717b41fb85f2a06b07cc81a54a183ee17caa4fc87d0bfd0dde15683770639527611a829f2937081ca4cc2df04fa525e3e687e4a92b02a40775493853e0414255904b2411524636482ab214615c2a47d48d268215ac2b684bf083a0092a46c4bd083615a2a45c41100e6522633e844ca90f07bc0ed5485854e4652a41c41b083a4d0401280cd02b1455e103915728ed520611a868f26f71c2c9bd547f845a457aa3ecb710c9e0de2a3dc60d0fd551e60fd92f8a31b100c2bc918ca8e30c84a3850df8cf6437a2f1c65f0c16178ca3b50e58de2081c87294778c161faa8dfc82b0f9a1a2403d921305061a9c10091bf08c94c0614d8321260151d63f794738fb60b02a38c29b04620c1c3f787db24331b7490c475b8d2a1d6a06cc03101b14f5e2e693d6801303f400453d981f24f62528c71314a13b562e68ed491a71b24469405f8caa017a881c17122054fae07c93ea8a6703fc299406b843e01aa3b0c2230ec1001601a8004a75b03f49d651918dca464291bc707246d45a63899168911b198c446532b869a4caa8f8c6d723e1441e0539106a563088c95854138126504a99ed33d15894c5e2ad9316a4771bcc91d48578b42215a84ac6db212941de0149076a8d30a7ca34546f8d2e4cb2a0ac09328294f1e04993c6a797024c9e5546d8ba60a920f4c0fb03d14e6610f9398a6e703e49b9545f81fa031294cc08d2531082e111820a81bb165406e52358e7e48d23b3c5cf0ecd07462e881d08737173c1cd544188e6517a943c3512881034606892869f3f197c7cf53a18c824e829d8c1a92761229e34688a6a4f7024c93d5277813e49da4d1c661134548fe2d4923e913703dc44d48778e1621daa35c37d267d51a6118835b060d017e05c805f02550de61bc9310a88f0aaca2350f1a13e43c408d831a86a719745a78665136a198c577866116a616441a9512b81fe44aa995c1f5110a4cac11e8239004a0aac06682d4a8cf10442c3856ca1db43b41865465a08a1cc2a31c1d3042d21862de92c88afb22843f082de893f027c353857d093e20d443054618342466aa2fc1af0111517610a801f01e1516e81f81f8a8b311cca2bc1a922f917a62f481faa8ab13ec29a545382e60702a28c76d0391513e3c293eca89b05949d4544b8c7e193c134544980be017432d44df89be1b2aa23c2a90049511633684030af210c28f5c71323d5510e31d8635105621f423086a10bf551062c88728a87f047c08d909aa3e315ec8f8543d880210c2881c08f220550ee1a590b884ff1a2413f54398b9a1a0c445543792aa16f458f54358ce61ca2a19c56d0ade12dc2e454318e822e92a17c0df153950b6156836b163950aea1580ef097e15a297ac65f25e950ae28d87730add50a625b85af0ad1509e3cf88cca84b0f3430688aaa84716dc39c52a181464a829f4c39908a64fa2956c0f72559508628d86caa83f0bb4076541da18e213c29a4b3f8bbe2cfaa0dc8670c2d50662169417808e505a817c675205d4ac613d92b0a82f0234034425b84b6196a9b7d36f00d1505602693c6a82705f49e354118dfa14da9aac1af26a94ac62fc820e84e305840e1426784ce191c13840b981724ac2943c019003e4a1a072c0e5281f122c1e95335a66a14c2a06c70105f9502e1e993c1076550260fb933903f54a7e350849ea26744cc0e445338a664a7c42554078186501683a81c0a80702642158068a803012403453ff81fa05bc9f553fd8b724efa883c0f902c6441c07153fb8b064fe6258856ea71711cc04452a181ee4a849c553f78b8648942e253f5832249529f9c04727e3023403f53efa5d203ba9f6c7a503914fae05193aca7d314241e753e7815206b407742e585ca1b2a9f2c4b10ad54f8e3da80f0a7c300d43b153df83aa0ada9eec2c90d954f360d293cca553440495453db885e01a29ecc03102c643229ebc8a110f217fa8d6c035073246b29eac2c903f54f4e57f8b7d0af22e5a9e8c0d505961b2a9e7c6990c05015607e92a280a7014c02a865aa79b145c92a4009805207243d287a70f0a1d8c00480c4a797116c0b9807e8afb1c7c2be53c984f601f29e3c45700fd4b4601492d0a78b00a407f92d0a7870e642fc83d088eb069c8cd446988d211d432d53c1901220529dfc69b0e754486242840d09064e44960511f8b7240da1cfc39f078d445e88f9121222d447e88f91168ee7069492a41e98a06038a035c06b0ee607a2884c1c3221214c29dec51701dd1d8601985f90ec24eee3de820ca773007c06a53b781f2029c0b1910701c1458607f84c92257031489585308a37146c05ac0b501dd11ee23d9160a76b0fa400e8086a767087c0e781eca76311f48be53af895e14ec27640059032431c00283cea75b070c83a80c4a757085c00d8086a753013403e53a7984217e4616486d8a0631622f1c5e310da21e29d2c05721354e8632993a0a747023c60553a1a6b209ba9cfcc1d01fe322a9cec81307a14e6e07b938b8146038258ac60b162944ee9c5913b19594e6615f81e8a72f040407e8c30a72b1b1436385d50bb2086484d82ef01754e4e1778218a723013c041538f812a2dde024806696e7)))) (q (q (ReplayFast.packedGroup 6 0x57b63a186f506e648aaa9dc85b2323101ca9d4ff79fee1d0c37a9190aba3271c1938a6ea32348ac3e8c7370fa22b3a7fbc7430dea57447fb922b21d651ac8c88b809fef1bd426195d10a821cf4af48b8712de2dac2e2852d0b363fdcaf5c35d143557a639b87390d36170aae8c7430dea5744ac0922aaba31d0c4b495d106ba2852ae8c73d0e86285417f86d12bce483419187f321ce1d6446095d1170e15dc08287210c5652aaae8c73927fa2e042ca95d0abcf0bd453455e58e9e1ea2af1c64f04d94c9e2c39326abc30eec1d355bd824210742b85083a1060fbcade55138b9a544aaefc3472b21559e1989566abbb16644b055db82460cc414055d98c262e42aebc4112851575683d8154a917161ca4555d386ba01ec701519196522d945cd84070b2e0f348c855d1a296550c55a810512a9573e56386d1170a2b4c536896d165a2e7c254829b2a4e5736481885896b3041482c8b58ab97197c44455c9a08e48c2ae3c15902be014409555c5a8920552a40c4070b9a5202ae1c23106ba0a1c9094b5986ba2d62ae0cb07165a12445d255b7ab6e292aadfc123232956f625b80eb0b62148aa86c2af2a1956eeadd931aa90b048ca4255b3823256caaddc1192b710d3e33d834f0e4956e632695aeab6f29a42488a4eab6b105c2da856cab6716c408850f5823243d2ad8c5d70bb24d0486e55af896e16bc2b855ada8521934abd55ab80f62cb2ad4c711096e0a9258fc491163d569e2d993beab4b0f9c34c932ca9d70f9c99647c98b9a1a3c10387c8a2df208c89b85cb0cd253ac8b755a38b4e2d7aad0c5cb0cd25314903536f81f24dbaacfc951075a25922ffc2070bfd4d3e2ce90a691c7429447150b1867e42c231cc70b205618e29a6d34d0b4e4d3a9a6d34d12c156663499598ab3b25ec50881e70cd61792acbd5972b3a16a42d08b20ab3b2e1c2cf8b2eab3706f40dc8057010d566634889f6ab2f25bc4b1859d12a95656a4381d329c5149e1f88526ab274ad40db559180e6056aac7c5cd080e544aac6c29b1465562e091919eaae716dcab955898b5e1ce2ac3c5b3206d56161be9422ab0716548ed55818b7a1ce2abfca6d24722a72abec1170b854a1e33c9286aaf716bc39a557986fa1cda31cc639114155de2db95758232519aa1bd43712aa16e44b0543782c216fca1b557386fa1ceaab8c3ad159555be08294c6aa2316f4a8842d985b2228aa5ad4b526591ac637386b0aadb1a5c300555d880615d425485cb0cd20eb4aae8768aad70414a5f55698b2a1542a5cd4b92945559e08b8316aacb1b441d691732a0d558e1bd9040a12b12a484a5561955615d4562555f8822112aaaec83b099d556e4118430aab3173434684071111240e2e68902aaaf1e1c4194afd8af615dc57e5555a922554e32886caaa730a7c36b9538a3270a9c8b49192a9230aa4a4855518d321802aa7d4470d95553636b87052a97129ca7a46398c721aec1835549882e15b2a9cc4a72a71551e3a4876aaa8b035c10082f2aa8715dc90854ab8aee52aaaa0c3eb090554fe0b1936ea3270a9c8c9501b8de6406a4e4c9c90c16272aa90c3ad2a4154f62008888aa771a5444455398de622baa9bc5772a6b167c85355338206155aa98c207112120c641884988bfb1a0c30886e30bf917be33b85eeaa5f01fc886d10d03854dbe024809526dd54b6052940781fa501aa95c029005a134aa94c5ab10c620baa93c10529a953d62e694f4aa4b1734377930ea87b1244a1e5171a2e21792a91c663080612a42e586db075a5474846888b107a040c40f952189a64964a8fc0bd00c60552a8ec3ad0db6172c20185750cc644dc411888920ba1a7c218551b89963d12967c073259e42ea81cd03924b1546641f888eaa2f17343468888aa2b12dc36555138d1a222a92cc57524b1544607581b8aa1f008c1dd94a0aa1b0ac4012550b8c760c2aa78c6d129e1542631d830caa0f0eb47cf55018aea5402a82c09d220d4c261d693091f3d540e36883ad1f3e45c426955018cbe12a43688403075a52fc7cf810310e6209441f843709a6018ca7fc0bd02b943b687694c6a9fb4a340ab54fb8fde155ca7cc637114553de254810529ce531aa7ac6ef114553ce4088768a9e3173437194a4a90f0aa4a4354ef89521a2411a870b0cc6531c84686b30d76539aa76c6970c0553ae1158888a9d302ac06a54e78e16216442f88a321ce18e418754c78aea531aa72c70b020a42362ba840321193d2e7a58dd3030a3a1aa43c239290d538e322865904dd538694a815aa9bf01c4041501da3f20fdc80e54dd817204aaa61c575298548e63739238a11b4234a6354db8ce22222a6ccdc31cf2061479554d78162507a6e7cdcf1d0606147a351e7a3ce3aa40b98d9aa3cf05bc0b58dfa866b0cd48f354d58952167c2038558a9a705bca68c1731b312f0e6f8941f02d63a7a314c62921420c6a221c613178510ee21d84430cb5533e3f082e0a99b173437882070af9530e36d83ad2986531e25494c6a9970a648ce54c9a26e208c8b754c78806155aa5fc575297d5316401886aa9874c2c2f254c18c7e193422254bf8db6197c30984a9075a100c2f0930b0aad52f630e8602a97737e4794816b1d4d40d633a903f206a17b2a5cc1f300493c760b18f1ca96f0fac2f854b587ca0092a59c299294952c63268570a95f) (ReplayFast.packedGroup 6 0x43ac3938b7f0b222be4a83886b10d251ec50655fd8696468c5c055018b0a57ec3a087a906961ea482a86d111621b84afc8b812a0225a4254835b053e1c2c5c985cb294a228c3f088c70fde0b8406b835b0396285434988770e62040c2ca81b8abf71d0454c55f9a34a1ea2afbc3eb1fcd461e5c98b03230e2e6aafac2070fde57ce88982de96bf12a42538b5eabdb4c044cf54b3820a2c82458c7a90b0a1b4453f86e7250e43ac5668acf0c2252cc560852d13d21fac43e88b10dfd52ce8758acd0b9a1cb4ac48ac50e6e27a431f87eb068a21e4a59923cab3b29fc1b289e8a50f4a1c56a4d018ae656ca3d4cd012b3a55aa0e3c74f0f5207160e2803d038d56762c2952706ae28641ab955d8e862852a4fc35714354c1697480f4908b527c42252818dce081c16f4d01aad655749408d0126094a066808ff69fd3081c03d8dde9a03567438585850da243acac48d011fd22a745cf8b692502129c45095ec9fd31bd426195890a8243ac680870b0da2548c373874317362d94253852d100621ac41c8fe913820d1c7e083230e3e29a47fa84cf0b0e0ea458191f9230e2e4a7f4c70b04620c947f455238b0a548aaf7c2351c05579e103875aab3b161414f8a9d0b0a0a7ca91555daaba567456395e7170a57bc98255f18c5e1cc2af7d0eb173e53c4af6c879174a18443f58a18abcf1d0c39e8ba70dce1b448758b8109522e6c2e6857d040e2852680c6f5098615042e68d010a5a2d8aaced55d053e55ae5698743159d55762c29527953a548e3a18a98a6b74d6c187551f867e045c18c54db8e1608c420094daa30f1b448c355018b4250d2a79c2070bf950d61ac829f0e1612a408293230ab218de31d8637209622929b2c6b1116d4c8e1ac829f020a539a2fdc6110bf54a1e3a08acea47b290445f8a6e86730ce48368647264545be1ae889ca27f197c1439245208b44fc8af487185360b1a3e8c871058d1cae14d823103ce0c349b282c68b0b16143a0872b0b0a1b8438387d10da245bc25492870b96176ca1a85730b22579c82283ad0cd253cc56750b18b4246149375045955648f4858810313e225442d0926f208a154aa79d313247a50b41158103298e423442d8693226e5672a1ac7d10e560d2c8678acea50f0d2c943859120aa2b2c57f923d2162040c5088965298e16843ac88cd24dd4a1ea1a8b92a2df1cac5c095db159d3e7e19f91a28e5716143a094f31f3e12a43e8834b0b0a1b8438386d12a0215cc2c882f5250e2e4c2e58b0314d21cac201829b1382201433d924922dd540e33484030b961c1c3688693046a557444586fd10d64172a80d4f31f3e12a43e8834b0b0a1b44a1a8b9305ea29a439592bb13811cae190872aa9e746943e8542586a21ca2984c6650cc6267a943d1550fa1420e45188590aa13e7e2c288ab8e822e023efc7070b9a1a2c987472b85361b8438385cb03ce1afc3ef82c08b0b1f44368834b11561cac0e58ba71f3e162408c9083286a16140ac8b6b17322c2405e84a70a5a541c1d68873107e13427cfc8ab170e1f4439581cb174e0d2c7cf85730b222c248bf91e9a0aa2e628bfc663080612a4a5f95032612040ca8f4f9f91561f445d3834b286a2e647cf950116113e7e8bf87d09a5743dc584472b915625bc3e8834b0dea130c3958ad5055a50b4aed923d2626271c5c38a1b020608ac323870922d21ca45d3854116d617142c886650d1214b42cd8b091a564232395c8ab0fa20d2c368870b174e3e7c2c494351732172c8f48b6b094e1b9417a8a6f0536200c43595070e562c228f4c8ab0fa22e9c1a58f9f0b1250d45cc865f0b961c2c8198b2f0d0e286c11a858516121004a799506a36f411c4354f9f915625bc5c381050fa22e9c1a586d1236e286c1ae94ef16124a1c2c8840d0cf229bca1a829b1732482c309865f0fe244dc9228f9f138e0ea48f451b792de2e1c597952710be439c50d920b05ea0a6c53748ab8fa20d2c1b988bf0e6e1ce487590550e4e18fc340869b0b2a15cc2c48591068a55ac38595ed0396560445584a92bde57c411a95230a5a50948db86630fda2e44592885b0b9a4642a12cae915fe5094580552396c2548c57a55f1942227c48db8a04abdf2e4c58191b716c922ae5c08b7f16422d7c1e68611094e14b445555ed8e6e1a6c34090eb29ca1ce2ab5cacf158a2b2c55a8aab095242749859506a9cb1bd431285950e1657b425494e52ad608d4af7895512ca254484e951d10b557be254870b0da204141ae855329de21645258b010536240aab5c92b142255ac4f854e5942a2e6c5c98b0312d208d42e6866929c957b62518b8116fe2c845068af912c618441ae84911fe543d62db90f4ab9f1624a7cc3510e4d4c6e082870b2416539c3f794f90ab1413698d864d28511f463e8904d260b50c45d6504d8fa20dcc39b873921d62e94340869b0b2a2e7c3088b2d209a56245b484a70a5a4c12826c7d1209a2b4c9dac33128f941363e883730e6e1a6c8758b9f174a184439c82f505fe2e142548709173e1b8c2e68b2d0da229b4ae7829b0b7a22845b48879114d1f46af687d09fef1d0c9144e038d2a100444547d19fee1d0c39e8e030fa2576c56a4e039fee1d0c70192289fd334048264e038dea130cac295892b0e43ac50a89690a822d945948b9b06ba14b41e6807b1fd24ed47014ff79fee)) (q (ReplayFast.packedGroup 6 0x499e2e58669247b1c2c349823511111b3e367829f03ce4c0419094748b7716ec98c523b8b42259290fc70b04621994444452d8a5a22c290bc3f509dd46168c28730a3d30ea4277452d8e8250ec2968b4ea387160cad951b9a1ce233c3f987590956166439886330ab145fe39e8b52a19f536c3f850b787ce14a2701c6910b3a1cc23aec6910b461cc21efc3df0a4109563ae82549a5721f43f546d1850e487a209c0710826112a2c2c23b26290ce619c834b1a550ce62c2852d06720d543688d2b219e2a4c87b8a83216e2a7c45f837514fe27844a181051c05433e8d18d2aa16f161429695fa9c0753bc54c4d2b8b0a14b4a934c8dab7255ea5afc2352b4128462ea951492070a7c187452d867214b41b78331120628448f483390a5a0dbc50889031f3e2e1c5d390b7161212a438482ff0da2172ca8394bf10d6040c358926724792846296833906da1b9c5088b5f191a1d0458190b112d132363a08a1496bf240c85b852c9423240c867852c920714b419c836f230d22ae39f8b80911f18444b3452d8dce0ce41aa86d1111e0d2c82a90f70a5a0a7c455890306ea55fc5088aff29ee2592508c4a90e161b442e58803114621ac3f7950713e2482c4a84903915612a4296888f069643dc82a86e706720d5436887270ae6314448181cb14222d7c5cc874117252d7e69587412a062c0a481d1c312dd22ae296829f0e16223c1a590f720aa1b9c36888ab12062df457c8b81141a172c3349507046a21ac4018e032a462d7a455c88f06961c9c2c488ab170d14b6447834b21ee41545658aab12062b14ab084a9159e1d04a83917f2aca2b5443581cb0a5a21544a58ac12a6a447c55a4903a34a223e19c888f2ad6461c1ba8c8d053e12a438486e70da228644b6920b286a1fbc2ca890323b62e7a646c33906ea12a437383550da215dc3a1896918a30a7c3848105264653ec9ad41c78b9e17440e38c8c981b1e8c0e2488f8dce0ce41aa86d10dea130cab5870b053e461c1ba8c51111e2e1450c896d160e08d48dc854116d2129c2969587165a01ec2d2923b108222840448c0ca37316bc88f91db165a2e945cf866324d1223ea3d874306720dd414f870b0dce0d5436891b9242e27045818b650af6129c2969539064629a480e8b930b960eb4447883f23e14a0619189d8a42f0a7c19c83550da219bc1928231060e56843f7857b2226210c4f8895115ea4a0491d9583160146e63a1870b0b5e447c8ed94e5160625a45948b9b046a5402628c339230e0dd4ab5829f0e161b9c2c286d10dea130c90b8b85143225b42088587285215045b484a70a5a037c62891ed28ce12fc2ca80f5237248ea90bd21728f5548e88f8b20a42f1d0c19c918706ea55ac38586e70b0a1b4437a84c30822161ca14854129ca548c4b48b651382485c06f84a70a5a1fbc628884328ce165491d55a1a1c20c1aac8c325242e43868708720aaff25a4a7b8b02aabb166ca1a52bb868e162495d55438af62bd2a91c6f5098610442c394290a8219f437383390b0a1b4450a896916ca129c29680df18a2519c39988c4a0db08d44bd4c51853e040c85a887718a2412a37fc5872b210ce62c286ff067241b454e88bf2bf62a7a836d52306731bfc19886ff20da0ce445f95432aba2e142548709163a0a5c37386d1208225b48758b9f1432173410383630af9550e19c87390dfe41b4821811f20821c14aae8339163a040c15a8297265e22fc36885952afe1d0ca3d8b9b09525734aa1558d87e61132abfc5850d2e51bcabf85c307c60092abfc5852969557637f906d0246410aa80c66d24d14d961b192698b9a579a836c6ff067222fc2c286d1098641b4a809269222e51ec93190eb0e721c242548103022e16542a9936510b22e7c2e6957ea4d341b437f955d265e49a2aaed50120da1bfc19c88bf0da251eca72926321d61ce408b9365138a2e5c5d28a6d173e079c2f1536589521c2436887430aee29a44e0896901ba4d92a80c6ff067253c60919262a0db1bfc836864f0e6e0ce2a72d55d143151ee5c2874317010ce619c86ff230e0ccc5d390f7161251ec86f8318a8f70ce437f91870666040c0918b87297e47a286fc6470e490ce638386ff230e0ccc37386d1067251ec254874121be415485b8a691726495c58182992b4128464f88a1522fe2842a3dc6ff230e433e1998741219e16245c043398dfe0ce48c35365864e0cb46759364a8630f841d352698cea52a28e1c74112d1461e4588ff7175922c639e9430915b49a445d47a986c647fa37fc6ff0b0a1b443d488b12a022a7c8758a970dc657e454984a9115a2a3c2968a99069643cc3939055150615ccab28a94915b560439c8737128627842ca863f06ba4c6c1a2958c8dff1ea48aa86fe90d340fc1f591c28dff22c414f86e72a021b44434947b230e2e645b090eb0a5a2e449b394f1115a1bfa8c3d47b10d212a4458829f0dce540438587a90da2172ca528803115a21ac69590eb21e61b9c36891870c26541c57a852d0dfd34ae254829f0da21c2c37385cb100621ac1a58d2aa8f721a4373950111621b44a3d8b992b021ce44b28595286951ee43484a911620a7c368870b0dce172c401886b0a8654043d4834b1a5643ac9fe87272b021ce439b85730b2218fc340834529c934ae5d395071a5521a6a8087a9069657f4afc8b8716fa) (q (ReplayFast.packedGroup 6 0x25aa1dec3bd09dd15f62be965c8b232e5499782730466270c53581fd064e079c7ae457d82060cfc393833f0e1209cc11989c311f223dc2b985910b16163c2be8b0510b62d4440f867120aa2e5436d83ad2c3e0914a8e88669c6b0ae4139823313862e540fe95fa8afb215446185550aa618cc1d0c6b50e610e5e346909086f343ac5ce434f8b2a1ce2139c27312d60d3c5d58369142d0d3e139896b06aa0d3c1bc8a9b06c6285a1bcc33126210d3e139896b0c9e285c1b18b71153509ce1398bab067b045c9314273aace0ab47ce8a9a84670de45ca823317520cf482a423784e64082119d42d2cb60cec1a78a6b15360a64820896b0db21c141bc8b950cee08ec47c88f706de2c74821932f056a047c091802517062e8c1cb83a1173a407c2e686f10d06285c1b182072cb204f4099813904da35847868e35050a025407e94990afa072411b8233095a5792b2cd04302462e0c1bc8b951f1615e4b1795bb16090e861b7932f0d2e1d541d0946e86f30cec1bc904186da41021bcc96b06f22ea4b2c8f9f17050de61bc965bacb62eaab2cd42d15360de45d586ed2cb22c1450b90b116a25584b2ecba92cb71cfc5d14379acb22c1411d837915360dbc45f83191752040c5d19563024625ac5c184030af259742aa885b21d621f4b2d565d8b2a167c9dfd3bf165559662ed8073069e08eca3c932f21ee5962b2dca1728ee2e721a7c335069e59665d49657a46a0dbc5d5458b8ae648442aa8b510806162c58255158e225452a14c3610b521cc2459ca1711661a54595911f2c4e12ac5b348b3942e08d422e857310561f3435e86b9094a1c2c44483ff0a8e2e0cb1395850ade50a42b48b2b12d6040c5b38595242601ec459850508ca1a9c5d1565185ea29aaac0c59524de285aa32c29f0e0a1afc82590e71756424e183845d88ba594c4b585bf165616dc5c1840706aa56045b3859521d62e743858a17174608d498f86610cbe19945d48b952126270a98fc68d079a17343b4902110f6209c98f88a6a5931b64191829b06aa2c1433692c90e4215cc2bd8b51096215bc32696510e6e2eaa964d2c92ca22eaa964c8bb0e160d5450b835715364b241ae896aa59316dca7d946525922d9c25294f517395956b288bab2aee25acb29c35d142d59461af8a16a0d307cc834564f883a52e2834d0692c9b181cb25c3f10c05540e34b956d2a06180a7e3c3730e71391e72384cd1f8d59163859644ac9318344535647895604142ac47a18f421562b22c59f020a101cb1987f110b6482c35e85588f3b0414203818b0f3a429481585590d7a413a3d0c85f0f42063aa9bc7052a6d57be38595eeac8711140a98448a3571b948d5564186722d52b1fc19322f958f61af8930ac7714b4546563984ae025c12947ab820202743d556378cfa1112b1acff902e2385285bc13d08893e761b28a169f0b3e746fc82771f09091631d824481d342dc1f388e524ea03a420a5545aa8a143ab19c235232158c688f8b2aac5f15dc5a8562d8b362d9aa73d4e70ab15576379955cac571bb43985629823247b2844c4a9075a15d426946b78e0e1a4420088890fe2232c35b830690cf100c2ba84a90cd20eb438385cb2c3e1fb484a885b10b244dc41188891076417421b84310d16134c113809901fe219a81cc3ad20724972422c8450a1d412e383829f20964222a58c36f06e62b4450b94b1153509fe116828704fd589eac38b82aa77037c5b35537aa7654dab12c0df1165588e2cd90eeac4315ec82e91350e4154862549520aae70f8c9965445875a41743509444a8470dd4a1154b1820a21daa32d5730b6e52c24aec10512b9225e2cc9465112d27fe343868913fd2ede308860b176d0916122843690cf219c30c561f8fda4c2c92e561d8b0e40cab0dc69b0905586620b85b30ad1585e274814509d958561b995e8a9bb14ec2e15449a8925372b09d25b2559584602b812aac1f16fc81b560d89624a4e08c9292ac170dd439c560986fa1ce2b03c1d9056d581614c86df1141580e1ba93fcac0312bc29d8522abff16f439a55fd9056119a9cdd06f01a91e4e0e1879327351d860e78760abf7079c7b755f9856a0c72afac33f2171579e82e83ad207157363a7879b021556ee33e823b0676221403983c503e243c422655b9865a0c9c0f39473a8e622eaac8c1232061563e25585972139560e1d480bd09dd4a6e892938ea0eb41d406551e186a242e20fac34d01a647e40fa91e1077a4a6aabfc0a325a155ee20188888eaf1d5c9988602aad71c24ac752078db6481aa87c6752a1d504e02694128ebb1bac3ae4a118e2228428fbc58723ed497636d925caacf0db4ab3505d8db64172922c66b24894f560ea93d483eb19dc1a680d323f207d413791e1077a01bca2351418cd649140f39140aacb1ae49bd55618b1e47caa79c60d176944168a2910529e554f614f95f5228954d611a908b2289549e2bd9538a197029402480fd021a432c8385523896e4c9aa83c66f2b21540e97f94b6aa030dd487551bba37610da497c357125d53ee1ba95ba93bb0d5c4ee54f786ea2182a72d2e901d952fe1ba958098a30d646285145853e4512a3dc119036d49c60519270a86b08d41835215a056429490a5375812a432297ec0d325f94d6e2c193e4a63303ec9ba5215a42a156298ac1cb02320562934c66d2a79) (ReplayFast.packedGroup 6 0x57ba21cc4ab08711abe2bc866d0806150c06d8ad108ba1d6435786ad0db21b5c36a855114d62d445ca859503ea270c118909116ce563c595869b06ea1cea848c5d30e1e036c568870b095e1b2c50b946d05522a6c8a287f12322222459586810d1e53ac5ce443988ba1d6406d8ad12b1e2cac1dc946b24fe2a6a0fac41f0e2a07d42c98438a0ff41fc4b5857908ba1d64b078b2b2b1e52fc5b3507f880611743ac80db15a255bc0828b512ac22ea42bc90358aaa16542cf9037165518ae50b862b1706407ea4583f323ed18ae1a690f717524cac5ca86670b96036c5689645020a2cac206834d21ee2ea4039867d0c562d442c683bf089918aeb2d932b172a199c2e580db15a2285c11a845d0eb218aca458b83095215dc2a995372c6258b2315d32b172a199c2e580db15a2285c11a845d0eb20fac1f991f7170612a42bb8553295654dc2ca83ff2c362caa21cc34d16a21b5c22e883f0eb219b42bd872119d622dc6bb8fc907d63f3c21c80630c56407c5959033170612a4a6384d3020653fa80fc0db15a23e76af78a168c5710e403186d70af6117441f8b67094e47c426984fb0a0602f47ef8ea70ee6057221cc57b0cda117441f882524b210dc5c183ff08022cac8198b6723e213ec2818fdf1d4e16d4a154433887218ac219423381b62b4436c920d0fe221f471a8a9b0f9a08d414d82b9068e08cc1ba896b174609f45ce869723b616548df8b2b223e589c5b386f309564c6a71ac347057238d4b2d4e438dd6560271ac373046535ee1d491f9172a0eb4582867d00e61134aca909e9aef0ea41d691f9172934062d38b2b20662d9a528cd010b6255d48e18119160a2d4484c866d0dae194439088b7208e294453594912a29294608c85b12aea036c56892c9241a285a43fc8bd226e49123f3c32528d11f3e39f8baa88bb036c5688d7b175229441918a6b1a96036c5688a17046a35ec5d49235175611746bb8ba310fe1f9c3e787f304fa2e7487591db06ea25aca588b830b5e406c5b3427d8d121fac10386a304f9294650b8d770fe6036c568943506be29426bdc0db15a235ec1188349138535ee5d18d7b17561a1406d8ad10e160d2c8799055160a2e5433185cb0f5a100c8d18b829af72e8c06d8ad10e160d2c8799055160a2e5433185cb07c6285c11a86890f590f8e201840107c535de06d8ad1053629ac14f8d4b85ea2a6a528c45d1755168e11a8a168b2319a436a85790e410f8eb138b2a87730d5499f42e186ae4514103913d04f90a4e1498232854f16bca91429381b61174568423381b62b4411989c3142e08d45d18a6b0e1643ac5ce85cd0e721cdc34d8b2b054e0a141498ba9241a19843f887cd2322484c9a142a78e6e193c31f8a1701b62b441ca944b04da07741398ba902921c9a139c29b241a0c8c36c9474846729ac06d8ad126021fc43e6832119ae08c43858ba30cca1cdc50b86810d360a1c59591cb29b601ec8c88b0512d655dc5c140db8466270c13980db06624b741408a1715360b845d5836f117e0c5c5d482a70b2229ac1ce832707710b8611989c301b60cc450b8281153609cc34982e1173a081c2d182a707c60c5a2d1c0db06620a0454d8a6b0532285c1708b9d040e1bb413995f30b450f8e6a588cb0f9a0f8a2d1c0db0662285c1408a9b05c22e7410382730466270c3e583e391222e8a170c0db06620a0496e85a314d60a9c18d864f265a0f8c1b6896b01b60cc41408a9b0b4629ac1538a5116ce037c2d38a170d26352c464884322261bb413983c90a1e1af417045a3942e1a4c1f18d4b11961f3489b836d12d608cc4e18d7b172a49143048d77142e09cc11989c30c062e8c34c86d116550f8e6bd872d01b60cc414092dd062e0c6415a82a70c9e0904996802514d61644a5a83e317522d9c59585a31c6a3e7c2e04d7b81b60cc414082331af60c5c153839c9af70cc4b2b905517510e7696e831706320ad4323864f04825284996839d004935de06d833105024b7410a4d61856608fc18e4d4b81b60db41b5896b153648fc8298b2b0b4e16845b390311705036e06d8123170535166fa8f2310cf05ac751457d9d2a05ac6f244ad880e2caa1dccb9d043a47fa06dc4ad160a15f45d588bf17520dbc08d811f06624cbc012909f0772036c433813306de0cc4119924c90cf018c99782730466270c7e1832704a229ac7b691df03f2191c1dd844c87734cbc11985732c5e42bc1dc84ef01a6543c2c840db822e25ac198811b117e2ea41b782730466270c433832714d6036c6be812f29be3ccc70282f502d603b475840db854e046c08f8331265e009408b896b04e608cc09e81391a8a0b5417a81f9153603b41dd90351a9635dc1fe80db225a35ea433cfc3027a35c2256c57d175622fc5d485430466107c2bc811b023e426c256807510cd12b62be8bab06de22fc5d48579066209cc11989c3095a3f0c1938a6b0f93497c8ef44ad8466270c032857d17560dbc2a188bf175215e4198932f0236047c84d8403083e1c240818273026604e42c984c3215e1f247918e4301fa07243d287850196031419684ad20fd1f2611989c30cde09cc1938247049a29ac153930320c6285c54d87c91739219e1b78331265e22fc5d482730466270c6be8d710b260c9c8578a6b054e4c0c8318a17043a2a6c5ce82071ac115f62be85a1022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcca328343188516e60e38b832b0e2cac4b5845d108e285c045807b0b722e7437783cd0a1e36dc0b18dc88b731a5c93943e3838e2e0c25f84bd004a07cc2588b510d9219bc06d8ad1064a08c43858b05297215ec3238ba32a0e46040ed87cf153622dc10983e328722e722d1c4bd097e1914b274591838e2e0c86e80db15a208c44b591ed0ad615bc58284170836107459585c9288e4c0c8318a9b173a438c2e6868d219d162e0e38b830db21b5c36a8a6b16a216445ca4293838e2e0c149858b17521b6436b86d514d62d445ca85830b2312c406983c309dd162e0e391a517050a4e0e38b83052629ac2c595cf1751162eb2d81c71706046406d8ad10b6e5614ac391db15362cac50b8b9d053e1a5437882070b1653ec5b3458b838e2e0c06d8ad10e160f349eb84a5094e15ac2c18b5087731bc4a9e4293838e2e0c08c91a517520a4c5a8858327ca16dcb2d4293838e2e0c08c91a51752036c568832314a22d9c1dc95b505262cac1a389c328462eac21c9655259110e6980902d0eb90ee60e38b8301b62b441918a5116ce0a6c08c85730b0e4b2482895391756561454d4293838e2e0c08c91a51752130c0e582b902b20a4c1a2c4bf01a90a4e0e38b8301b62b441918a5116ce0a6c08c91ed0ad62c1496485b70af641445d541c797460ee45a881c7175211743ac80db15a20a4c4b5956f08710a4e1dc8b51038e2ea422e883f104a1d641498a9b05ea29ac36f8345138619941a590f3039641545828b950aea531c08195208527036c56885a305262eac37680db15a20a7c34283b916a212a40e38ba90e160d2c8799055160a2e5420186630b961b6c98743b9838e50ec5d443798952475a1a7d0f317510a4e0e38ba901b62b4438582930cba19ec339867913862e545d18b050462172c201858b165616445b38379095625aca3583b9069e2a6c90f8769053e1bcc3f888a326021b6c53591e116a11646b18858b838e2ea41498679160a100c3398b950b96036c568867b138608c45d1863f08ba1d6434394db0fe2162c5b395ff12d604142cf85590d7a594c187458b852619740e38ba90ce62e542e58679160a100c06d8ad10e1619ec4e1823117461a1c3b488110c7e11743ac958f0b2e15cc2ba888d16a20f241e68b9d0c0218241fb83fd248a13c40698a6a895b172cae54293838e2ea414989c301b62b4422e8759095a101c595960f206e25ac2ca81050b1647ca256c2931386071c5d4845d0eb2036c56884ad16561abc0e38ba908ba1d64ac7857323e512b688f83792c1e25aa1bccb67095611743ac80db15a20414b168558868b071c1a48ba885270a4c0e38ba901b62b44118834514d60a6c19084ad06f216e459585910fde48c418383b912d516e606d8ad1038e2ea422e87590b721abe5b394bf12d604142cf858b0e4516e60e38ba908ba1d64ac785730e45164606d8ad10e161a6c88f8b670956228c379873706e62a6a256c1c71752100c21cd0f316090de60e38ba908ba1d642e585cd0d722e545ce91a923b615ccab44293838e0a4c5d4434f8d12285a149c34521d229ac36f8b5083eb01c422641c781b62b440e381f514d60a4c4b58a1706ba48d41198baa8527071c0fa83472cb60dd414941c781b62b4438589c3064a596c1a78a9b053e0de40e38b510dae12a48c09507117625ac91784ad1739071e1bc80db15a20d3c54d829f1386596c21c8b050cde0c94118858d038e0c3487388c10e420cb436a8590838f0de406d8ad1069e2a6c14f89c31746596c3378325046223e447b8107020a04244b581cb06ea071c2568b9d0b72101c2a78b2b0b7e0ee47fc45b98d06036c568870b11121fc484944ad86ea11743ac94f7267e40d45b34379869e2a6c4e18ba32cb619bc06d8ad1046212b4082854b0a9225ac1ba837901b62b4414f870b0b9a1a0c3788717261d12b606d8ad1069e2a6c14f89c31746596c3378325046212b481b91db16562e74a408a168b2329ac97e8b94895b036c568829f061a1fbc889845d0eb216542568b2b0b7e16e44b58b6706b2406a256c4070d0e55942ac434f9386596c33780db15a20c94118845d0eb20dcc1a782f514d60a6c2c8830d0fe222cc39c87370b2a1a6c25685588b23270c1a782f514d61b6406d8ad10536596c1b98ba30cde08c438581050a9615244b5946b16561a1c7e385bd16ce43aca928b9c869f596c1b980db15a20c94118845d0eb20d3c081810512d6072ca358b2b2b1e54445b3434f88ba1d6406d8ad1069e0c3435e85570aa6101c2ca93be869f0d3c82c43418d721ab435986bb115d07d60fa907f160a10e4b2d41f588ba1d6406d8ad103ea25ac3158105160a100c2bc84390aaa16845d541f5868211743ac81cb21222cac0fa8b05265601ccb2d8b9510c2199c36a958f0d5e2d9a0fad0911656101c2a180db15a219b421c81f517562e542e58591117a48f450b5091ac1e596a83fc45d0eb2036c568831f064a0c8c4e18a6b2cb64cac039862b172a25ac33386d503961abc5b388612c1e40d6ac78b2a90c315cc8fd962e8d5f0dd406d8ad1142e08d42de93fd10c21cec5958b9d0c9e2e8c305956b110a21ac929443981b62b4421c832520fe270a21cc579080611743ac80db15a210e44b58105206910e62bc866d01b62b443578721116e10e45b3960329ee285c5958b9d0b9a) (ReplayFast.packedGroup 6 0x2e6454f8a6f175a271c14c86dd064e45026bbc5d50ba618926a5c7c704ad340692291b72601305e3288641216530462e985d903f12fde6528bd7085632825e2cbe3085a34225ddcc7d049232025dccbdf19ba10ac6724bb38cce58825d5d12917592ea65ea8c7d049631e25d1cc3917ee05ac62d4b9d98ba31841258bd2972b50fc18d4b8387fa585a5a8c3a909d92b9e64b85df196d2b969b18c7894f705040969166945b52b45dd49d1850e28b24e7c6410e49211e423864105ea273c4828a7a939f2e9c17c8a510baa174c31282f5108e273c1a39359195a174c1a589d0939f17542e982f90c4a2e9c52882f526b232b442386530c82492c67b824f139e1c944e8cbbb03ce27424e7ccf70ca619041a4826904de2b9c1c393491a0a0c0463b4847974e194c2e985d505f20bd43128a51108e273c9258cf706461d0c57249cf974e0be417a88470baa174c3128a5126b232b41a38b5103ce1d0c4e74a758ba6175453a4b51974e174c17c8b5083eb194432081f496cf06bc9de4a7594e2182c53a4b518e862ee2595c29b10052c1661184cb19912b46320814702921ca254dc6c50d8e1b040a2813322d529e60a4844494a3175452849c98ba617544e44a6b826e033c0a6916694a32944309860b178929462e985d517662ee212ec5d30bb209740fc4a17a6f234da508c1e71399270e14d86dd0462079c8af82c1a29a0b024b5cca90bbe343247cc6510d8a174c32085d707e60fd422584eb078d23de6428be318d2025407e929a918b114404448b381624e92456d64101b12186116913e908f1d0c53c482d812a1f3e07e81c08f3f461c5d5475ba30e036235bc33922fd0dde120812706ed1abe19c80d88cf322b4390462b8a761c0a2dcd0091c2a115c8034341882e0d022d1cb650b322e022c8d4bd0cee18748e0458b8c3a540a2c4c4b70e22426c365456d86c249bc816904e8ac7011ca97450d815241ec28b84d927c5123619890168507436ca4b828288bb0a7cb1244099f9239242658fd8880b23243ed829b064248621f1d50b20b50e5e0f7906885c31a3c170434f8962160cb0c43418d361232149c599095646e490a830f118e18d4398423385361b64ad042058dd6169c39841c78dde0e5a0c5c7110ca21074aa741118e22554c2b840db8e2212dc2d795552b5d03660e38b8301b62b44149896b0b2203645d4858923e646a44e18b950cd604440c58b05040a0a6c36e930103ce1fc43f791370fb6481c2f282c716a20ea405e9142840b071c5c180d917521624a7c8a6a831703641a74111863e1c9a06cc1c7170603642c38b050b062d442b9829312d6164406d8ad102222cac1028323031629aa102c66d0dae036c568872106823e7445b418b8cda117441280db15a20c944e18d77287a2e8a088d65b038e589a06cd65b142e0444081829312d616440e38b8308ba1e7cb138b2b00f656b45b385a5031e071c5c196271656036c5688a1708ba1e7c149896b0222040cad68b670b4a062c34a807b04662a6c11a8591040a1fc43e680d90505081606d8ad1241a594206cc695052625ac03d80db15a208d42c8845d105a23dc9098221013614345ce83cd040a119c204840501b108ce06d8ad1046a16440e38b8308ba1e7c43b87f121ce1f3446782331756589c595807b0d2a0a0c1038b9d23b616542d7953b031d08ce0e38b830d2648fc6809052831b1ba43984111852625ac2c881c7170611743cf80db15a20f8c2088417160a2cac1198a6b0222285c20d841d288e0d3433684170e1608d403d808b0ada1d6c1009487291e520c01285950ac606fc06680bb01ae06322b6cc110e3e3002119c1c717060f8c20b8b2b052625ac2c880db15a208cc4e193010fe21f3450b86d1174508ce149896b0b22596c1198a1687c70a4c4b58591038e2e0c22e884701b62b442b6856f0b2a129425884bf096e2d445b383e31386162c54d80f501be1bcc28785a314d60c8cb2d95392b0e15ec5958b05079a19f45ce86971189168e0e38b8309622d4425f862b069a40745828d7b073e15ec75d458baca20f8c4e1829312d6164471a43e3838e2e0c2b784b116a21b5c25b84a50ada0a4c4b58591048604441f18a6b0b162a6a2c8c0db2ca62b422c5cb6701b62b4414d896b038e2e0c38593010fde439ca7a88cf173a162cac38e431755162e0e38b832866143634b84bd86e61cda1f1cb6701b62b440888a6b0536270c1928231052625ac1ac90e301be1bcc8a841118b16270c33780db15a20c94118829312d6071c5c1845d108e04445b38591094a12c45a883e30b72168c2b6942b0b2a0bd454d80df2a0e1bcc25e850d188613240a18c168b730a4c4e180db15a20c944b582310cde04442c884a516ce162c5ca85cb1a9612f606d8ad1064a08c425e43e38526270c06d8ad1064a25ac118866f022216442528b670b160f8c5ca85cb05ea2a6c25ec6f328c904460e38b8301b62b4425b9033022247b42b78b2b0b2a16bc582841b083a2eaca23836114221adc2e68b9c87c7162c06d8ad113860c94149896b038e2e0c2c884b116a20f8c582857b068605640ad9495251a52ea1f1c29301b62b441928591038e2e0c2d1856d0b2a0f8c038834302b50f8e0e38b83097a12fc2528b6701b62b441928231052625ac01281f307c619d4b2d85f307d616e454d80f501be)) (q (ReplayFast.packedGroup 6 0x9dc602909111ee013c01289cb010523de8488a79215232dc00a8cc9044200cc0148be3041223da848c015199242a465b8029006600343d88db7044229e464280fd1a120a4467c87d504ee301435387631066069c8be845109391f5668486a723110a4611080330ec61f5413a829094f3005466490a9196e0e2467c827514f141fe216806c94f3332468486a7142908262e985d90486092c0fc8ca0802b00343d890a9196e36dc8808015180a42445f18047041232140338243182229e46504209802a30148488be3008e00343d890a9196e36dc0199101005203f483f8ca1043e1d8c3d381c302e20822848c38d0bb2174c5de8ca1215232dc00687b10f0a337415f9399048642440288c69014a030c07e90e8a12319443208075088a04f40a48c69190a41460529090802b00343d890a9196e36dc3c291291942005464280fd20a2013c84d80a1230233748d1c2bf01854606328864104c2054c222928ca0a342a465b800d0f6236dc8948ca117c641448bfc38d19b944a600691010ba617649ac81f9177a0ae41218be325522ddc07b8c691166312200ac00d0f6242a465b8ca1002a2f8c53cca7919ba4146128939894f32f8c00687b1215232dc6db91010262052c6348d0d178a500200ac14714f2005466e4db79a12174c2ec809f0126026404e8cc9180a2f8c6428147177a29e466e8ca1002b090c9cc400da15200a465b8033001a312407b91290ebe00546db8d08802b005465b800d189203dc894802900661d7c0518791102a0fe41f683fb1a16341c68881e90a0617e40b0807907aa23146024015996e003462480f7225200a4019875f1b6e00546844db7813e02748748cc8802b00346248cb70f7220541fc83ed07f6342c6838d110a06082c2fc801507a500360068cf91b6e0e1c6644db7801a33e46db8097013602445f18c85180a013c0cc80829b6f32dc110800d19f200cc014875f01fa0e246424209870e33e2006c209196e194c3638355001a36dc13a8c0519921f4c423836506d20d7c1c683150e5e24fc0d78d0e8fa7192439b400d996e1f4c8288cc9044200346848291813e1a9c148400d996e4144664864906aa082439b88470e5e343c0068ff987f63442006c7b90ef220541f694411a0e30142fc820b0122003400a8ff907a6058427980f2a0a30d5432490510e6e211a828c355196e1ee43d286530d8e17541c9838d190a0c5407e912922fe0fec1f690511a2145fe684809d0391414668385f9041e0d6c5664209996e19248bf82ed19f2082482850cf813a070a104c2ed19f20b5c3dc820901fa03fc6428d0b07de066c9de8d070032433c8a1c3fd1a21433e9588083180908261768cf905ae1ee401485d30bb244a48678d11228608240e78ca126b207e4167833519ba468c6028091011a46028d1c5d50bae22cc6348301159a17e4683847d0a3e0fa2104c209041a30142fc81af011211f468350cf85da33e416b80330f72468c65081cf041230140d78083009e2f8c867875ea347174c2ec83fb1a121d7c04c809f23032f8c5de8cc8a25300fc1109129199145fe65b803300521b1c62482f301ee0e1c66482210712321404d875ea28700cc111875ea27f00cc0188cb705de3122894c7a5039243a61c98c84a19f02641fd8d08a16717e46885093828e337253cc6510c8229e4946509181fa030a83fcc110486019a834c04727964fc4684845f07da341a82dc1152135414668790358e76407639788469b6f17542ec827b1b6d3fe62ea85d9279236de10e8cb69af7023c04d8bfe99870be471a4a758c1a036251dca3b02c605945fa4a51988202a461149ef86b20d8c4f749058c82241251dcc3b02ee2fe250fc5d90bae015c055802494230a7c4eec2312b41272e0d680ba9393443403e498f8f4607024bfcc3f18b217e46254847908e38d46bd86530d8e190480e87251392330c67b897f070e0c54682898f26b20bf451d82db18b22774127915920f5263e80e86410e4a263a4bfd01d0c821c944bf898f85f61e7a4bfcd7b1392335480e8cf7108e38d466186410ca617549ac8cad04d209244e5898f040e25fa4e4d01d108e38d432985d30c8217544e48a1f14a23fe45e08aa705f6081c9ac8c9704d22842528ca1f1392407442386530d8e17541428387062a2f045538ae3145b1bc434783572939272650f8a5105f629d42ec85d303f6190480e8725145a27241c385d905f6174c0fd88471c6a36da4e4c6530c8209a44e49035064e331a80ec8471c6a0e041c68d7b20a240746615051908e38d41c085d30bb23fe417d81fb1b6d40d614389c8943f174c2ea8a251456182c50f501d99aa341413a8a1a818f491c29b884b0f0a031c9d38c36a02f3e746894e439c86321a7fcca510ba6175406c94f317813e7669285f9197539262e985d70b06161c1e34e4398f617e464a4e358baa176410e4dc99a0e177c6514bb597c62fa42658bce945b174c2ea8a2c97674d5c60e4b958c821c940a58722960b2b9464a4aa98db62eca540cb05199d29de611937d18c128465da8a1114ed291e32986c7172927764ee8a4694772aa451d8323150135ee6bb85d5108e176410c8d7b05f64d646dbc8470d8e174c2ea8ba11732286c54f8a6f040e32d464b835703ce2b5458e89c69af735dc30488470ca6174c32082fb070e0e049ac872504d2) (q (ReplayFast.packedGroup 6 0x175c624841f078e0fdc1fa84eb149a4f1c3c08837093a2c842bc85d30c82175453580cf0e5229ec5988b330c163252526c5730d8a175c2e9841f078e0fd42758a4d14d6033c53d8c80949b15cc3628651020615bc32986c70c820c7c18d8729149a2aec0828b22949b15e455980d306462932624c5730d8a1944081856f0792192403b848f090e024c32986c7093220bc3bb94152826312418f831b29662ad2624cc49071e0e046414c4999020e2466c4c2b8a064c62608cd351a2e142462a4c0586be211a5f1c8470d8a0fac294911895f74d2c57d84fb09fe312a57dcd150a12314a4e5c0b1268d0a4664a82911915254e281910691ef2bec557810512a50a4638182098dfa0362006c00d1856082427982911a1623dc09c8151028a053c6348cdd190a2f8c0808c11271e1dbc8878a7891ef003461588f701520a443628d0d09d256c483448f784120a4432886c50c82312429288f7139634342748c050e52404488b4c05852223dc686800d185608244e586c509d233e464284f3026e05346028c688523082429c8290980b2f8c04a91068523003461582090522145c62488f71a1a272c83480cd180a0fbc68385d51ff232dc6884ff984120a4428b8ff9189133e6328864119f141a6320909b01aa07d4a129116996f38d4a0690b3196d3016602864104120a4428b8c4911ee0b5c834872913963434328911707f21112834c00d1856050c09b814d190a31a45f18095276d3fe647b8bc49a234a2c5cf4c05841214ec1fe8d1106ef343c06c4209801a30ac1049495189223dc6868377196e30141f78d0707fa34442fc89cb20d2033c7fc4c05801a30ac1049495189223dcad88c04a0d3194432083f9088a1c8c88b4ff9801a30ac1049495189223dc84d81f51a1a19042ea87231a132dfc5808579173d0dde0068c2b04125254624829113960ddc71a4c05801a30ac1049495189223dc68686510d8a19042748c05190a33e60a08143089a1ca488b4c058d8a00346158209292a312447b84e91a16343414886410baa41a44ad896312c215d4281895108ee341a47bc00d185604e447b49cb801a30ac2ec85d72b624d0447bc14518d232148348ff886ef19242e282eb0e6d0826148800d1856194436286530c82175410480a90ee603c40d881af213631a41bb8cf900c201c40a7814d1a1a15bc66e87290602445c56684e907de341c1778cb70bf2450a104cc4911ee082463448f7801a30ac055905a8413424c148800d185619443208103041205140a08143033e34342268729222e033c8b342098206424c0b08291001a30ac32886c50ca61b1c32085d90bae321407c8ff91a1a08240a68cdd06361ca447b89cb1a12111488b81c3019e13a43d183ef0eee341ca0a82a11809272e1f68d07220e140c4e548f78baa02740478d09180a0fb40d984731a0e0fec67c93ab1a220c0465b85f9159908260b08c851ff2040c5f1815b21d2082447b50e9a6e62f8a7fcc0f91ff1424e0b0800d1856150c08c8c6921ba029c0a88145029e33746428be3012a304494b5069801a30ac0b1816b18d2287c6024d0f8ba617549b44ca18152426a5b3c0a916cd2f1632087228523343c1488d0d20d231a42a286510d8a15a42e986410bb22f141a4942519412f1632886410522424c2268d0d0d8a15a45e29116994307f46508b7d14c6079c4de4bc585221b142748d0d20d231a484986510c82113468785450ad22be41fc8bc4a127343c1488d0d20d231a42a286510d8a15a40068c2b0c82053466e87290e3e2e12834c00d185641a409a8be2a0d300346158a1f180a343c0968c8502e641a43bb8c0c999303e40e142919a1e003461582911a1604e40a88145029e31a466e8c8517c605a40808cc885230fe40068c2b0522051464242919a12343c0068c2b013a0a446348169270632840a8814f038a33745f187a504a242468808b769ff300346158151029e33745f18cc9a6e2304612182511822328253cc531067214d2148c00d027230aa00ac049012e019a006c01514f233240068c8501fa44bc3d382911ff136de22883ce852329e46648229001a321404d80fd212200a43b1400d94f233241488015001a440405e86510d8a1904098812f026633745f1844d1a1a13bc394824d012e019c0238c0528b215a488b4a79852200343c285d30bb229e45f18051177a04ec6508cdd057e04bc64280fd0186028484d4a799b6e00348808a79180a011c03382431822424c6504a799b6e29e4006912919420e4c64280fd2552424e128917e9b6f02548744a7985724d6465082bf22fd0a4653c8c85001a4404634829117c636dc1c98cc89b6f025c1048b7694f331a41488be3001a440407e938f1b6e082447b8cdc852331a40529091002a00343c28a79190a03f406182b926b2328414882271ff14246019913f1c6a32da53cca79212636de052800d0f0a030c15c82bf26b2328253cc01501fe272e1fc8d0a852331a4052800d0f0a321407e80c305724d6465082bf19ba0a4447bc38d19910a4664280fd18d200a404d87630ef60a44602944d04ee09e465b8cf90fab0bac71a42918052321407e809b18d2005405e86c50d8e17642eb804f004a02ec9aa8d0f02d2432200ac00d0f6202f401486c50d8e17642eb8d09215232dc0198db7002a33241108a79190a03f41488cf90faa) (ReplayFast.packedGroup 6 0x18410481011066010c41b8b9484e3114400683f30412174c2eb9385185e30b422b8bf304e24a52605ccdd00c2082408080290ec600163d38004972b00341f9929f17cd00160e48208800301841048101001a0fcc2e985d7000a130c1e38441271220cc3af8043220220dc24c8d1317ce50046368069282e000460585031166313a419c0290056009c6298bce80c32e543c0935e800b0824080800d07e6001460b8061093220cc887941080c313cc1048101001a0fcc32886530ba6175c689803509f6140c6918c4f0ee631b465c8c2f270a32846248060982f00341f982090d8e174c2ec809d01362c8c9c48d13199a31242208bbd02a630bc65282d519ca0afc5254005820214c44248813000a027468983d521523e72002c531109e305c0028d1299bb0fac0064cd9801a0fac104800d07e6349404e81010ba6175c68d803519b22fc4013875f00861d8c88088370f4e070c0b08cdd078e107c03494170932011460a8451010933761048101001a29341f98cd917e2349404e8d1b006a009c3b187a7038605843af87850986139c3b28c3709e621b4a2f80a101dd336668d80350412003452683f31a4a027408085d30bae4e142208c37078e00a426187650ebe21b43c289cb00aa31da65cc0a525a132de41b929e990b30bc09c8c6c8edb1db40364c698baa17649c1913b1946086428182ef1879314e9c18bd69897431c4279410989313cc28184fb189e348c0d79494982f126487d8530949b29341fb800c949b00341f98a4c96df026c04a8bda9667040407c8c52949b08245b78b23001a2ccc60b8a4d182a34c46568cd5005e040401582252245305e3248641070e1c0c3918be381b21cdc8c34b6f801a08241f58b6e972b00d40198cb896df192436286410e061c8c06c86af1a1e461c39a873703662ce427580cf143e507c5294b39969e1d0c5a94b338ca21b142e985d90bae07e40fd91d923fa0f1a598c165221a5132591c09d27452a6e5a6860d169529ee3248651256a020c0d9848294a731dc6928c592a0a21b6698886d1a35260e027805702b9104e05393188523013c04192b50bae176401286490ca21b143638a7b07d604f424181af01750826209800d04120a42462c6a126a5082600683f50411112e39f8a9c841300341fb800d1306082446286410896052c39286490e0603648c3849f87121cda225c19f0c8219442e985d7093e0f1ca6f844a893f1c0c36284c309d647f40a0814327420a541bb8d251a6e2fc467b8cd5085a127a462c6490e0623143288735108e0fac2419235172a461c59c48c587e60fd41fb82090c921c0c22883eb0d8a294c462860f033e065c54d85210e6a2f8c57d8d2d0dfa2dba54dce4921b9294e2288d251a36114c69c89a9833e0222104cc150e0608246074413882600341f983eb07ee26a41fa8a4d8e060dda4d7c64907161cda4d6c221049a09dc14749a99a4a115c68d498387e6003247cc35b108d20be228911889372f9422f8bec88270034209849b07d6321a24dc00d07e6126a307c11320b5126e00683f700ee23e452980770c92194436286530d8e174c2ea83eb090e346c6168983029229ec20f812f00e6051c568856f18d6338418d860f09362ccc5668325135d183e59889ad064a2ada24dc029012600bc305860f093643e441780f701fe1ddc6258d1524f205840bf8a4d1a31260e03b83eb185a1944324848714a6024c01785d30bae2f9402389a914f60fd468a80ff153604cc0a5916718d6291c05083c70986163c95189830f12090c3b880669353294c328864900ee121c04989a894a70fac689441380ee00342098a5307e62c8c47cc141028a23e2591c3f707e619441e4864900ee121c2ea8c2f071233fc5919017197609ec4fc4b239c6a0fd416b82ef1a3e313c0c192b925421e4488085d30bae130c26483c71a42107c220941717cd2aee07b957e8eff1ef43bf4ab382fa0e2c5f04a5387e632223c0c2ef1c69104e006841305230fd41fb82908827104c3c0800c93630c943904993894e134a3c0c6510792192403b848f090e024c01786530d8e174c32085d90bae1e0447c83f50266052c0a28061063626a41e3858f07ee2a6c01280a113060e4c136498389861b1c2e985d50bb207e494889831326329c9e293932275264e51e8ce919ee089c9e24983979e309c60f8251130626c4191899293531b1c03b88f90266194c0a5831b1c9205141fa85d30bb2107c60b83f7156607e45298c1b179e309c60f929904a226a408289929567194c1c990ba94a700a401785d30bb207e45298c6517be33a467b8c9d009a01a407f82272249294e36382d50ca60c6c4c182bf18ba2f5c94c817d0712327a3c0c6510ca61b1c2e985d9025e0524568814702820c6c6768c3314f6476494785d30bb207f451e8ca8882719441e48077091e024c017800d0c8215cc3c08ab311f204bc0a08c1b14f6104c8ec8aba947b0afc4c1ca3d14a60c944c14abb8ba617642eb83f707ea00940fc8c7718de028462e80ff0992089c9684a7b8d8a174c2eb83c707ea13aa47cc6510ba619042eb844b078e23e40678a7a9567316c559809317aa011c216883100d12ace2b986510c9201dc24784870c8204ec3948b2d027629ae38f8c80949b145c2e147818ae61b1432881030ade01341e4864900ee123c24380930ba6)))) (q (q (ReplayFast.packedGroup 6 0x345e98209011e2f348548bd927120fec5f883ed17ca17e400086490ca61b1c2e985d503d609745eb85df002e1e4c84d8be1063a059c5668971035e039c39d88f91541005e0068095011e2f348548bd917ae073c000938907f62fc42ef8bcf014a0fb45f285f9073200dc01685d30baa0064022820b17c2059c00b874f12e220743cd81af27860f4c086859717d9082e0d6941e83d706fc0aa400d8412027400083a90ba617645de800d16464604652804f2152339465d820b052231b40f58ca10f2630bc67f82bf02ce41da148c5d90ba62ef46528001075219443209349185e4e6412190b700e907ae04e800d189e31b40b1844103d509c602783f114f507ae04e800d0002176410485d3177a32940f585df1a4a2c8c027909b014242a465d803d01c20b6c1f88a7b19fd082e04e800d0002176410485d3177a329459190a91976013c84d80a10752460401e87af0f661e241058c4f04e20e1c67f420b852233920f5c09d0bb208242e98bbd001a329459190a91976013c84d80a100020ea48c08ce5007a194c363820b19fe0c540f587af0f661e241388c4f052332848d18c2e84e300f416d92d483d7073c01f85d3276607ac1218327064201d487b8ada84170e1c104400d8bb2175410b808f001a0fe460783ed180e000410483fb182a17642e98bbd17f6177c2ea8bfd0bf2082c3818bae84170fec37e8c14810b00f4138400d87da1904104820b027604f4394800107524d2436284ef0ca251642b489cb0206013c84d80a121520fec2ec85d3177a023c01e85d50a520214228800d05220ed460c8c35183e308461685df0bf214245b6429198aa34d40b78290876b00f400085d3099a03143c18789102620343068b4716ae15e41da460d80020ea46e493c315cd003662c8cad001a30dc67b8d1b02de142415f9270810b013c84d81130109139e376829f0525082e027808709ce013c84d80a104120fec2ec85d3177a1924228847308de18341058c590f261cec80e8d048417176410485d3177a013c273845108e611bc3ba90a90002192432986c70baa317c62e8c3918d64f0c0e787930bf2206c39d831d18ce2b343de884706be082a3bac5d90412174c5de83fb009e426c05084e708a211cc237860d0d8e1b1408890a90f021e4c3ba80828f2706b4041478180021b1436385d30baa02ec61e897f029e177c9bb8b888eeb176410485d3177a0fec027909b0142139c228847308de183436386c5022206fc32486530e7606e418e884701ce1dd43978cfa8eeb013c84d80a1041242a42ec85d3177a00dc3ba872f19691dd600083990baa17e49e18acd102a1dd464f835f06b6278a3bac001005a174c2ea81cf0bbe1d2c0848b888c1b1b1c3628111215200dc000802d0ca6174c2ea8cc1195631cc62b8d191a72073c96983990bbe17e49e18971171220540d6874b063a042456b44e789ce05840b1816f252a11cc63944e7809e426c043847308de139a138c27101c5139e06b80a108824d841fc8afa88831e3c606443f87320f3a148c0d7007a0004228847308de304468b80e3073209c63ca8819079d082604d8b6f1af60274666820904e205840b7929508e6334a138c209009e426c050827119a611cc0434271838a1e8c3c793610a120fb46654209809e426c5288c4113964d546308cd302d2082402a87850f4a0712104cc4113961b1c36293550222013c84d8a510002130c2668cd1087e4a341a4859283874f0c40c8788801b31dc60a94591a71000600683f50001010e04a805524b65002002c0a502ca4eb2001d44f0195000600683f70baa176400080031a62088c10b8cbc8007000c000800d149a08242e985d90bae00141148227008611041e384c307d6031c71a82eb0f02070c5de8c411996140c96641c3983e327c61e8ca3014605b461540c78ba617646578bbd2275010e00080050446000c10490a90086010401f85d30bb230845ec913b187e4d640fc82b904864aa49b987a518be070c0b5816d17fa11d465a4043808200fc2e985d90f0230845ec913b26b207e415c8243018d00160018001008200fc10485d30bb230dc002935903f20ae4121804317e2031e95493ec8087000c61b8209149a000400680050ba617642eb8441177a0f1c65784c307d638d496682ef10d90016020803f041244ec71a82eb05ae0bbc6828c5902da1e4a001c001001a29341f9820927060fac89d81391c6a0bbc0018a53270644ec71a82ef007e089c6348c3d220e3172001cd31044e329a000c00d149a0fcc10485d30bae000468f8d31013a000c2739385078e2fa409c841f18de500465b87748007000466e8d15041200341f98d1f013a4e5c618802927c20012000c00d149a337466c82090ba6175c000841f078e010c00180610202130c4198c4a800729340068cdd0002107c02185d30bae0f1c27384c319b2082408085d5027a054c2c78a470012306c6138271000623ec46f88f311ea0c8c180860d018e1f54614427180c2040489140438ba6175c00683c709ce0fcc1048b2305224e22000c00d149a0fcc66e82090baa000404e9389088242a480b8b00800329340068cd919ba000403082090202302c1388833172a1d7c0219101106e50041f9929f190909c61048101001a174c2ea85d7270a11041388c2d078e1e9c261910f0ec614c41e688e8972b) (ReplayFast.packedGroup 6 0x115c418406582fa4ea201bd07b09b21b2a00bc669260d0046006800107521b1436385d30bb2004400b8c3b02920504097814718aa306427780bb188a13340328bf5012200dc6208c59177a30f482f85df271900de00b809307f6313a00bc011001a00041d486510ca61b1c2e986410bb2005c0a08135029e053462d8c8f0e52320418d8037177a02146448445012610a45fc8a6b155e2c441808b0504e2320a042c00d0022005c0a085d90ba600dc5de814d190219040a78729191e00041d483fb160a0fb438f85d30baa17645d882171c8500de0088017026a00340a0814d0d8a19440a7856f18fa02445fc8065019e4e0c3208729191e194c1348c7917764bb200bc011001a00f400083a90d8a005c097813b027a307464784ef014613340628783102600dc63e8091013e2fe464483ed28b2183c6438c91252a0e642848db6806f00346408c1d002200041d486c70ba617645de808518f20b540728bf8802f005c008800d0d8a1b1c05d8065006e2fe404983f9191100de36286c70176005c00880010752052456884ef006e024c1fc8208806f1b1c329814706361b1432881490ade00041d484ef00ca174c2ec8bf3006e2ef45ff83f916e500de00080650292304c266814718062b4436385d90bae417c12e8bfa802f004400083a90ca21b1432986c70ba617642eb84ed002e2ef404281eb0176082c0a4814715a2417c2b7831b006e303c5f98c1318062fec265825d857e28fc52a8a5d004a0c942bc806f00e2267201bc6c70022005c04281eb0416051c36281490bb2174c5de905f15a200041d484ed012608241fd80371a6230c46538ce91a52177c15f935c84131b14328856f00020ea43208445222e348201bc5d90022174c5de86c500020ea4276820907da0fec01b8c33183e4dfc61b84c7167d00de00083a90ba6132c01b8d1b19c2328c6e4938c806f028c01b420b801a00f40008c8b183a2fe462d84cb0146024c51d80c519121e0c1f6878f03d2321a0f5c5d90ba62ef43628001075213b400686c7025e04ec6458c1d18f22fe464082d50996039615f809314b232241fd8b04810b004436286c700ca02ec307919a802f003400b8c7d1916307404f80a319120fb464380378a0600da00bc0110d8a1b1c09780bb00ca005c0728c0f0a060212072c0930122333466783ed0a06332a042cbff180e0fb45b94017802e02445f980a3006e303a032c5d90bae0a8201bc001099644aa00bc0010752333c6118a81014644aa008c00d007a00041d486c50ca6190400b809703d6021410483ed0022332c63e8c41199e140cb0b8037028a052c6118a8104da028c96d8065136500de00083a90ca21904226803719a1004604281eb04120fb400b808d001a00041d485d30baa0fec00882d71c6a0e4c61d8bf91916325463d8e43190e0b6c2818c8316da2b9423a825d27060552008d0a9002100fe4298a78802302141fd81eb07da003401e803f0002082c1c98c8b18f6390c64383990a060f4c072881b00224eea105c00d072630ea104c6c507da1492042c017012e0264006808483d7005c04b8099001a0fe4042cc890726333201bc42f098e2bb200bc01717ca00345ea8037010a067c5e6809307da2f9a042c037001a2f540f58bcd01222f6c1c58bed0c9202120f5cbed001a2f54324819d010b40d45f04037802e2f940068bd500020ea432886c5006e05140968beb0ade33e41f784e8806f005c5f285d50bae00dc5f6808507da07ac1f440858d8a00041d4801717ca00dc5f683ef09da2ed45e7808517a107ae23e8be701262f32042c4f3014600345ea803d00020ea432886c70c824ab43c1878f01c602145e98133026211345f58729222e04740908588810b05dc5e6847d011100de00b8be517a21b142ca803707de148a01bcbcf014600041d486c507e22fc41f78bb517d213b427f8208802f2f4400086c507920e6400b8bcf014600dc2ca85090a5207ac105919b179a061422f8084841707ac2848bd302f625820f5c5090b2a00041cc83c9001a2f5432486c50d8e0584042849b179a06740c9873b022220bc4234037806e2fb40068bd503d62f340cf938a84132d0429941eb801a2f54048839317b5005e5e880170a12140c5f68be903d62f3404983f917cd07ae279800d17aa19443628a1f03d6067c5f38145013e15bc5ed89af0b89005e00b803797ce027c5ed800d07262f5200bc00d17aa2f4401e8017179a02445ed812d17a6029c55980e30f2e214c1fc8a7917d1005e0068bd500020e641e48bd10d8a1b1c50f8bd3014e005c0428451006e2fb42948111028a00041d486c517d60fe42a28be909d2131c59d40378d8a067c0a295b107f214942e14017943e2f4c0b0817b27162fb2006c001012a023c0069389179a0fec8548bf117b20fb45f283990bf2005c5e8803717a6029c0b181eb07a6122c9b041eb87da2f9428183f917d100de00083ed17ca0e6450f9459179e2fb40b78509281e226a00bc095001a023c5e688b3001a02540478bcd21522f649c483fb17e20fb45f285f90d8a194c36385d517a6005c01b8bdf06362b341808be127ce51040e7c3f90a4100de00680950412023c5e690a917b24e241fd8bf107da2f942fc800104ba2f5c2ef838317a6192432986c70ba617545f0831d02ce2b344b881af0e76301450e4017812a)) (q (ReplayFast.packedGroup 6 0x12bc26e86c9094a16342c7858309862eb448088ff16122e1c54f91e50806559c198896f0b8a2e248f183152c46166c06f8103026604f408f8355143621647108ec50f423a146a78ebd215e444c4218101008e01e400481cd0a1e072410183990f460b8c15187488ce347943e0460d857612bc5b544d1857612bc2688b6a8b130d5c43a44d18dca036437982bb05f22a7a15dc671095e1cfc5b285830ce21cfc5c086710b1a1cfc58185990ce2160c25284d50b1e2e3c26888b101b21b2439f870314d21b6437586090cda1834877831f064e0c8c42d88590eb244dc46682bb1726187456789c1173608ec18a835503190aee15d858889a322c426846719162160c2c78b8f09aa12bc36484a50b1a19c219bc33723c51eb614d85888ce315cc06c8b69170a2c1c6058403180e1d643818c0f138a19c46068b9f0c3a2e945cb86850f59303e46686eb174a1a14398835505f22c7454e835b15a522c62c788b08f5b172c3d64c0d8b9a1a2c3d6c7ad045a2862605c5991709301e5c290d9160d301690b84ea980711ac2e04bff8a7603625fec2cf03ed0c0605380f9060243340e04bfba7f215bc05780d497f303ec2818a78911b03ec29a913112fd18ce2e683cd111918be319862f21052fd6a01842b258d2fce053817702192fb62e986ca979f0ab48b493129787295442e909495b300a407e809b0ea52a8e05384ff01c523ee09e903291cb0d7c93648e1948a26649228ad891bb35fc1288f6e91b71bb4551418d8d16063215ec5cb057e0af4a6285e48833014c03a4115822a3fc20e7c3fb090503a68559251042603a425c841907f62392074c3e7039e03a246bc7092af523561fd83c08f930dbc3e44871863e0cc41a1834711f6235446b866f1786009c015802d0db20cb445e88bb10461f143ed8bcf04ae21c446e863b11c22fb421b88da91f70d2c47d48718db221c25f6c62322912f3e0158029179d2fa645d87209787199c5e18bae97a7009c01685750806198c8dd8bd2886b1004331849108692f961b18be497b3169c06f90ad17b12f9614c923297c31c14254919d22952f662d3905290e300ac014832310e11f463e8902697a712a4a954bd1858e453412b4bcf90761f6ca9586bd058d2f0e89a8bc2979b45f40ad4bc3805600b436a85e4939706644e547b3a7320afc3d987890185118637783cd0d1a165c20384ab20521182213cbc3084e3ed42158fac884f10bc2134bc39ad635a42148d66977b09341248d5c976b1b148f48000975f1b5482b4b958b961b7414c88a097131b143619304842f1a5c10b4b7384be0bd4998445d86b211721bcc70906f1289e1b18a2692e302544b847938cde1e4a211c705084521d614d887496730ce459c4233864608ca149c6eb05251e761ae879c848b18b41224b6f867258ea44bc6eb112d2db6384963295db1b64adc46578cae2bb23eac3570fa929362488a4c841308c410449c38642270a462c48f118926c633789b096bf1934b2646918d2250a25abc6db21112d1e33495e6968319a481c43b986ae0ee2395c3210e552cfe33494c2818703dc0614b3b8b5e4a221a0c5b3068127fe34289fe9663064c8cd4b2382c22f0a588c70b29252bee1ae931a8fbf1ba43ef4aed8c8e469a573c70921192b96341915695b71c149344ad78dba4502395c6dd0e552b4638491908d631b4c3584abb8da648e2559c7092a39017e328805e8a1300b48d640c38146030a03fc18501ee028c284807f270102d605a82f2954305946d34a818e82036253dc4af0a7613aa535c63f0c8a121a52ec171030639fa48ac17102da36a2488c91b12220f3448a4a558fda4c2c82e48198a2e03ca3bed10b14f1146e357895a88cf146c3da94e488cb01ec344846708ca18ec3539212802b093400a46bf89521bb4342835b294a1afc98788c721ce1cc42a7830e81c7058c0714005811e00121e7c08f166101fe3be881900fe003c1e74a5383365082528c4af227101ae128806a949b10043438460943b09e413b8f8a942337bc6f182751c09094e332822d050e094a4f1c1ff1ebd277636494310049272e17694e4935f068ca6b499d85560b524bfc0fb01c525c6a28938e91f3124455a48f38dae15dc8c194aa84ab08c412a914491d318fc327826e91bf37cc7d4827b1efd22ce03d835d1c1121d636c887491130c8c90682e10fe21a8c695487586462d7a436c3810e7120de32c844890670a1ca3f48318d3612f2417c74301b120360b881831ced1f56378949c85c308d417047c7840e071a31ec6a12ab509c6335827089a30bec06c4427885a3eaa212c52b09a1108e193866d0b96079c213902708460cb445e87c5084a2222211c423085e352c31e4427864e19b443588751022222c3e388bb04ae109c1964425884a095a3e0c33124951ebe14c85888f2b0eb42bd87808f270d6c1928a108f030cb489a90268eeb0cc41ca473b80622aea355c6ed209518362cc8a608b13172c8884545849a3d62299c66d2319148e0bf81771d0913be6e8817b1b29130636484ee89371b2427644419da649ac73d43b5a68a154a18ec4c1228d0c26355885885b73cf4a8d8e2e85433c247a442918cde2772138c5cb11161f048af425d8db645d2105c66903ce530a104d24506424112072c29b0dbe15ec33680e483d70eb481340e5864643841844085a82e) (q (ReplayFast.packedGroup 6 0x1cdc1ba911f178629c4489898b1366265437993228aa7149c2ca82f90206474c39385730c6a100c2aa885b226e0bec26290550aa61ad49228a5514ad1ad654a8b4b136e2e4a2a9c7270ae618d4201855510be439c42d913705f6131482a82130aa649149808aca8aa71ad42a98a3f1786290a35aca3514aa28c231ac2fb098a43dc0948a4a8aa708c448142a38e4e43dc293859505f2040c17d84c50e4a197432385530e5a171c30689ef0546100c203812914910a8e2b985550eb22334acc87310d6a1acc37682a3046229fa2a9d0f70e4e149c2ca905505f60d240ff82f9027a040c26287250cba18fc2b9821315121cdc1ba8703135e170c30483f1058a593429284a50aa6216c42f913710de439c31a8757137e238452a89a71329238617d84c521ee0d2409489808eaf128c470875711fe08c49808a2f061e0a7c51847578d522ef43ab4a2f84624c0418786bb053e2b9c51748e19532486c4708231061d18d631a89f91532486c18788e093f31a24343868313f12a26109872721ee04cc293859502060bec26287250cba15cc82a8b55264a2a1c908839510b6217c1428703226e21bc8738609174e29bc544924526021a1c55b4a8994de1aa498088fe8a4f0d2482a8527137e172c392863f0e6a0bec17c810321ee42e454389bd0e0e267c4da8985131a1b7ca6384a90dda532a543c349138d2a16342918494e312ac25489b293df0d2482a89bf05f6131487b898502522f0c4da49df8b3226ea0c9c1a703260e52293c4c520aa0bec1a481ff0e4e04f42a287250c7e1cd408190b90266277c1ca89af0a4e27bc5388a7d94c6166452f4a7193a60db499e89ab28e216645b049ef85f6131482a90f704262d544f38a6f025227bc56a8ba729de286a4f7cb8b28e22b224f3c6db0dbe29c24efc3490529274e46e95a312c523762d095dc8a8b15141c388dd1f8915162a28f64936f1a1437691848a8b151412482511ad915162a28d5e935726f44c8cb7d28e22b12496ca15092227da494c4911355248612889098bbe26fa47fcacf11f323e4555486990d21a9c3518efc90d33b843508ee88eaf3d841258d728dd31a8c7db467383420552293c5270e0513462688a9f13de25ba268c4d106b60d9c4a544d194fe0d844a144c585f20d2487b90550e4a191c85c91a506aa0bec26282130c1a0c6408184d10ce6250c1b489e08ce70d941b38909124624a4496820b124d134626889d306d224ca268c36506ce2482262c7250c7e0d5439b82e0866700b401580271ab50b861708ad5293e2a7a170d59d06be0d6c4f042c5843618849a8860082530d2409488c7205657b409488cb058a0a64170833305f229f2199d1370666073439290551512277c31f8a8509a223fc54342e1869226440e68988858b0d244cf82e1160204a417082c5119644dc47f8aab0666415457f42c5918e2ab4589821306660734374870720aa2a245868b95119644dc82a8b0d204e079c36e88c90fb60b1485c84c515e10b8609488c92226232c89b867305c22ab458682130666073492287251512182431f860304021d5a339c6730c3a0be443442e195fe04a4464911311961f3489b88c32026491418f86090e4a0be431f8603040222441708a830eaf1bb416f42e18426279a094cbcf042604a44db834916062aac584829b06424c0434d904713e21cdc3ab828706e62c041708a82979f26dc60f8bce8eaf0ae434c90130eae2bfa0e6c33303992f3e5818aab0d0a0ccc392864726262a0c37687311f3e2be42d0860d12a104a64db8ae9183a1d7457a8c2115560ccc5e7872515061914376923f1c0625440948af8984326dc60fc29b06424c04823901322aa2bfa60ecb0304262c24555829b064208c498089f10fe21fcc82382870f9a1d64809921315fe25448d494bf284615cc57a958f15f11d5e30e8756936f0d244cf49a7a26e1c2c334905d134e25e44db8401046a545a60dcf370bbe3cba60bc59d1355305604381b6982339cc0b58dbc8c37177c30d4c0f8806499a606d2b50369016e103868f06c608d414f805b1149062e20d818a8a430fac2904c078d9613a45c4c3a900010cde19b91fc95af0a6c1908ad691ff182c9224213917e50ec10988ac824b0ad409283168bff1a3c2ff4213842622fc458c2fb14dd084e1999055234a22fc5c3943b117e2d5410983330e4a197487b8349117e271c38485cb03ce2c24201925d174e286c435822d0f431a24445460d86da547a268d1370f9a49149108201042a22441aa932e85770eb48b9925c85471c24a574213917e2e620e6d0df262504561a3815481031b241a6811505a901e615d8583170e0a8c0e680790c1a134415d85830b1e2e3c25784a50b1a15cc5848ad50cda100c17a8a6f0db20c8c14d8a61115e1c842ca859b22360d5445d88b712de53d442a81cb1742155c34c81030376020485782132c9649d2151c1cd00f20aec2c6857316122a7c56a866d054619c6537850f8b12286a151c2bb00f22b5454f829f0b1a2c242c18b8708061834268858f171e136c25784b509ba1b24252857305f60d0c06c82d50d9a3144078896f03960a8c2ca911b022a271c19289b1115e22dc1aa88552a6606e208ac1ef215e01bc11e8114854743bc5308859064a228c4e385cb23f22e620e6c2bb0b1e2eb203cc6710c1a134415d84d509b6) (ReplayFast.packedGroup 6 0x39ac769816b1b65262e4c5817d02ce05e46ca498b888205940b18d9c8a4713bc291816302d236a2277c98b0a4613ba4c5cdad1cca061476d4013a25a132c005801317e926069fc94dc92fb584c033497b9bb21ecc6fb407f88be01fa4bcc3a7288d2576266873a8f4308d43d047e5840e16941e687e492770e9c01249378956463cac7491d972a231a489d09f20cd139e08284e69207174c33b865a911b12bc29c84ec8fcb01ec34a90db05061f9431d95fc80ff023403f4413814e104c19c888c91bb1b2427448978ca2192424340e78032039c041484188ae504c97283d08fc700a49c347df82024422021c41f00851d5e25884170b0615a2291c1650a451afe6d78ecf02d6399a35ac3cd11422104842465da8864c7a0f5c01b03d518d60eb82188c1b263406f89ba8bc724e44a589171a0225922c0c0d722b6058c0b58dba8aab3fcc7b585df1fc5154e816946887430e844cb454593be26f2262ca050b3228321edc581210219149fc41cd853607321d0c98d06ae25ea18ec9d312de2dac2cd8b86848f0d2c0944245853e1bb48a89208841744f436841eb80320ada0e6c29914fd04a68d281cd20aa2df40f581cd041618d409482fb098a1c943239055069242e41228ac506324b740fe87e31702079c5068b45050e0eb4481424583ce0c8411893011a021fc489b87c524ba457c3518b4883d707341a489bc839f129ca8c8992839b04a439286470692073c109831906da07ac0e685a1122d07361a481cf042604a40f5820b0e4a191c18d8297039a151431a41eb83d6172c39281cf042618d4262865d0e4e15cc1228bc3048e42e4500424788061a4c11688d710b6232c1d08550848b07ac10581e70dba1c943238129039e0c641b692dd039a22fc10985a112562374acb894312d2178cad2896683d7073c09487250c8e0c641b681cd042618d42629055217248ec35a41cfa0aa07ac5658245098a082c98087f30eb207ac0e786350e4a18fc393857320aa42e45cc84030e6e1cd41ba85950fda25742aa41eb848a082c262947103d650ec55e41eb848a082c0f381cf0c6a1c9431f961f0b2a1cd456a41cf848a18d4201870904160bec392865d0e4e15cc82a8349039e50ec0f585cb0dba079c5678685157a12a41d6925d05762d04435852b111607fc8e982471ece0fdc4f141eb848a073c82a8aca839f50ec262820b26021fcc3ac87f104620a6c31a87250cba191431f87270ae6415489b84030e120c7436f84a90fda4d3c3ef859903d616545b08b25172249441f381ce863b2d2c5a786850959091617c820b0c6a091418e83db05360d242a2d43b20aa26fc2e585450dda154c3f689b48aa721641bc89b48a8b2f0c4c543db87b60d2417c898c87b716642ca820b05360d2482a89bf0dba172c392865d182e27044dd854507b629422a2c709136a41b435f431d8692265a122c34920aa26fc31a87250c7e09144cd87350b2a2f0ca1d8994848b18d4201820b0e4a18fc393857306920a6c12289cd0e6e1cd41ba897d0b2a24749058105243909161a489c7069241544df86350806082c392863f0e6e1cd41ba859517860914344943b12f1091614d834920aa26fc2e587250cba50ec3848979122608d4845920a84170bec1a4898505f6298c31a812905f61314392865d0c8e415438484032876091410981cd06320db418e86850a8a296451889d7041624da2a2c545178646143768a348a8b168449c431d94b628dc4ed893b0dda42c2122c2fb048a29a2151c7350b2a2f0a122d43b0c6a0bec82a824514ca0bec52b85cb04621c2417d87250cba18fc36d8ab310b61fb42ca82f90e6a28cc537829f0d7d091617d8a408417172c11685a1203104a609482a302060bec26287250cba1c9c2b9905521ee0d241058985149629a4532824504260c7453742458b961a1444b8a5f0a76295ca6383ad167e2b9c42d882304890c7615182fb0e4a190431f870d28760c72105c55302530a8c82a90f707ea14ac08182fb098a1c9431f83490a8a165439a90b903fe04a4105860d137a0ff44c0460d898a43dc393812921721c94323857320aa0d242d08757136a2d2c4ad860d28e22af23abc6df298e12a442c885f1076439c26783ad137e2594980860d159515162a2834920aa0a8c29587272172131487b81290eae0bec0ff83f5020615cc17c83fd1302100c2aa885f0eb2439c46693011322425435a8213159526465a78a8d157a256c986821293032d145be8b81075a079c7b88f690d46240e1c38f548a8b0d2482a82a30a561c9c85c84c521ee04a43ab87250c7e191c17d81ff026604f4081860d05f215140d58737072a082c14289910d6a270c84a8abc8eaf26fc4de90951369149e0ea81fc863b1cdc1b98735063a02e41ba85c302564744835420b8426131487b812920aa2d54543820b064208c498087f1226e0a6c87681eb1715082e56e820b15910a8ea1d82a3168a149c2ca82a30eae154a18ec73706ea447c05c812b003a006c18e48e1835617123abc4c521ee04a417c9055069226f45498b7d170226ac1d68213204e1a14376886b11861cc22a9c2fb14c50a8e293859505f2040c17d83490546154c4c287270ae62384201855510b20d2482a89bf0b961b743ab898d136a0a6437683788eaf1c9c2b988e1080615541a49055137e1c9431f8213150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x521c9c892b502c211442df869b090610540508a3f03862f3c72041c392fa032478a8f0b1e42070c78b4a3f813a2f3c79047878fa6034c1a182f500ca163c00a82b909861e1c71e8deb05f6308451f81cb02660e247708fa302fa2a1a51fcd69185637ac71e84c31e3205544be8a3f180930866f58149027a2f6478c8ee102ca25f2602c16b1d311e1e1fe87d300ca138400a80d30572130c3c38c2313222e24099898390d2029402480c90f121dc4a0189828f0f1f4c032801501a6130c0a4813d0f0d2fd60bb8ea08e772df47a18e7f1e1e088c39d4a87905e25b23e9ca870686034c1c382fb00ca13542c787d2979f2f0c06c47d3852a2f3c16a879f0e1e1f4c9ee4bcf859223a439b879e8553085497f82a905a92a1e069834307de0e1c03282fb09c213542c7829504be01bc16a8a870f3d0c060268300950f1cdc3268978947f14e451b4991983e1a845e749838d423eba3c3c869171600165c4800518590d366aa86a11aad064e4c5899102e205b46c94065802a034c2618065032655841a68bf523fa2a1c36484af02be057416a93f5039607bc1c98389130628fc5c4878718452fd61fc80d3032655845fa8c05095e12c417d8c2097eb064c069834d187e07bc5fa898318092fd60698193069a01940af8c41002a0ae42618bf49307260c8574c41869a034c12f8c3e950f01bc1a680d323fa12cc25a8a87149130fe16a86c918091e1e61687871f6a3e647d18e990e3e060c4b64c2b811a02646f5478798561dbc3c392ad187b1a8475040cba55a032c07f8e9a987305dc74c4c2f8f061e243bb877127e61244a0b4c2d9bd61a846f94c2b8d4250647dd4c239ade1a846b44495892e125457441938326308c8f082fb25ee47f42578c209847064c8f082fb01a6301429c84b1184324b43cf4c1f983e025404e8d68983f354404c8f1894fb29f46e0808d1aa1024e60f80931841297652e8dca812702640498d3a984335540468dca983f025404e808f1a8130766e586a11ba5064e06981930686057a52eca5d1e61305e0b5816f1be12df671586a11c61064e069834302b22df414a819327212df65be806501a60fe400a82b909860a545facbbd17b349ec93b8dea979f3c840018e4097871844aec4bbd9712000c5c5cf190d423c825c4ce410d4238f25bec3431693034c4efc9df09e12c465888b239b8239dc0c28f1e9623534c591480d901a05ac74b4a7d812a023c69e4a2f9e4239046f980051dd1277e1df9164872f1bcc588406587fa019200ac2fb002a0ff41cb492d83960e24af44397925a277c00a83970c4a136c8fc91e101b21d0c50c828713890e5e496801506860bae03c90eb0d2e1b2406982d5072e0fc430382eb28dd014e36286c300a657124efc065002924b600a83fd002a0fdc91347fb9c5638740b58d8e8ff324a44cf449f81fa29f2146c92d13e1051e0488dca80cb034c1fb84f0802b0a1406984c3093e1fe443480650d460ae44f189d7012e029406487890ee22ddc00a824b15920b3c3538fd680cb1a8c51781470292127c3fc828510d2034c15c84c313ae029406487890f161ff403286a70052402c7eb8ec10e3e03dc195828d0ff5019635382b90986034c24f89d70ff20a1443480a501921e2c3fe8a2f028e05248058fd70e3e0cac14680648ff700c414590c680cb127c51782b90986034c72e87f91dfa029406487830eee349c69282871396277c7f984b5095e019407781971c211fe6517849f01a604cc098812f0d460ae426189e313ae1a9c04b8fd720161c7c126832b0ff21fec3c38771254e0322517c49f01a6130c3519065057228bc4eb4af19b722b9e0b58e6e800f18d400382d4905b39746c38ec11fe605b44164add9cba40349ff8ec095931a9c7b94ab781a22e249744521946e02c425780ed244e069429048f59cb6395c71b8101006a17e447a90c8956706a4b084aad85de03c2521c0cb018603fc7634a35805e3682484c24b1211246e305891a9393024404b8d3a893f0d0c24f497d81fa5014065449f81a6290c2c684a312fa27bc03c869b093d25f61fc8a430b1a128c4be89af07e6489a4d7d03700f125f606989c902aa290c2c684a308a2160c2c782b9098611cc23589af146a2ab43518e871e5a374c6ab809112f92ab63518e30946b130c04d8a3500061a8c532ce231cbe364472c816b0a0650da51ac4c3145e28d40d585c50c561e7a51ac6a314ca36444e98a34935f034c0aa8285135e0e524bec24d008e25f2544c17302d63b32543d447004a074c16a4a358136397c6c88e51020228d253ec0ff01ee3a02538c0f90202387a532cd91008e351a4e9c16b02e23ad24e4ca430b1a128c069813d13de0fb41fc86c30d921b1403c956d2c1e40dca1084730d46034c36482d50572130c17a80071492272402280749393274c517809b1c4e397c71c8d9102ca04044e44a49a90e01bc85749d39e22374c04889d294870fe451fc0d307e613c2416c0fd20ea20b251bc0b101e1272613b89c8946b09e44e44a31834642d2517c09b000703f400149ef87e60fe427649e38d4e361a4efc0d3029230124edc0d90e862a723cfca810f3d275e3538e5c93a738c439d8e86937729f453749b78c82194422449b384be01d24d5c65b0ace51224d3d2230049266e3758bd8932b1abc5a749939b863b440bb8e789323) (ReplayFast.packedGroup 6 0x58c76045818c82194c9ac826a842f085c2c08aa122b528d60bc8e009423072c0da82f925d5237e35088de941328245088a351f4d23169a988c50d4633325c5d06517152ede78081631d912ec62c3944897533bec0b18ebe941f283c77b81631d692c961258f06943b2a2450e8daa9623068c92a48378c8e20da585c149089d2ade4908f56952b56c42b3812094cb157c2c94a53824655f2524c445029e26da521c60728de075c83144458c8219442224a3f8c82194422649a7a65e04944d34a3584f63df205dc6c70d8a02ea511c0a901e107be0f7802492f325442488954824304842b289790d9525f6018897c943b05bc70b42178b0239c20e9c1d3042d1db63b69070941f059c0b68e7494132874508489787de225a4f7c40d291101fe7db8e3d1bd635a47d8807f1d3126be320865304dd096612c82630cb52676592849115fd2646320865304d9262e38793ee9313191490749838c7e578a1ded0af077925163098611161524ee118937a877b0ef4012491f9dc230e46f5442381a24f7c5f64265928a2a5454e84231505096e132825a921f243c191891e921b00a407e90c880fb01f413b82791f0d09860ab826102b1110e5db8443176123de4fe8a0914461184507473b81fa32e223dc01b0e75032ea0492ab0195024e48688f680af1c3c04980572c32515a02bc01101261b2c05c81a900ae4ec455982b308f624ea4bec0351469251e4a3816702c63a5a4a3cedf02da399a4a2c929131124fe2e1847b27f10b9626c82e492673c1c79289211e71243604d8c1e91ef307c04f80971aa90bc60eb82f1056d23d65828ba9137d2236000826717b6331c66a892119311f566e987d51d0d0c0677e8ec11c223f5c1808ff290a73b040b68ff2905b4a8474347fd92fa4a8475582bf1d1d1f560c18f36841324cc4a3893f121a251430582088fa7274c70847898136023c6ea8df30bbe37a23c3cebb1d96177c74646fb92a21bec4b14441a72216fc95a41938326110239dc01f02551bee2bc896c8def00a40168e528d8712d425895c68bcf0134a9740bb8176426a029c03100a514866da816b1cd913b60b98d9289b7026c5ec44418882262c6d681831cc9051e0a38bd88907058c0b6816f1de90ede6d186a51b550cae05293ac85574f7c3654147813e051a154ce7f1c563c9478387b31e1d034629381fd019717643654081849226fa032c1eb0255014e019802f1b2d005660d8f04800f01942c78015000e014c001870f0102065c17a8ab701d9001e032858f000e005617d879e800f014c069806500060aa406881330292001c2c685830b1e005417d81cb24c6032c5c48e3d1a8638941fb882f11ee10ac71d40cb89860ae400a80070006032c3c6885300ca0344099858f24c6072c17d82f50b0615cc1c4882f150e0aac07f80d90a622a745c28ad30dee1bec175c4ab18a10aae7718e9b02f23e92154c58d09460fcc23989af09d90346032858f05f61e7c040c00706860e54069805306ea4e4423a815480f33c6477081631d31014e032858d01a6014c154808113de128c36186c90d8a01e452990368103014c1548065026605240a580070006005406982b909860bd40e580ed003e028415580d107ee0f0c5c48c232522032461582430f121dc404042a980a6072c069806505ea04cc00380030b1e005426182fb150e20bc1548d8b1bda36646d780a5285e44aa154c01500ca163c003805303960bec5438133071207ce0f98edf0306399a0f9c17d02ee3a5a040cb7700ce011c6d7405380ca163c17d879f002a01942c7800706860bec1ca82f506de014c1fd83ed2ada20bc3c586890fa5014e003800300ca163c00a80d30572130c5ec808109da034436484af00f20d0c17a82fb05aa03c41ca8bbd06ea0bac543862503e6179c85780530e662c42040c015000e2f6406982b909860fdc5de4007800601942c6858301a60d0c17a8393070e0aa4195800707e6128c14a84ed111a01e404095e88657034c14a94870656055402b919b215e044c91383b700490cae069804f1492097c913878705a9001e069834305ea0e4c154838705f6000c032858d0b06163c15c84c3000e13b406884b3095e01e439c80f12bd243ac2df8161036a0fa409e80930e7618948fc8294800f0bec032858f0f3e0e4c24180930686034c0aa806509b60e1c17d82f5000616342c1858f0572130c29083f721d6001c1958161037a0fac39dc82f0faa1cec416897d11ea088c71b47d581261a843ea897d14ca124458347d58d420d345be8c1d185e290a3e9cb9f153a1f54569478b905e2862195c70f0752000405c83eb0655120e03284db070e0e4c17d80d306860bd400185830b1e04f414a83eb04be2674241879e8f0f0edca234483865606d4a5f80f0865746c4af441c3844e088c7a6400387f21f4c17a80650b1e00540e182fb0006072c09983891dc23e8c29c8a8702f203cc74c4003802a1f4c0e1832b01a638f415c84c3183e000c78c432b81a61f4c00a81c31c7a0d0c7cc878700ca163415c8149027a4a3478c8ee10486414417d878b0ffa20bc19541c38fa60194270801501a60ae426181c3090604cc1fe8c2313062e22241c3fd0386034c3e980150572130c4c841c38f0e1f4c069834305ea0194270858d0b1e00542618149251a0bec1fe83ef0f3e47e415c956d000e)) (q (ReplayFast.packedGroup 6 0x141fc858d0bf30fd426dd4c10e6d0d4633e826c828f136c0a343019bb6115c7bc400586a200142a0412984be17ba002c70106a200142fc81290f66316c43885b301120fe448f91b506021bde5ec86f702ca2b9a37bcdb902c6368a180c00506a217e43d9812918b621c42d9808907ea0a5448f83f907de0be44be821b070e090c38787370c920bec9cd81550dee097c154895d1c22023c180495d838624fc07c90c9011e363c4bd8de0927f3abc7498e1d1b463a2c13d80fd011e43f248fc979070e064a438c3872bd104a6094870f0b6e0dd42c9873702b2192417d939a8f6717e41a883f9000a04a4931870f18ae0e54399837506e60ff417d9243058a2e2c1fa8869273605640aa85930ab615749c885b30d96136c43881eb0dee01d4121825b18a61a8c8b68ac91fae3b043d989d68bf30e4c2fc47618ec239bc6dc81831de11d863b08a351b451d860be81771d5d17e61a891b50396316c17c821b07fa0fbc1fa83f9000a04a4931876110d2150c2d9808910e2312c2fc83db87b6247a2fcc5f9062205240a0898b11be1a8c048916d1d823ffc4eb822112b9237e7cc8fab17121c7c266895e8bf30134046888f1d323ee47cc8fb11ef6029c2fc929712ea0c94566488f8d4645b44d68fd690e325e435086a717ea37ca3fcd06f27a11d8612383fd0b1f164c5d44351800a000c1a884e309aa160c29f858f0d7f585417e467b911e03622c7c70f03960dd40aa82fd2af2110432487b503690d4629f800306a21d842c0c37305f90e462148b0686a314fc002835102b2056c001870f06ea0bf4abc84410c920e421a8c1cb06a10f6e35181771d810d461c4876080fb01f45f64079971621a40b1807905931a9c61e4079971601e4351887080fb4ce42f882c9238d0016624807d0a8250ec002431198461a8c4f1400580fa0fe400283fd0a82138c4c58c5709b21c3c1a8949507b624fcac386fb01a6050c18843db800a0d44a4a807d07f20ff443481431716307c543435180fa0fe400283fd0a82138c43491b507ea05842df80d3028605345c5809307b62d9c931834705fa0b5cabc93b7010e18fc00d94a906a22c94286c6a31d810f6e002807d07f215040a180d318ae1c3c1ba83918a1a06d21a8d5b7179e267447c8ad70ff10016624800484c320bc583849116590016002807d0a82163c130432b8d4e237a130c07d000a0fe462b854109aa1c3c00185830296054c130832b18b20ff4543831186a21b2c188961503d6020a195c0930a82130c0b083fd10d22e2c195894684c300140a5807d07f2098462c86be84c3001403e83f90a82000c62b84d50e1e4a94002814b06ea06d2002c00507220982002c07d0a821604391863f0e6e2ef433d83db09860fe41fe80050b860fbca7e8a6a800b05840d9800486a30d445c5458187f21602002c8691716283c3518004941f2e2c26d8869145e0cac4eb45818b0201f43b0838502ae0dcc9c880f30d7f1afc54347618e6e57a432693f88b03000c261807d02c2583c25181cb02ae11041ba8347036a01d41f783fd05fa4b5c00d886917160b5c1fa8bfd09b638cc19585810ec1251e5c485818d46275a1a8c9470d46283a03ec07d02a231241a88581185e128a2c0c58100fa1c3c1688c57273516062c08c0527f116064c082470b012606380898a8b0301f40a183510b02525437d80790d462bc438088708b0301f42728351292a050c0a68c1d1302091c2c04981954225422c0c07d09ca2604ac3814d183a034c26c8351063e292c57d85d3118a16049e98609133e21844f84afbab0e1bec60e95e90b2a1c3c36582970622585457d4c1d8d4e109a57dca4b15562c1c57c8af513e22a0c36c84ab0de62bea4c0c07d06a252542e1898112f210740a1808b189d0d4603e870f2c1e16dc251853f18ae0ff40a883511753445c4c5c98b18710d461a8939a964b109c7708d6926de3a62578c70117152b6666886a71a4114866e3852102ca058c6cf46bf8d7e313c6108c2b15e12a8660e86a717523d0203ecc41185e01f24c5c6a7187d01f66248c4115b2052c2e1855b0ae6128c0a9898b011201f2438caa110d101f61a1834718b631442e185430e1e2c9462e87010126315c3878869189600bc02682f907021b2c8da88710c6a01f262ecd691c7a432c7704b258126315c78c8e2b1dae355436580a5252e471c5924c5b85f203ca4c5cc4112f22b640a584a318ae262c0448c4e98b3262c62bc3fd118931465ec8c1f15e12b661c78ad904c3098414a4ad998820e3c251808918a2055c1a3834300ea006c00c804507de0fd40fb80ef0dee1c044be8b8b10d2312cab682f909b6307c10c838118a601f68b6807d04421ddc9ec8ad91c39314e7dc8e9903864f62628c08912f2055c1a38075003203bc627c6a70d7d312e6f586a31c21307e6158c1e98833104624c347052931060e5853f0b6e31042208c4902ad31060e5853f0b6e0dd4b0787370c7e0ff46208c49848e164a3b0c4a3171203f446f8fb11eae3dec3b08fb891bf237c1464c41836a128c391911718720a3450482f928b930fe3508fba98733ed4351900a985f561c1c095e8985705940b186a71b4530863538bd88d7f1afc60fcc1f02ca058c6cc4c1f9b8205dc73b4c1d9d3a3c747724c058c9a2f6e1c0873697b339fc6e581771dad2ef61c287369543) (q (ReplayFast.packedGroup 6 0x4e409b87270cfe070c1fc826485431b2c189944884cb16cc00281ab0541070e00a80050e6606ac055870f0946170c52988c5113e26ac172960680af001400a8139026e1c9c38784e509b201f40e993cd0a5643ac39b86490d361b2c25183ef27aa0b2c0968a5300ae25f41ca828505f218d413282a903863fcc7eb90051ee63b047a18d8702da094448841c3866625f40e1834d072203e489143919d16353475b89211d490aa634d84a321d609940b085b70742223c1548fd71ee609446c342a98d36128c19981c305520d3486480f927a63afa1a6c9330699074e00a80050e02074a179c8f9046a0a320e9c4d909ca1c3c99c813703a61cdc1799383135d0bce26c86cb27aa0e1c13341d38c9223a4365812985a64aaa00ac12908820ff40028129027a0052029d44705a900561fc80530a8200540018580802b17e40298541000616040948053000a458c2a0812f027642e41fc81d300a24f3487582f32bd216cc09183f5105e2a1c22183950846214c4d9801485e704bc96c825f0729074e00281ab07f217e40298541098600140d590eb07f206540b0812900a24f3409d91632172044c00183bd07ea130439b82fd05ae0bcc0e9882f0886109c1c892a10ffa027476043919cc639741c88e54884f20b45be43bda5b207c41de412980a604a423083f9084d11862c68540884f278c09442618a1a3a62094c0530a8250ec23080530a8204a41fc80050e1e09841b9919b101a16cc44b815d258a1184029800504c2466c1fc880d112e1504387812906e616cc0ae84d70fa6057c1a38383105e1e2c4e28b07050e109a406c7d300a60fe4230800504c2466c9e685c30abe057c1c183fd09b6312c4178a872b561e2a3fdc67728911f4e1c4826188c209842d995e884c31fec02990eb07fa11841fc8005279a45f44178a87084609843e980d90c222e7a3fdc05321d60ff4230812907f200149e683f50e6e18fc34d8b31207e20bc543878b08861fec7f98e1103063b023fdc8f90d4e0e4c1ae8fa888c3014c2a0943b0b6e04a45638053000a06ac2df85950a5620bc569826121d623dc11a8461165a2e7c3198b6882530014091812900a615042e1869b16e2000c17e47d58d421a9c7d047879a6e1a8469044238faa1a8452e405387f2014a210ca19141a15e44f8432b92362462154c9c30c16299a029c70100a5057605b800300c904a608b800480a70014195813d02520aa4029837306de4564195844102ba00149e684210aca16cc09d91f7023a0a541f7897d048e1c3c5c5814713160bec21183f51c661fec6258787123e237a3fdc6a7185a1a845c489351f423ecc22b8a3c892b08848b6442186de1ccc24a80048553014c1b9836f0e660d548ac832b088200140288247025205749e681030e1e29941fa916326720aa42b285b30ace0474ad891b507de096c10d897d074e38cc012823903b6196c14b82631716051c4c584211896283c3c3c7fb02d603f47608e990b1f08a4891442193f225e447c899d051a1c2c11a904f0fe212b42108ae915062bd43d98b00855345641238053070e163a029c32b088204a40ae8005279a43acaf4873705f2086c2d9855f0c7e014c1fa94c080a701441fa813b22c640fc8e28395048626cc71980150552014c3fd87d3127e05b40b5897b1f0d014e029892b12ba3fcc7c8827b1c2100564bc88f9133a0a341ae86a1002a274c70444db97161e1c4bc432b8252057400289d70abe0cac3f284da8657275c002855f02ba1f948ac89d70b6646d400293cd05f2086c094919b02ba157c123815f071a2e2c4c5832b1896283c3e986a31019283e4ad896d0af625424ebc129054126861c1815e8fcb0e040af47b386c61f92150c0050b8657a434d836f05411e1e3538c2d0d4205ac7504615a336121a24ac5c30543017c1f78475090d04a60ae800503561cdc09487b3027601cc9264129800a268409e8247000a268402893cd035216fc0d590eb07de25f439b863f0b6e05840ae915907ea155488b82f90276458c09489b30436090c71982fb05420aa44ae900a854312544ce95b70f0e0a8407c90c90c2a07947ba49a1800a06ac39b863f0b6e05748ac8555048e0a542c9893d868e057a2aac58f0e4a04fc39143a1937e0e842aa426593f20a3447c899d2b6e08d44e18265125226841ab8ae488c32be45748b0108c22bd2447cac515822b342308ab482bb00140ca812f02ba0e2426dd5e90e6e157c960415d871200140ca95e90b6658fc39b864f0c7e1594875870f07ea17ac098812f05f2086c1c9826d06220bec068832b1896011c4478fb91f562adc7cc400587f205742a080050e1e275c49e8441141e01cc14a8c5705f60fbc9cd83f509b628440a98587072a170c3998486942353045ed815889b70e240a484da941f1044901493d82ba15044eb80050e1e283c2e195e9081a24f462b838905f60e049cd8154927b0a5433e83f5089124d67ad86a11ead242e49e890b064a24d2507c58713c70fd422349d782ba150438789d708820dd439b86491421275e00283750e6e1ece1fa844e82bb0fe400290d10f66170c0ae840d0d3611041f7848693934474543415d800a163486887b30b861a6c4e48157177a05724e4c3f909ca111a1c2c157070a05724bac6c70d8a45aa4afca3b1745247e95b892a90e3026c4e447b386ea) (ReplayFast.packedGroup 6 0x55c455547f5a8d20d6c3fa405b80f6016a406d02d11c91ff651c835f286a439c467818d11b623923fcc2f915311f961238bac8fa72b3c1b089688f3b0ccc1b484228dd3160c0de4655965e1cfc59644439b9e110c764816b1c2913061fc88c483e707cc26046438c861954224452381b20ce457744ef87320f4a276c52309de30440b784ec8593026c864426185920982071c0a701c51afe29c853d069619fe59c80d88cf712dc81e4679811e514a05ac6c9016918d61ab888889b703f426d45f98b1a56ea2f9d1e729b1178e04c907e8a47040c29144e786b6139a2dfc7092ab115f608085368ae323ec818456182022a8a071c0f901c515562cf879c8a8b20bc915450d81fa29c2207c40f2bc10a0e1b18282810b026404244e18db219e226dc0950ac5136632c90f089af2cbc2488b0889ab2e1c39f8b848983379c6cc81791b5d118639f8b528897112c54f444382de05cc6d34427ac6a3d1a211c96d12c615dc4ad43db975a2c242bd8b54877b26e4a7243a194321cfc50d439181b22dbc456438b960e1cfc5844385a5da0a1c199c33314010d360268bf2866728342bb8a188657271c1438a1a86033ef4374900c85cb1cfc4b742cd8b8a172420b93f8856f023c04d8dee855715144e342a1841240246c4842b20010a265b09285173100564a2801484cb2c2457c859915e908261048d8108523612104c42d085e3ff2101c117024617120ecc32706422aba0e9d3df056e076413441bda1464fe2002cac50af22b4a001c005206e000a03fc07f176e05a40b78e7080ff3b64741817b1e8d005658a8b0e800701fc2a08003000a0054a4a9609144500560de800309c6139400291db00fe00541fe81d301120a5499c91f30555074e1ba959a837b0e4c00ac07f0a8250ec1fc800500060994a4a807f037a0ff40448014837b0ff400282650112000ca4a807f025a08220aec1d3200501fe00287350e1e000c32482fb20de14fc06a405785f60352001c003000a1c3c39c873525de19249744003800a000c1c3873880070014001815d00fe015c1fe939105c901fe002903700fe015c0de89c90a8106f61fc800300ae4a5400291db00fe05740a3854107fa25e42618b8b0cf62b7203fc3f9000a40dc00192b502ba01fc38082e480ff0574002903700064ad40a391db07de25f439a86490c9a18fc39c80570e1e01fc028813b027a1c941b7837313020ff410d8b8b128e02e401480fd025645e44a183f52192530415089790512080c7bd407f82ba001481b8003256a051c8ed873906aa015c123836f06e60ff45c5894710d254b403f892512ae25644a48889128101fe0ae8005206e000c95a814723b6015c39c83ef06e60ff44a38b8b01fa00a410d897d128624ac864828904060c047bd407d83e217ca02bc00300ae583c95a4057839600141ba81bc8007015c0018461059900561728a868007001400a80031f8e03ca001c005206e005402b800300fa01fc002808923b615041fe829509c20d2499c82ab905e2a1c22182aa80ff01f4001893d052901f6002800307161ce2001c0570a820ff4001801500ae01f42c186be80fb0574261800507de00540ab917d07f201f45c584db15ba1a8c03f420984122a1a172c1c30d460aae50e8f4a841321a410483db18950aa67d786a71ffd0996002960906ea072c13280052c1206e40dd80f10032021a132ca372b35015e17d80050e6a015c1fa826484df069c8be42658c9a18fc1fc844883870aa4591407d90e229f202bc0050e721cd431f864f038601f41328057048e0dbc1b983830e1e19242c98295023a1584155826e84cb001439c807d0716268203ec07d000a40dc25181c30e720dd48be815d16220fbc3808b8b09b6099403f407d8386001439a82cd23b61ce41aa836f06e60dd409f864f0c7e09b438083f5207e01f2166c0050e7205743f242a9982e534474f42a19262248c2bd892684cb312c3518a8884131a843538fbd1d4206146f941d388be383a0e1c00502ba21b40aa415d800a0e2439c4057800a1ce402b87350c921c3c00a81c306de0dcc0e9815f09aa160c0ae86ca83a7001443641c3800a1cd402b864d026645e44964057800a1ce402b838102a9015e02b80050e6a193426a85711259015e00283850e710056b058005800a005409a8057000a005409c81ab87ea0fe422341218afa3c4a03ec91f1256178c104832b045a2594572896680af001400a813500ae15041fc8005002a136403e85bf07de466c2d985bf0d36225c53581ab0e6d01f600a8005027201f4ad88005002a015c03e84d90ace3fb438786cb25664d0203ec00500fa1924090873680fb005426c80050e1e1b2c09b807c83571c3c39982a080fb005426c84e5000a1c3c1fe85c30356065439b863f0c9e40fc03e826f249901f616680ca80af001400a8135000a015c0d4919a80af005400280ab00ae1c3c03e869b0b660fe41f78897090e0e943fc407d802a0014055805701aa04e438783f507de2a54002807d024306ac2e1407d802a0014055805701aa04dc39b83ef0c7e1934324807d002a001405580d50e1e0fd42518121052a0ff42aa407d8e6e193c31f82d304dd015e002801501561c3c26c8057143e1b2c03e869b0b661cdc1898ab280fb0014a2b80578e0200540698057070e005400281d30e1e139426c807d00ae)))) (q (q (ReplayFast.packedGroup 6 0x2e7a0e9c05302b2266451785950b6a074c1c88707019a015a12ac32b04a91c1e3ae815914460e440ad8707147a40f2383c3db251a1c1c0da475d82b20e440ad86ff07b60bec5118c0d0e0f0d54322873f10da2d3a322cb69165a1d74465882b118e1c1c2518b6916a62cb45d28b07153a29b437584a72c0a29342488d1d0a06313203ec67700f9107620e807483a728bc2da805302b22664511815b27f2033c8e69079181a4bdc1c3864503a6227a538cad3160e28649338b9694d7056c0398bab12361d0430d4a5d94a6056252cc37102b6056495a82f520f606d2529c2f517f528be02985c5059a15ac51784bf0722015c0ac4a45859a0e442b58a3d897e015a517c2cd13df0be450f45638ad612fc0ac82cd147912d6584852d1505014e25a80530406057c05585630b8a17044708ab3145e445c20f8a3d07220bec4f74a3f958a2b4c2bb8abc93df11440b0858f13dd28f617a80d4945f158c2e084510b8a0584029815f0156080c55988e1096a040c069858f1332252420f89ef85c237d494c8d7092932eac002877312360a6c39f844b06b623f230dc2f901b1158e2b189270c35239ea74815e8ac712d410192f70b1e014c08c88e713321724228820305c2158a473c75b05f20dfa25ac053145e07bc25a85c1222e27bc20683f323b112d608c85c90aca1c4451782030206165425a894903de239a25ac4b512d928be029815f0156080c081861b0b8228bc06a4a3b95a629b45d6829b06be23f2517c9df077e27ba4efcbab000a1dcc210891b05360d7c4be417193ae05c44f14949894247da0c7c96d16d22eb45d28a9d0d0a037c8299427031d186e2ca8053040604642e4899908a2040c243837f05c21c7c2b1d19b1e463f046fa8d71012a040430d8562890f121c4b6456d87e62522243cb6915a629b45d68a190dd615b2048cad5064629ba029c1030b2a080c09a8053012217142e081a9090e1ff63fe892785f60bd41c847fd85ea001c17d892701b1121e51789df143e445c2c78333143a28e430a87fd0d32121a51cc577146b13545c047fd95a62eb417c87fc890f10341f5848693bf277c517c0731756445c002842103de0d7c48d8773053625f639f88fd970a0a4c5b4477394da298c2bc8a4a812325f42b3809088770bec35740918122014c4be81190b92159438881350406040c2ca8a1f11fa163c50e8615087612043b98a1192de25b44f6c73f12d11dce2c7877305f20b841bf8d448caf29b4537873f14d110ee08c871108760fac32b458f93da163c193912693db29b45208325130923f650788e70969163e4e2832115a502464be80910acf0bec50f425b85f60e42048c11912fa01cc50780530b92159c09a8203020616540488a1d13c6163c34c825b11cf28742bd838b1605163e50e858f0c2b391c26384c91c89163e4a485c8812304644be8073141e172410181030b2a275c4f180910d3205c412dcad314322eb45ba856c82e315ec1918aaa812301cc101897d13ae278c0298a1f0232283c2b38711026a040c12c825b0c2a4ec41f589ab0b1e0fc4508933902e227b4048882d11fa03944734615823217242b38614911f1abc4478abd064a26d250fc0d90d6f1abc35b497d826a25722f7c94b12da0c8c49c405380a617044ab84718942445a029c1190b92014c250916280a704642e4846b0ace1594101895707e60e9c238871128b204d4028807304b2096c50783fb0bde014c3b9897d0122163c50ecb5513f311845a7458f898e13246c68e2902d6386a048ce33012227e47938f9b1fba14342c749f993ae278c4fc8a119c5a133479d49f993da20b426683231c7e397c3518ba493db3ae40b58e0a93c729b42bd8a4a93af2d4c55e832314ad10fe0e0843e93330be43ad41c19332070221fced91e8a3a0c4338f3f1e7a029c21f848b12fd274e76d81791d091dde0278c1525290ade780900f1d92274c80341c1856e07043d187770f1e275ca97927900163bfc77c81e91ce1275e6dd8e131b4e38344e9c0a703d127260d285c493570be451b436b834642d4058836b2b8d26860b09495088526768ac875a9333040407c8ec28edb02543b6498186be413a226c67d131242ec226823d04724352361c6c309d525ee0e986ca92f3104420b84a291ab2354251447188e217224aec4b109d5026e4cc832714890246048809b011e37b2048cf1b012237320b8c16d02e236924acc6d70daa1b6452c495787e604d4278456d853615b24a4c3eb0c2925164a2894f06d227b24a2c3612c79246648c911690cf3a0c79f85031e891eb638587ac87930f248d5456b8ade15ac20b85c88c37466c3b988671be912d65b48ad3175a2864375856d052e1b2a259c2270c350b3625882cd0ad507be8fe80d320761b2425a84b302be0b5402881ee92832e1c5d5857716aa034c1df84f0927f302c5d64933a67a2b52498cdd103063a12496c73d11b7236c5d64927974e14b454c4925845208941108f4e92470db40dc491f800210bc2148be692372e945c085791605246600083a900e628fa488d0272b060b1a002c005155523ee7278f3327d63ac247bc96d1272252c48b866f046208ca35bc6b716a923a639e896e91bf237c0b6816b1c09237e75881711b4d236e2968a9c911f1abc5a94889ab3e256a438cb93075a2c0a436c57b1605214e36c8a56905b) (ReplayFast.packedGroup 6 0x80c0618161009e002c88b811d0672076c0878fd91e5204040e287a7221e51547e783eb036a41ec75384ff14f1043e4dd893303a6043a0edc6af222e044c08181db201e043c12a900109960354730425587d6401c28189ab1d91080e261811d00e60efc22381c187f6267208ec0c302c2013c081800b023a076c13282031fb207047944203884228ec2bc8a3483b7277c7ef411d821e047449989bb03a70c8c49f411d82c204747a3900f038304040e287a7221e06a63ad86f50a6d04760028773064628ec21040c3818603960f785668187013c18e81030016030c50f80e500e6057c243949505f21344285837f0e3e3f12072d1171fbe403c2f789d7021e0394ae38e610162132c76490010a060fac80340c3809e0c74081800b023a030c7ef891b17561bec002877305360d844be411d88f601cc33e815f0156427cac694a6818717bc08180c30d86039605596111341030e5d580050ee60a6c1b0832311f9013e08c804f25ee159a027c103009e002c0618a1d023a00742c780e5082e15a40d48345036b185420441a987d6128489040e581ca2b545d689c712de0f6c5aa86d72a0e266454f40e58b1e040c0da89991e52134407288f6823b040c061858f143a3f7c7ed84c91c96047406a40c38b1e130c8bc917b07fe105c4bc801d0eb63f546778fdb1e561bd48e688ff2b6e5704070857d07d60a6c4d188511fa224ec449959908aa19543a3404f8eb60bec00581030186013c00e84170ad2523c0e9817103520e7c0e083db16122e648128b54838306d47948fc9111203962d3817516d22b0459e8a5f01ca2bd20daca0f0b4e2da4aa18b3c82e317bc08785a701222eb2087cb6915820c8c52f404f8016030c0e0800b0eb6523c02781f10c464b62027d48d03520f1c0da85ef13ae013c08783da809f128c8009009009e20b2087c9d7021e05c42538b688383002c06181c10eb5074e0f8807d07ee4b620e0c4170ad212fc02b870302be0fec1f89391090906d67e58a1d1fbe131c7ed41a980e64ee40af410f93ae05c44f18b69172e2e9456986df0dd6172c34291a0818745e420b8979003a1d6c4ae91cd07d604d4a7182f922fa4bfc268837f1cfa2d7c7c68a8b13ee081c593405391fe013eadb83232b81007e268837f1f8900769a68b6b12de1694597400b8e4e002a007c0d9115a1d044ca400b803a003c2e285c10016266400f815902b6288c02981b3009e4a340e082e10e26559c09286c904a9014e4cc801f02b2288c005800f0b8211442e28161003a06d41b6805303b6163a029cfd91e5204047948df9011e043a00fc9990016003c2e084510b8a058400e820311c227240d482e11f863fd47998eb11c0a163c08081c5011e0ae43d2952f0f0a011c0618d7d026a393a005c00f0b82171400e85951332002c0ac815b2092288c03982e1003e070417d8052838305840d9847d1de63fd47588feb0a06104a029c00f003a26642e2800b02b2288c0da838700a504365c28b6916a62eb45d28b07153a1bcc5424053801e171400e85c11332002c0ac8a2320920b84228816100a604341f883dd13162e6c5678ba7174a2a6450a83850771043e7768df90bce3ca2086c41b03823d1474188670825014e2e084510b8a05841f98c03087d007e06c8391096a236c81d86cd0e7a2dac5c3809114c1002e2e084510b8a058410188e1139206a41708ff51e663ac47028101038a023ca9787a30016011c3c78d7d03d204d47f588fb1c9e132cafb400f803a150c8e2805302b2056c00f81d31446096c007903b019a015c1c840e1933e24a44e0400f82c2163c7768fd91e523a9c08081c5014e1e8c3d2878f0f3220240f480e1021e0d340868fcf053e37e400783eb03664a347e48fc3083e0d6c1d88bad138e2bb4537425b80a6056400f8a4503a7056c52e84110839007e02981d3003e076e81d825a803f076c2da805302b2074c37f815b238a007413985b51446165417092b5036a152c1c380d5003e158c10a8eed1fb23ca46fc8f8502020f3a2b1c3850121152e3228bac883736ec76c8ef91df6115c0e0427382b2288c37f91c527f24734251815b05c24ad40da838707ee4af44c581dd159e2e9453482731429076e0298159148a074e029815b00de05640e985b514a60dc495a8a590cb2106c1ca81b5019e06f4a86825f155a076a0e9c56300a7074c029825b238a046485a801d0a1713441bf8f331f8617bc8cd88de870b1cfc38e8acf14d20a4e43a8a1483a727bc029c119238a00743ad895d026a0be4268837f0dea130c7fa8f331afa040404a884d0a6d0076029815902b6074c38991c505021714511836d2ace41244d38125036a1b2400e928d04ab234c9e841d380a6056c2ca899903a6170412a911700e61354149894117590a4e1c88a3f05c22e3c1498a3913f10a4e1998693046a2e145b48ba5153a1bac1c2829f11ca22e414988cb0402081c2a58b9f095a1a64a5e8b9689ab13545d68a3916a909560ad8063207609f42c784d515aa2eb45d389c7153e198412a8a1a89ab163c26a87170e7e2b3c5b28b811532270425586eb053e0d6c11886390d56231caf844d5938a2da45698ba5153a1bac34287f484fb01cc5d5800505c210843498235125a036448d89df09aa0e2c225873f080615243768b690e62232c46487cd10fa29c4421827d0a16)) (q (ReplayFast.packedGroup 6 0x254c632404f800200b436386c50d82301c2ea85d9123201bc6478d2918e23284006810118aa1df49db93d90a060b5c68b821907e2031a00fc6c70d8a1b0460386410e52000418e85c519e234d46968919147e4bb4263832516a500760b086c70d8a1b046039117251a323c6948c7100fe304c00681010b820134228952e801756c4002c7270016001400e91c5063a045c86281591446248a00ec005001647145c7801d05024b740ac815b1446248c9c884ed12da25bc4b089631256250c37584ab0d260d9439888c9118e4294877895100e6007c19b82150846256c7c98d331d921b5c16c401f92da24e406186d9053233bc451401d800a4714005801d003e013c0698566809f3d1c08b815f05f6013c50f401fa01e3d1c080811f022e007c09a94951b123b2404a81c90f4a1e9c880910f17f2401c7a38d89012a3f7c03680c323362682036cd890486019c03680471c2a45f4957847f08f215b4150401fa01e057c7ef81172722007c061844306d6109a00fcf470202045c9c88e15011e07243d287f705fe090ca168329216a110c00f404f9cc2403c08084c32722385404781c90f4a1e1492a92ad1d910076002811f022e040c8e2800b003a525403e80d30846039404585f30eb60be438f804e81cb00148e2801d00fa034c09a91170016103425084472582550203ec00b000a471408b801d026a525403e80e5023e046c38980d511a6070426f844681cb040c5d586fb0ee6039408683271e563aa42f9816d08ea3f12086cb69160e2e1437584ab080615643ac88cd24de1082072c9c5137a15e44cf40919c0e3acc0b58f3480fb007409a800b048601f47ed8f2b1aea040404a81c90f4a44043eb85e3085e06a203ec01d000a046c03e809101a901f6002801d026a045c08f811b238a01f488b4091826a001411d90bd0bf251e41c3932e80fb0014a16810317561bec210836900fa01dc38f818e80fb2eac37d8369000a50b40488bab0d260da43b98005285a2e3c005810d090a0e8c01283eb09d2082403e84a515ea2a0c0728afe821b1a4c1b48773285a0fcc27484a5215e01f49e9871f16d22a74072c6eb123a081200ec005022e4714005815f01ca00747ed8f2b1c961324086810f1faa458c21e84f108462cf492a8ea90be6140c8be846f1fa1043e080809d03921e943c292ad24aa3aa2086c15f022e50b403990b50df64e442f940e582be00148e282fb01b203945a486b681cb01cc0f79116803b057c0028117238a007407292ed021e2d4c5d68b690dd62e140618103066649bc46390a529aa0434596410f864e298c2bb8a56809f0ccc5d6879d009d04369c89117001610342388485091218fc80840e5803a057c27883bf22c5030e4b68917064e24e200ec15f000a045c08191c5285a01cc88b86fb217e47bc210919b06aa0074048c71f009f2cb403d818e803b13c40af800b12ae0fac2424005821a002c002804f003a056403f8091017a056c0b0811d171e24cc88a89bb05361b6407280c31fb23ca46758eed038a1e8c3c785611d4e06b47e1835f16d613f427a88030fb20b0a061c93301ca08d488a89bb0db20a6c031810f05564a343378bd103ba079c144902f0185043e88a807317561cfc48d4091800a056c0ac800b009e0434048401d863a552400e4091821e04740b8407f837606dc1b88a22809f0014048800b009e3cac7ed81011fbe0014777807f02b605640898161038a1e9c887811d0eb6076c83d81b906e213520edc6f51fb6130c29b41a99faa0fcc7e5411da7ca552483d95928227040467794951d52058c053896d12de25844a589171272071436c84f904621e8c355936c809f01fc002858f2076013a03fc0050016044c086807f023a3f7a086c005012340ec2b3407f800a056c03781590016076c03f81a9000a002c0ed8f4702b201fc0b081c50f4e443c3d1878f201e0404089815b00e611443ad86f50a6e130c83d81b703720adc1aa837108de043480480910e7e1eaa03fd49500fe17ba0edc00b000a044c08e41a9982a288c1b88087037504760ad8a6b04f9044e0ad806f00e605649f29549124e41ec0898c151d523bbc7ef8f2b02c6283a089d07b182a1ddc27685ee81cb131450d40c394720472002c00505f61d6a027c2fb111d007e4f6896e800b030c0278b8f0206163c002801f126626ec155829b04620c343f790e7208e23043ad80e516d62eb45c384ab065a1b64a7a8ba1022615dc5aa4113a3ba404c14440e58b461cfc839401f8186163c0058fdf1fb6007c08980e50b1e287426480d51c950396061858f00163cac00f8161038a1e9c88784c300163cac7ed81010351007e061800b01ca163c081917d003e37ec4b78b2f00f6286a00fc58f090e1cf406c82f9003d0396061858f00163cac7ed8fdf000a107c027845101ca392c36184c9143903960559495026a58446ba91e7253237ea002c0c30b1e013c081800b000a24cc4dd82ab053608c418690e711820394196911481cb040c061804f0016001418e894906e24932002c58f02063f7c7ed8f2b175600143b9829b01ca05840e287a7221e445c26181011756108451d873d0a6d03967ef8005222e040c37d836111fa1cf406c82f90d8642d405596110be5030e07280c2823b2cf45aa85991689030e06181130406047403980d502bd074e4558b86823b) (q (ReplayFast.packedGroup 6 0xbe41c38b1d0352225c9c8860f02b106c625f81b126b2027c03989ae836306c425fc29500e106c600983f90a7e004c038838705f2027c9ac89af027a1b1c32088b50e4a1b142c981110352225c2da93908353192439b86410e4a0c6c170838b0caa124467f4071802612fc00083a900e202ee1fc844480e3004c1fc8071097e044c0098701017601cc25940bb813e00041d486c714920b52038c4bf00020ea4524809f26b2004c38088c5097e044c37a858700e204f417c83950a7a0fbc03080bb01e60dd40d888470b4606a2040c6530c8209a400083a90ba633b46688d37195225ac04044bf80260fe425f44c5849209345eb426b85aa09aa25fc0130a7e12fc462831a813f0e3404f42cf81fa03e460c409f80260fe416784bf013e00041d48445118a0c6c5da814d123e2c0a167c4bf013e285c04f8d3700020ea42e982cf12d62e4a18dc31b169d12fe3808012890f0004016800d01fa448a04fc151013d0c6e00085d310e109ae00083a90ba62c0c92b8bf6813f04fc00983f900261c0416780010752194432083ef02a6590c1c6806100261c0432080010752194c2e9809f04d6231447a86530c8209ac00083a90ba627045818b93173a2fdc1d685df03c61cec61b41a9800200b46488d231a7230d4655800d0d4206a2168cc79160a2eec4df4013802602ae1fd870280d70bec2c7401380264e0c00083a90d8219042ea85d90bae0b4409b80ab09aa0ae417b821d063603942228729026a56c40129117008a34846548beb19da32fc215806a8637004c09c82d1802600041d486510d82190425f84490636039486e815b05a241ec24384f10002323c6908c7117d63154215953e891326bc00085d309110c6e00083a90ca2190425f844900264e0c27a89af0636322463c8bd5190210ac128899e863712fc009938309ea26bc32087250ca61b1c18d8001005a003417d8cc30b1e32cc2628c9d0066087c89144f582a2004a25fc00107521b0425f8c8b191213d4072844526d6323a27ac14f002512fe00680132706000401683a90d82190438183f100c2053c072844521ba1c8c88b8d2919520404891821f198632fa167c00107521b1436085d3059e032a25ac0010ba62f7c64e890919ed088636286c70b26128c2d98110812f003463e809717a9004e87f811d00020ea40098445044212fc25a891f15de131c2668c30897f047400095b10dea190409d93470e52028488b84bf1a5113c65e291168027088417d8247027e04f400993a1287e163a110c6490ca61b1c110838d05f20e1c18d873705c2127a26fc51f01e512ce00083a90c821764a2d4221813e1bd438182fb19860fc49ac8061044212ca04fc00d1912027c63e44d581561b0406a813901c91316640810119d1004e37a800119d233945ef8013184d12fe8968c32896712fc37a8001005a431c891884f191612cc29b42218002088453b8cce890f2ccc24344bfa72e4e7a25ac6f5000234a46908c3300262faa259c00107522eca250c8470fa61cfc4a2449f8dea00046818c2926fa319a244cc7919022f544908c94890f322c07d8c3a844308941108c96890b036419c8a9a88ff02240c9447986c60d7453f446f88de481454c447193b62a62237ca99125e253222dc4e30a81115685784ea88872a04109443f9306099c4c4875503f510f61e891d50939109e734816b1b610e8e1d1851a884320644af43a381b20ce41d1835d157910766fa8ea302ee3baa20dca8712d10f9e1f3852487231f547eb86a31f31049e4d38127004909e613c839088330fdc9d7424586b609121eec6e707b9105e22f9278882727dc506859d14351026257852487bb1b8c552427984ea09e21edcf811f2a09dc6fa41298a1a04a20aec15d08a6116c7064129893e04a407d8e18879f187481f43c181b229bc2968a32877341bc4bd427984f237721d1c0d9067228021cfd3af07d629421c8cf771bc90e160f3866b04ad071e36484a5079a1bbc421887b038d0dae118870b2a250d161f7834486d3188c1e0435f8b9a1a3c46b434d8de61eba1a2c3a307d10cde1e6865c866742bc4dc43298d320f74310860085b3443c29a42c384f6421a15bc70b05361b7c94142038c3a080c8e742ab894e1eb2150cb7f15261fac506427d89561b942cb83cd213a24dc42d887d0dfa229a12cc67504b109ce8ef91e523d5071eaa281c684cb20bc567425b8db214ca12cc3c52941095646488c711c60de2007c247001d086614f8a3284131b5c429420387d64ce20fad0eb173507be1b6919e83b71bcc14f88a2838b0d7c406889c83831cfc56741bb91ca40b44c041b78b2e2ca20d4c0fd0965063e03e8874818f3b440bd8e78803f031c00f8f3482e3013c76981871cc9059e02389ac8253143424f8e2c823b1b145a88000822700041d489b6821f40542b7410da7ba07fa072c6c70d8a301a066c0cd018605e46d440cd82fa030a005c00b1215031e00f89d28187381c77a81771d6501fe7f98f6b1f7e35e44908fe2803f007c2418e7302ea39aa03ec66113d501b613386770251013e0bd81811cf5006e4d9825f003607da00fc16702c63aca00ec16502c6366a008c2590831002e4878321064e253a002c00b000a00041d486410e52291c00f81610c1e05640ad804f003a11140fa83ed2136328406680110b1e33a46408ce1188a) (ReplayFast.packedGroup 6 0x36450082350536476c875859506ea256c0e3920d260222945a989b525762d120e3c6970dce1fc43f7911308820b7c8df80df04022c6c8558b3c801f2d540078460819b2d3c1b9895b167a585425e82f521d6561c3278a0114ae2d3458d86ef079a033408190d3157a1c2c11a835d0c6646945778b5323da48340e387ee819b256c500837321d62d3452b8b4f276a2af411a835d22ee1fc443e82f9019a0362244c0d909122ce224fc1032bbd122606c8339090f0364a80960f297e0d2c39391a5169a2c6c59e857304fa2d12093c6f100c10196032812684330a5c0d48713039a08645204305860a1562242cbff2315120e31a8a1a88ef1c2ca9a436b8d1a1734203870b0cde08c449d836b261e22dc2a489b0831712dc0c5909888e70dbc9fb875083df045c0f7421782b605649c89197042d0b0e1e685cd0e1612ac20388a127ae4c3c41382c30c4d02de10385fd212e54c2027c11927c9007e00f80b7009d11a6aea81b888cf045c198836d2092493222dc3471305111614c94cc88831b9c9274421820a1b5c14d83230e4223cc45b863b2b910a4625c8290827f1bcc09f418d8aa6063220cc299246d0f76253834c87730e1c1c68314800300041dc43bd80024baa199c001066509ce000827280230004008410d80020432152c00105490ebe00083bc873300043fd439780022ec21c1c00112250dde00089ca863700049cd42d58002119a168c00120c100de0008036859f0004ad442bd8002545215dc00129c90a4600091ea84db000423440b9800202e2135c00127b909a600093d084ab000428e424f80024c82110c00125d10166000805883f3000444f41e3800241ba0ecc00120d506c6000865a835300043654171800212bc38983bd2c01052eb00862b232e10620a1c23522ed04fe2e687e9144d049e12a9052823b54a424e411380024fba021c6bd00850446a4a8192821f4cbc09340e58dde0cda066c6830bf5031e00087b48177031c0b4816f1cd1013e00f804f02e2120c73540b782ea05c2057c103019902ae08790c280af02bc02b404f82d2013a04fc6e107b9025e36e82bc80e304043be40658c6218ba030c6d717c1010e3778844802b0d641cb4013816e0192006c6db0575002634b8a66800300240068bc5000100361fc801280030024ad880ab00c2003400083a90ba617642229117176a034c0a181412742291c48f899f03fa292c0ec809e80271b0400480e500262f1433f400d801200041d48043017600341fc8042801b01840068071123e0052038c5d90bae0024030800d012e2ed4067802501a656c4304814d00de291c2ec85d303fa002432087290b1e01c49e940978026174c2ea8484801b01840218009000217642eb811109862ed40558c95001a033c0698025008a025c5f8842f00d21dbc4058001075e0e641f78d1a812f17642eb8025001219040a6806f0e52025c67b411180c2010c1fe811107f23492088c013000210a42914097948e163a030c0ab001234dc00983768087002400985d50d8203942e9848501561b0400480e5000200b42e986410baa34dc64a8d31001a131c0808b4b11e256c45a2890516a6445c48c857925da010c86487650a12166c2798d1b08ee34e2021c5d30bb2078c0fc8cac802b004c2ea85d3002a2c3453a8b128013002432080430e4a0d2c021c0130c921cd43ad400b88e606cc04440098c82002c3928009002619241c38be280170d2c00480130c920e0c5f14009801205444e78009028a002400980010752194409c800b07f2116c2718a490b2656bc3ad400b8012002c0a781390156194c320826d0ba64e0c021888d096a131400983771a6231dc5f8810112e1010e329864104d200041d485d305a1002e0a8800980121904392834b001300240058a470ca619040a4826d00261b1c2e985d50c4a12cc16a888d0b1e12d2005c14b001302ac0218a4700120fbc0098061001612cc4c8806f027a4e546578377186e121c64a400b8c82004c32985d304d2002c0aa8097091222349e682cf06ee12d461b8cad17e2093c11282490fc5002e320865304d20e5409e84c10d8e0b54088837506e61104210800a8223004c3ad40438c92004c5ed875a8013010c00986490c8217542ec872501560ddc3ad8d31186e1cdc1b9821d195e00241c48c9480130004265800d0011010e055811102a604fc0a5834b023a004c00083770eb634c461b8bf118ee325411084cb00850446320811d00020ea432888c52c860c6a055c0131aed002e00985d50ba61894005807112e5027e089801300020ea42e985d5177201c467b80151619020619282908027004c1fc80ab0027004c1c981a92b6200041d48445013e190439481110e020bec9ac853f222e02020d4c09f022206a41c980128353004c0a281490ca6190413681130d8e1c0425988c504d5044600083a90222111404f86410e521b0407280132b62445c18d839315b10446009809f0c821c9400083a90c921b143638133028a585c52381490226164c08881a907121cdc250849e83531b040cf819b12e9027e1c7801280e3000464e85df19ed004e00983f900261c0404f86410e4a01c429f80010752111418d95b1222e1e1a038c071013e4e0c0a789af097d01c617d801300020ea40d880bb0362027c8b2801307f2004c038809f26b226bc0d88bb50d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x13562548575075a2d5c07f84ce861b12a4118829b0e560c343f887f3226e1d6481384cd0aad01962d08064898b2e042d08060873b12dcade839c898315d400744bf894e173437786b481d31654074831c896b1a64ab944b38db645c426744a1801e2e6459f8b088933078c05c81548923424442544898c9e01663238058890f060c739447382de371219bc5cd066e2012175c66905d511b60e5806088c7037c756446183260182221c57b001d11061a392ce883719d4aaf43dd8b8e42ac2e240c78b5e12dc38880c72c010ed637885fe82bb05742dc41a791ce056a0ced28d033a069c0aa439da88e06a20d8c67d047206c21afc6df2a950d2e002812d12b9013e2c185b7009d0cfe34384010922118a0a5c14b2c010446088815886670fbc1f88702858708d416142eb8952100c8de42e587e6522a140c10509560a7c1ac82eb0e320ed20bbceb502ee3822032c6df09521bb414c806484b33aa40b18f2a847f14ec001406180c203361a5844080c3284406682df04b208fc4b3892b12da01844a589690cc20a0417d89388503003c4b6829b241a21d43f7833f2a9a258212cc92b019a0b7c030894b06ae0be44a1423f94221a5c57b8a110d2e0334030894b125625b43858737047e24e4191920d0fde439c460837305be003c4b689430b1625945d7833f07ba258211fc0cd043b0bec16f40cd92da01844a58969000e24e40668583043a0b944a184b112da56b40fc800309d224ac1f5863512ce1a5c978421d85f2106a066c969000e24e403080cd05f22a1a066c96d129625a44a182e512c625b419189690cc21c2c49585890c6a08d48a286890df6259c54387f10fde47748ed89650b9612b45b68547069a50da030c23f019a048c030821d12d24664123896d08e60b9210ec969043a106a11fc0cd023e01843e0823f0665033603080cd000e25a2066c061019a57d44b6421d848e110a066c715019a118482140cd9272245c19386d9019a258c384806106620a0496e894312560a6410e80d904b225940fe85cb03ce3b741af85730a920e743ee8805058e1bcc05e8a7b12c10e763e2883312d10d7e14c8aec84b301840668331122e24ac11692dd050219bc38a893912c609644a886fb065a22f41af8967073a11862308968843b245c495822d0502250c96e866f0e2a24e44b1821d12ca09644a886fb065a22f41af896708da0e7210ec299064e1c242e585db03ce2bb410e81fd0fb23b742a486b088db0dbc47440cd87960186007846d019a0cc4030896888db0b7c4b78969048e11b2030c46d12de25b4007836f0e6e1f2439c90eb24c21a6c32589390b2a259c091895512860a642e686f100c2258a236c73f12d911864b6836f05c9110685c81c6881f163406a4269815209a407843bba5ce49e21dcc0f924f909a62898268818b10b424c955701890e0e8cb949505d2144c0d441d586760e0c85e823b110a075411d83b8870742f419d80730cfa108c11d947909b20e0c220811f004a0eec22483b90d922354236840e888342f41c3904288470ad408d91948797160c8e243a38af60f2a1cfc66d12b21c821bdc1230dd10cfe19f842286f3040c5af93fa86a7034c2a042eb8de60baa19fc5732b590b7e06c82a38672003a110cf2d1bfa05ac755421d864e48620a5c4af0296031e11080c701d9052e10e82f70295087637a8bff14a212bc10e87110e1e13cc26195971a5e14bc4259101073e1c4c3868139029e05440a28c7517de33cc649858f04864e3a10ec3eb09d1082e2bd866d0dae0a6c191837917d1082611080f4838f003c19c80db848e0362066c33901b2033419f8f9f21e61c9482a896312a218fc1518964819b0dec08b833f24c1003e00a8b55001e2af445f80cd01b6256a066c0cd136a003c55e80152ac62d5206dc0cd136a003c55e80db285a2a34197932f208600545aa8a0102c20d8c98e90eb042a1a6c5a68b1b22fa3fa206dc00f157a00541b78b54819b2d4c06d80cd14ad036e0078abd002a1f245aa40cd801e2af400a8b5506de0cc49978a01064e033408b895b21d651f45a6821d0f522a32066c00f157a00549318b54816f072c23340158e5a0332007cb4f001e28041a981c7151a08244ad8359053e2d3c00a8b3d01b6447c827820b1635005616f80d9038e2a345a7820912b60d641a980b7169a1a5c3448231053e00545a29587163601ec14182010c0e0fc4a764015a3b616541a9823105be08244ad81c7151a2d3c00a8a57095622a4417857329f22d4a1a9c2df01b226d41a48b3881b708244ad801514ae040c08280db16890b7e00a82fb14ad082600a8a5705f60e8c06c41c7802a0bd452b4015802a03360078b4e802b2d3c15c81c7048e2d4c5008209064608d416f920d0fe203345a6869723b643ac25e859506ea2a342c5895b169646fc2e58b1b223e561c59e8015168903360e3824716a6280416f920d0fe20d4c43a8573046a18d454684bd1f8e0dcc34d8595163616fc5a2904d2b0a033216fc1c714021a2411a824716a60c8c15c820905360d541ae90eb0e721cdc4ad8b4d0b2a1a6c2db85bd16362d1459e82c38dde0b0a0e3c2ff05be071a1d1c48716710b7e24483a2838f0d4c50081c7151a122425e8fc706e6256c34d86970b2a2c6c5a680cd0b9a5624b228b44838f0364500829b038e2d343089232838f) (ReplayFast.packedGroup 6 0x1a401e803b007217442e78145028233ac5ee80490216310c07d80a702f6339a085c1cb232d02c62e885cb021501a601e80410ba2173416b80b119ce03fc07d8c25188604b41778c63196208343dc910100d1042e15c82d3021501a60a2814119d62f74024806927b610b466d83f319c505ee3a4876b27b60fd466d40b18162310c07b8c25007600e42e885cf025a05041fa83f918c62f7466d8ce3014e0124aa39402824b012408ec14117b9043e0968c62821707b464d40b185ae00f402085d10b9a02c40b081910332065c6318cd7180201341778cb1041a1dfc9e440e787f2338a058c2d7007600e402085d10b9e17340738c01021e02840588c63009a1d2c3dc810a821f0b5c02085d10b9e173407792df09e6337c1e9881b0f7a042e106810881cf01042e785cd01ce03bc96f84f319be0f4c40d87bd003204261778cb0803317442e6820d05ae020c00c80ec820f0bbc97182148187030c074c0e902fe05ec6ce40e99b66061473540c199fa4082021c7b301be16941e68042813f46cc1f5840880970d74203859f020a591435c86ad0d661aeca734017824a043a006c00d138e012c1238017013e27445e4409f938e29bc00b809f00960be41178aed05321a8c5534017813e29bc4e3866b002e2d5425487090a860304193822f065a182445e88bb116e1f1442a915f045618ec11688f30aa227a451581030c16434c51289e5069a282c928841281831f94025409f8096091c5aa85771759003600b800d03aa2b52025c1c70f3e071c537801716aa12a400685cb0e12150c5718bc901b228ac0ea86670aee2734117822d065a182453a88bd11762f04568884315762cdc5539251218a55445bd80e90791005e537801716aa071c5d689c70aee012a00bc349175a29bc5d38b550cce0a6c19185db13ce15dc39088b7208e027c08188bb0fb620ec45e886f001a005c4b78073069219f425483470396055405e84d3058e0ea42ef81dd29c6099c1d08449050a1a2424786a8813f54244794017802e2d52033c5770841005e1a48bad069215dc00b404b85362bb200bca6f174e2eb432f8420801b2d5445680c1001a012c53784a90aea1b741d6801700ce21742674067867608ec1a48575075a19a420184a90486182436e85cb0e1220f441c91371046532442a925d24b210c431f94c703ca012404c810300ce465496e876f052e0ab440b8803042a180c04f81070c161bc45534107978e511430c400d801a2b52025c0c102162c5a006c0c1002e29bc36e8543001a177408388b700962bcc1a48b1915fa0c8c390404b820e22dc41c881f002e00342ef8a6f03ca1774015829b0182090c36e85db080607445aa857524b22d5c26a843101320afc084875f22022ddc033804b21d904261a48906820f2d54537801701820034584840310aa177c0ef85dd00560a6c12186dd0bb6172c38484a90aea1fb4a638803020e042408e81fd0a0e13f43b382eb099e20f441d8823117649640e8809916ee241caa341fd823a29bc00b80c1001a2c2442a94c70212041c14d86dd0b961c2425488030fda15d420185df03be177401582430bb607f417584cf107a20ec41188bb24b2074404c8b77120e1dbc400874d0ece114c2fa83d483fb29bc00b829b001a17742ef8b0910aa1fb436e85cb0e1212a4401811d2ade15d420185db0df207f42188823117a083a0feca6f001a079401586dd0bb607f426a883b1176083e0e88bac83fb14d442488630b56124c24e411d86920302006c00d046a27d408e800d0c7618b4537829b0182090c00b86dd16aa172c38484a9075a15d459f925d1682587c40184b310e613f437c8825107e10c426a8099092214d2006c00d0952003a006ca6f05361b742e58709023a0034401411d818229bc435811d24ba2d520e8c57906460e7a08ecaf301b60d2458c40db85360c8c8a9400d94de030406d8855002e172c38484030cd2222c5aa83ad0aea49745a0961f2ade003443984fd104a10c404c869f08b2047206dc29b0dba150c57983491632199c57e832328e61c82060c01714de1b742e5870903fa2d5425480db11da23ac4d28ab10cd6079c14d832104620a748af963904ae08a412e821300d203043b782c70e561eec3ee87d9020e44dc82388030bca4c041d5874d03a20b7413a820e853b0c8414d81e70dba0b0212ec23106420a6c0f3866b0dba1d8c3b7825d0582095a107c5f7041d0976034821386420124205830c81b72d5453789c704ba590406d41fd94de176c2a18b0904260cc42608593138e079c12e8b5d064e07f212ec795175907f67b181fd25ba040c250410b86920e2a00bc017161102fe2cd9646802f042c53786dd0b961c242018b5509522f4c1d68575168e295482e825d10d621cc42a883f298e2d5c02480bf002e166c27d84fd0736200c14d829d1202573200bca6f02162d5419c870909522d1c52a857504ba1b742018017013241744358855298e21cc41f8b5709aa0b6429a885111261d1224ec90128390b661d6865f0f2a1d0c5548b77012e1dbc27e82d882172d540858b08845f21fc196410b895229bc36e85cb0e12100c1d685750cd22d1c52a905d04ba005c435887310aa20fca638b5709aa012405f8901045e213c3cd8a790b3613f4595810a845f026401388350ee21274033845908a6222c1cd822f0e9d)) (q (ReplayFast.packedGroup 6 0x310c2e6813918c6029c0a28c7f006e01240f4848b007101261f68cde805b00b40734037805e00dc621402d8b9e172c01983b108562f740248c2507661334675802d029231fa016c0b1013a173c2e58033076210ac5ee8049184a0ecc2668ceb005a00bc62180310032173402686f52836088c11482271962331464d8b7325fd013604e802f188604f46318163009a1e1482882b90f9e1e8c3c783b905ae0bf2026c1630f4a1f3a024c0330b9e172c1d883f9007b338c215842917ba053c675403782c605ac0b78c63180251646774033806631fc01b8ce7007a00cc63f804110121e940178cc9188501060178c4302c605ac0b68c63180211d466b4037806631fc3ff878d005e310c01b8c250146132ca2f40398a0613ba01bc02d100e00cc63f803718c600cc63f88090f4a006409a8bdd012a072201bc78f005e310c01885d10b9e038c05385610a061d246778cdf008a0134600847d010d00ce403802d006e00cc67384cb006a3092019c3f919c6201c409802d005e310c2e785cd07de337c9f483d119de114422b8033019100de3ff878d005e310c01b92ad184900de403802d006b00bc62180310ba2173c0a0812d17ba318c02480a70e9100ce0178c43006217442e78195033e318c60080a701ed00be00c85cf0b9600cc0778cdb005e30940548a2309e600d466f933719ce00dc99a83b2806f00bc61280a9006600d466f933719ce00dc0778cdb098e05146754035806e00cc0178c25232e065c6008a2309e6058402a8cef0076318c2e78039011a0472017c033006e00ec63180ef19b600b42e885cf014a00d40b08197180200bc02687490e96201c3bc80eb19ce0fe41f78ce3282a337a01ac033006e00ec63180a501de336c00c85cd01e613cc01a881509de337c28c8ce709964b0c0754035806600dc01d8c63014a03bc66d802d0ba2173c40480eb19ce14640208cdf099a00d4675874b009205245ee4055806e03bc66d80330b9a066c26f919701e6206466f8c2509e6339c27793c101d500de019805518c6023c6128a23006e13cc07f8cde811f03ec02a8c63034a33bc0d08c0101de336c0478ce718fe006407588090f4a19e202ac0ef19b6023c6738c7f0142309426580eb257e0152050c0ef19b6023c67380330032173451184f3014200de63f8037013a0fb467140378066288c279808f19ce03ec63f8bcb006e0b2c12a40a194f2337c424881309dd023e07d8c7f01de336c01680330032041c51b8c63021233bc0d78c01005e023c02680a0821331fc07d816102120fbc66f41098032173c2e683f919c6433c229939d0f45041e07d816118fe03bc66d85cd09e6145c28c8cef19be13bc400877b10ca03fc6318107180206b466b81090e5e16aa084ccdf08a6039a083c08f082d03fe0778cdb0b9a13bc40080fb18fe00640d081a31802440c66b40fb98fe00cc07d8ce7211e20646318cef02d2018207dc033232e30940778cdb0032132c07588090ffe212c3c6853100aa13cc85a8c6281f30fac66f40f7809a1d22077c3f301dd03c600c8a78814317442e780f101e602840b08749131d03be67180331796173c2e683f707d633d41fa8cdf01de31fc01d837718c6335c15d8841032e3002077cce719c600cc2e885cf0b9a172c04e80ef184a465c51184f3006e0f4c15c82d3102a326c3d8822703d903be671809d0b9e17340778bdd01ee300422b86a1087903de9c88ce719c602740b081af19de13ec03840ef817a338c0df806301de300433981bf0066423c0aa40ef8066115c26d816102ca423c631403782c241ec26187de80670bbc658803319b600dc111806987ee33d201bc2d70ba217341778cb1041a172c3df88870066336c01b8ce707ee33d437e861680670bb466b82ef196200dc67382d70ba2173c2e685cb00d230940548033043e088c64d8cf52596130c1d9880f100e1ef4409821104f630041f88cdf07a613ec2798cef035e03ba034c03719ce0bb466b82ef19620b5c00c85d10b9a132c075880f0ffe1ef43c6821104f63004a30806880670b5c2e885cd05de32c410687b910121edc019803719ce00642e785cb005a1d4c1d984c719d605140a78c7f012a2f72075c5cf0b96132c1d94037821200dc11180b187fa33d201bc0b105ae17442e682ef196208343db8033006e31fc612802900320fe4671809d0ea502c616b85d10b9a0bbc658820d0f7e20742e780b109e6145c075851919de337c1eb845108be03260448c0081630b5c2e885cd05de32c410687b9006600dc61280290b9e4fd463180a50e96011402692e1180101a69518c628083173c2e583b2807b0274073403797960e0c17480eb006e0bdc1a94019979617442e68041003231fc07e810101f230946738c43007a0b5c17482ef006e32c494e80b0807b006463f80f9188603f461280a90202339c5e585cf0b9a172c5118269266e13cc26184e519be502c66d401980d2006401d8c4301ee04b4612403b8322423a01cc45f07750066631803d184a03dc62180ff19ce0294034803b007201045e585d10b9e17342e5801905720aec0cb8c0107fa013467a874b0e92220c3c186170672032200ccc63007a309407b8c4301fe339c052803b007201042e885cf01f622043db8749009a30040cb8107003232c207dc069281a33d402085cd0b96185c37a82fc807b) (q (ReplayFast.packedGroup 6 0xf3c1f591ce855f1a642c842ad88a20224ae941e38cce012a0ebc1d7096213ac97b81e306f64cea14ec57913e62aac0258aea852f1a3c0dec3230db20a6c16141ad825e04c44c141a5a11e57e407640ef86760cd407741a38676099a0cfc1ad153206f40d181a50086067a140c1a92672471c2f8416582320592021c2070d1e010a13dc0df172a533a13ccd6106320c5c3278241056a0ab4a5a4275898a09c488f8ba684e301845c0859f1651095e584844303c907ce541857b028906de54c899b16c906865c081b716c9061601989c0830709940d0417d96522e6c50a87b316c905e60c2847282ef095c59440f78ec207cc35280f702ee36fc0bc83b682ef060c0be8e7481ef07cc3b086a502ee03da12cc5b70b62001205dc0bb04b23bba136c68f0de2526a066c7052481011e0668046808303340204269819a3422019c0cd006501c6066807080d303340344049819a012212fc0cd0cad0156066805480d70334035425d819a570212bc0cd0ca90266066809884ab03341d04251819a112a126c0cd175509260668a64848f03342384243819a3442117c0cd222d08a606692ec844703348ae421f819a2b1a109c0cd171d08460668b96841f0334548420d819a2e920fec0cd170907b60668a6c83d303345cf41e5819a2eb20efc0cd15a5076e0668b6883a3033458341c9819a2cb20e3c0cd143106f60668976835f03344fe41ad819a2de20d2c0cd1669068e0668a2883430334570419f819a2efa0cdc0cd0b25066606689c4832f0ad401241958e22078c2c180d480a703340294191832206546b282491ab10656128824d1ea506467ae8f95049635c20c6c0cd0b1d060617682ba82ff079c36e87d082f718ec182402f805e02220b6c4a70db6029a0b4d1c92b7e048c2ae90a082cb160c0fc82b1055e06f20b1ca9905f6561c0a289e1151601845198a7f00f611e42d2920d0fe21f3441595c3067e263480f8a82828b033454e41398d2e5932092c1e710221f6c48841098e120422085c10b05b63cec2648e28823b05947734037806e0362075c6df23410316382840120460e8a01ec231023900de066867f000e0514066867f024a1e7c3a180eb138a19dc0628285027243ac1ca94a30396518c0f882fd006e0f0c5c1803c827303340b140c5824a1d0c06680eb138a19dc3c5868902722b4c33f879f02d20e1c8758b9f294617343088a2d04be276c25e869b07862cb446a844f160e570433195ef018905a609280cd0cfe1e2c0a2874302722b4c3cf816321d60e545cf94a308da072c308946306ba0bf47d4803707ee2e0a0b1c5810f3d03ae066878b0e8604e4569823514da0a6c09286d30f3e19941908287229e077417e80eb2945051606687430f3e05145cf838121d50516066878b0e860d1c4e282870cca1e7c18f813915a608d4536829b024a1b4c88289db097a18fc8a781dd294504e63a180cd14da1e7c1b7833d21d62a1c5cf86110f160cc409c41258e8603345368b97024a0104066879f067a2a1c3a1836f21d62e7c3098139063e0cbc43089c482731e7ca3e8be513b504960668743172e197c53686d30f3e2b4c385829b05fa3f1c25e83730b2a193434d8697165a18945cf86e3024a508ca5f8b8516d204ae20384ab066d04963a180cd165a1e2c309865f0cfe2a1c02588b3170a45f49fd411d8b96199413887690d46204492241118b361bcc38282810e2e0422087c67d00e60d1c0ad839308822624ac6410b85b6131c2668e2c82130a7c1ac84ab0c6e02fc2559322813b0f9404e410784f20f6a07fd4e10221030e344868713a902be05780c3090e36f207dc0cd0eb503e68d9800481ef3bdc77886a51dbd03a60748187031206046c940f19bca1a9c6fb40efa65e10fa075c63f0979039e75286a71d29038e1ad818c819345241fd90c0818b226435440b58cc2012a059c5cb0db20a6c38584a71006036a058cf831f3209dc6fb40a98a0a0ed2053c70b03b50296388839c81431c2c3d0409d8d2e290a047c073011d0266396892c8047008c25a408f8b1a1132046c41513b9021e38983ae803f007c030407182aa29940af4069965a2e142aa8ad280ab2e34570855516690136030847913c101262258a9880770f642924039807600e2023cba10e7e2e7a020c78b142900fe1b1835913d100f61e194090be100e618b82b501d900de25780b4806b03b407984bb01660b42019c9c70e7e2712017c48904d900b605c812a804f05848cd4019805a336c1f9802d19b600641fa8ce6803300bc621803918fe006405180a7021e309200cc03918fe00cc013802f188600c42e885cf006e00f46318019180203c44248749008e00fa00ccce3007231fc0198037007a318c01a8c25003204bcb1f8bdd08a201040998cea8083026426480c4807b00bc62181790712335a01ac027005a336c00c8035109200f429a40278052009c08e8c24807f04bc5ee4033807231fc0198c25005e310c01f80a7021d00fe01c8c7f0066309401b803f025a0494631403f805e310c01885d10b9e25fc3c8874b004e0472019c02d19b600bc0198c42807b1bf40344033806600bc621889b0f2e006401f40398082338c04e8071006f00b466d802f188600ce28180f8805b173c2e58033005a339c07583b1184a00f40168ce70b96173c01983b3098e33ac0758c25005e) (ReplayFast.packedGroup 6 0x10ec5348323053602ac54c879306b61bb44e088af094a12a45c080fb142a0dfc43a962900f903ee2548b81068e0194567820d064601a47e1858700fa0a4a055c4c305f20b7a032c06901562e9c05b806101f600fc5c080650ffa29a201fc331007d02ae261812b05bd01a61068577170215ec581857300d2575c5b2957700c2561c38f80ab09860b7c8e28373142a2b3c54c9145053e05f43f7858b02da2e4a034c4c305be0bec2b9820d0aee2e048e280ab0af62c0c20884c305be0e0417c806906fd02ae1068577170215ec58184110ae6130c16f80ab159e00245d3819f138206945b286eb05f629a40938369172506961068577170215ec58184110ae602ac56784c305be00245d3961d0cf656640d286ed0381069608c806106c2040c106819f1382225487388cf040a1a445b2961d1651067e20882e523b102ae09180aa830718742f694b70c7e1802093c1e70165032637582aa8137452404d83c50b1a4bea04dc09b081a032204dc127205e452497e81f706d215fc06c83c5041a0fec30f858d088e04d40a692dd0136060c5674127819e40bc0f8812682570dbc004409b81360c8c1928986824f427c064c58d019103ee0e280fa81cb18748e794bd04060fac99885f0803f06e400f40dd808e2e6a05ac09903c901a608c8bfb2629019e12a8a1480b73c0c6eb816b1d1100fe8e2812301ba18a201dc3271381004e17391ae8013016c01d801321d600fc0048b65140a2d8c17d8a5f0c6a0be4547403f80b600ec39b869b21d627dc5948b2705f6293c31a82f91515002602d803b05fe004c39b869b0c9a1ce42ca90eb00ce198417d803f0012284c191806928460be40cf8b7f0de616248a284ab0ae6090c13487ef0f5a03245c84069807643ac01f8a1300b61cdc009806705f6002419186d90536000c38587390b2a0184156835d113a1fc43f787cd1056119428084f70a060be40798c47114500fe03382fb00b6198401d870b0e7216541e6806913b20a6c36c809f141a1ce42db806100760bfc009870f05f20824199803f08c6058a04fc6ef025501a6009806705f6016c330803b0e160bfc39b869b0e7216548758235263e101c034942305f2067c31a8a6280d3004caf4806100860be40b14067a1d628545cd806700c2010c3fc4067a1d62e6c50a805b00761cdc34087390b2a508c5c081bd14e5016e17c81c7028a00ec009805b2bd20be4875820d0006086c17d81cb0e161cb437a835703b607f40f4874503da12ac10388d1088a3e24786910f0dbe15f202dc2f90e7216dc03080130e6e1a6c875814500d2071a01dc03b0e72016c2db806100261cdc34d90eb038e019c034c1db0392010c0f440678076077c9da814480b7004caf4803b067a077a01dc0130e6e1a6c39c90eb007616dc03094f113d22b345608ab500860be453f403b80261cdc34d87390b2a43acaf4833d0e0a27a45668ac1159e2ad45628661080e072c072931f10b608b4ac790ef2652265c2b9849f1555004e39b869b0e72165487595890076004c56685cd00b62b3c55a8ac505f60be41238a4114fe003c0e6812680b700ec0ef80138e7216f4030958900262e0439b869b21d60be454c8a151736016c594401385f61ce42de80612b121cdc34d801303da276452780b514c5004e39c85bd00c243ac2ca87370d3656240d2809f048e003c01d870f00ce1afc0ec82f900c20d7400981eb0116064c20e81bf064601a2033c35d05361c0c30482f904b6198490680670fe221f4150425b83d248cc0a24247834a08fc257804c813f071c50686610646019c082825b001e27c411f858d013d069639c85bd0e1e0b5205ccb21156a019c527403ba76a1ce401d85bd0e6e193c0d2403b86624cbc38792610172047c01287370c9e0c54364803a809b1c0c1f88524807714f401d403f807e01320e2c72d03830be402441b790ea286a0d6c1c51429067e54b8a93028a28cc5478a8b13c20a5c53f418397362ca410689c1170229a437186cd05360daa0a8cad50382077a086c1df03ca0d6c0a2409981320362070c01908ed005600a8b5a80ab0fe402a407f8b8a0c741804055871e01541fe81cb072614ac07082f901e601fc02480610a7e003c0868b65174e28542538693036d043613080df020f2dac39f81da80ff038417c824700aa0ff40e58393071214ac38790eb00061ce439b95e904362a642ca85b30c7e02240cf94f10e0a14fc237921b07ea17ac4ac8151021a041c38f8a090292156c22d80cb00fd04365038a2113f612fc50140e1848e01541fe81cb07260e242a082fd006e03ec020806107ea1cdcaf4870f10624ed431f864d02a212c40c1903f27f60d7409781ad021a01fe0c880e100fd091e02a81cb07120bec17a87fd0a8200dc12382730305091e1238061006e43ac14f922502f901561fe81cb071206fc1c782d905f600dc07d804100c21c3c39c9589223e1cdc28890d70c7e09ac02a85ed03c50b6613b82f90a720b7a13bc53d05f9054658594c0829f366c74882771d2904de2c184eb0ad604dc1a5406d89d206a424d8151029e01b400042d38c3a1c0a168c5af1f8e423c64642cd85f600da165d23d1196239200ec993003a109a0f1c061172628545948b8103c62b3a163c58305990b0e0af839702a90b061c9847e81d7129c37585a701d505b62e5816c8563)))) (q (q (ReplayFast.packedGroup 6 0x43c030415f91de240491f88d88273088c0f2410fa3360242082c9d903da2d6453140ab8956583c0308105206e16540048355053e48543f0901a808715ec0f989f115d2010c58040918156024207bc06102be4a542f940ab827202ac6ce81731cf503a607b8014815f03a405740cf80c20c742e28091819e024207cc1c700f60722067c9151261023e2c68073068e043c49e80f9019e00241c3808e821f0d1c2c6807307260d440878239047a032a07cc3470b1a14fc1df80f882ef04640cd4175928e00520b8cd4902d634fa0b4c98304ce240c0fd4139815605d40c48d9482570024017412783ca29bc4e387811731047e051850322c103ee004803681e70d1c133845b07ee01b426e811508f60e640fd40dd800e005206bc1d90b89034e03982c2819704cc096805508a9026e900852507c2171a033c01504aa016600a812b006d013615981968083047c911403f8e260c6402c8192805f00dc00ac015005e00fc1b7812b0e6e1ce487580410c9e1a6c5cd87c116520cc49318a9900f64cbca2b8363040e08546ef403f80ce00540b0803f0a8600bc0269615153208340888ace80cf2d94026c0fb005e1c3c00a8161041a12bc04d806704ca002429d81810099019e10680670e3a00bc88f8015007e2ca40258a14813703ec017911f002a058401f8543041a1c6c14e809b03c5019e00a8161007e150c0178275041a019c5ac835500120102033c10500cd02ae0c38178814b0cec0b4407d8e2208ba033d059061618b41f1404f82c2085a01dc281019500be5d3820d246a00bc16b81c4805f00bc39680d2805f00bc257801502c22a641b3872d007e150c10687fd0a8a29a4315853b0c1200ec5678171010e171c1f38ed5173500ee3768015007e08340828323048a215c06b868b2b320f9c5cd402f802a058454c802f007e150c39685c50b4208345b2854501be139c567871306620bec1048a6903aa00ec754402f802a00fc2d0872d041a2d942a28b030956588c17d8a690db2106200ac04f00c2072c23394bf005e0054106854505f201243fe825f053218ac30484af0a76019c01f815106ae0c8c44e8ba72466439c37680dd119e380c2dd8b28809f01840278b0316ca01f45d3820d007e15e4255859921b21d64466873d01b21bac17c8a99014a492439840a586ca285203ec20d007e013c581857916ca583c594819f06ea0364875827d1735013e01f8b65005e003c2a1809b1726013cb0781a100fa0cf4567407d807e583c5948407041a1b542e584ab005e003c03e8705033e0dd406c90eb0dca2e6c346964910f24294810817b1141013e017800f01362e4c5b2820d174e48d405b8acf0ff22e9c375803f0b32083436a85cb0956029c46488e5142900fe01f80ab009e2e0407d818b014a0d3c0308b65159e2ca4093829f142a05f403d8695046a0a0c22e820106f100fe01f818e815703cc07d404f970203ec01f80d9041a013c914403f970204e401f80aa8273018405b80aa81e70f2c5c040ab942a029417d921b035a05dc0048355031600bc106813901562d0c52d86f301be454490640ab83162d940558177014a0b5c5c0958705f607e40f5808b235e04e40048381031603cc0d68387041a037c916814e827306b40bb80a505ae2e04ac3818b005e2b0c55f8ab903f2010c8d78139159906b6055806082ef05445d380d30156062c5b280610b4e0294376829f17020b1c08181bb142902ae017819f002a05dc0558b8082ef2e040cf81ad01a658340a88ba7031602941ad8b6504be05dc21c89c0835b072c0cf8b81005e0d1c00a81a58232160c9ad853f04b1062e5c0818b005e00540d2853b0e06160c1fb91cc834b062c0c7c5450419062e07d81658b0656b2052c0a5170203ec54c858303160594106418b86e641320b2c2f90a8902960528b8080fb0834333807d01362e4a093c5a5165103ee017800e814b029454c8711005e08345b2800f00c212c41528a692bb62b3c19180fb174e169c37581ac81f71c445b2802f001e12c41528a692bb62b3c030837300ca0d3c06c8b29142a08341ae82350d2a48343f881f510fa00bc007820d0b9a229c56d860926ce452458140d3805e0052055c3430b06034c98a40a5953202ac05280d881570dc4017816500120052052c20d2b0a3fda04ec119031501a616884b70b5e2cec1f78528805f00bc05584c305be01961b98008805f027407d8a1501560194567806909860b7c10686d715320d5c01785af16ca2b7ca9c402f959e285454c8357041a0a7c04089c10e1e582c0309587165201ec052858723ee19f40178e14814b08d41068705160601f49b291db1735027607d8065015601a42ca8127013a582c030409d959e285454c83570b2a08d410687052b0e2ca42d28b65096e4c9c581807d10ea4d945348b9b013a0292093c065159e02ac50a80fb0b2a5614030806906ba049c5b285a52b0e2ca2093c20d059e12dc5349327031d03ee05580fb0b2a049c81b8270824f1654b0540fb970202ac0328acf09860b7c10686d701f62d940938a992aba01840cfc3750011049e07d80ab2c2a130c16f837d001103ee5c08a1501560194567806909860b7c1068009223e0d5459490a710be439c9068a6901f60bdc54c40fb895201945678a15046a02ac03488a906ea0182055cba700ca2b3c034820d0dae) (ReplayFast.packedGroup 6 0xd1c008858700e619f441b86430932112497c83a50075004603a83ef05f2006c001805507fa066c38883bd00520e1c00881770abe043a008c38705f606543888115003e098c2ad855d002206a400986050d3a12042da846080530be400d819b0e220ef417d819500ea0d1c1fa83ef07f2000c02a83fd1716251c1308395072200c41aa8029060209242ad886900f200ec030944b03661804162814700fa2494486402980aa01d41a3839506aa006c1fc82f903361c441de83fd04c200c45c582fb032a251c07e80290722000c2ca816f00c205dca3d811510d24ad4194821b00fa1254164407d82a2094412a8047053e0c0c136407587ea0bec17c801b07f201541fe807d03361c440ca83bd052a2e2c4a3826100ea0c040b7806102ee51ec00f8381033901d613080a300622e2c07e802901a6066c3888543007209242ad886900f206a401d81eb00ea0c440499375085654b494b81e105163d5a03ec3f507de0bec17c801b07f2000c02a83fd083e161c1b481ff00fa113c321860106360ef403f8285071a0554081821302a20944083825f031a00cc023829f138647d414487ef01c60d7c5aa407f97160c4403f8947012609840b080fd0062028c3b6890d280e0784145893480fb0bec0a98295031a0e4200dc0cf006e0fe400d82fb07fa262c1fe800f00fa0fd418d80de80370bec17c8039000601541fe8387071a0fe40d3800f00360fd42f880e901da08bc12b807d08864714342831b03b607b410881df262a172c075806081db3fec3508fee81d305cc17040cf87fa150400783f507f206ac00a807300060bec067838d029a262c06fc175099a034e15486a30d423eaa067c295072206348e480b700fd032e01785c70295031e3ab81c8818319f406940bf8cc60eb482e86a1086102c638284ab0de64674b1140ad8b5a1d5a04dc2f923310246311870281070be413b406583ca012e01c86630096019404180610122010404d81df03b61c2c1b995a70946072420085a501f2071c19f823506ba0304413409b86e61a2434395a7035d0246032808300965852041c06506fa03ea032c0652846077c0a2829f0096076c01c806106b2020c0e485a501f20cfc41491132035020eac3806583fa012c0ed81450072010c20181df06b21bcc06f8109061202fa025c04b297e01a2025d11f297e018401c866303be07240e3804b03f900e601c81d0808701940304039802a00e4030804300cb067c01b40398072010e0418b088073026c55580390086005457a803700ca04445414043955600e400a8661223e27c40258ae880732be401c800f02ca2aac00a8039001e001c525832302c200dc00a8003069e128c2c1800700821c3c0fc800900ca07ac0eb838713e20e0404580b0807300543308aab02c2130c16f800905f601a41aa837313e2561c5258af5046a21d4574920d008600e404887f08137020c02c8b08810b0bec017408383a201ae39f801480af05c46a9404d8e7e135a020c041054e561c02685b7010a15942ad80ad00d6015c04d406b891e010402680850ab612c400a800305be1c0c04180ad001e104402c8141018e58dc03581b4818f0214258801500060b7c057c3f70e05015e05684b105be156c2b2838900ae0562056c4b1015a0b7a04dc0ff00c1021600a8041091e47dc04d83932b0e161c8f6812f088e0fac20d963f025a4fd40988003083e016405782fb031a0212057c05907ee0b7c06c956d000e2f0c0c68fd31c9a3f747f0811f1d55021624786a701e2358c0428f968137005401b809b015b0e04004409b808247b424791f7009a16dc00a9587006e018402c848f24aa03ec1c3945700d6039c35380f102d63c4a026c041091e45ec16f8015000601342c3957723ee519cac380590e221c0c041812f026a01ac08980f681070fdc223404d8b0e519c09d92c10e690106ac380150082013400395b6809b005401b8041002a016415c858311f2097419184b12846018438880c7047e06a4041895d015a5254004838706e60bc4146816303d60e0406f808b029d0106a118061002a0974330805911f2003c02086d70ae60874adb80530e4222dc823916f05190106ad684c3009a0184020801500b223e416f825d0106019417d828d05e6058cadb80530c6a4514a938b010fe22ba401c80918d2e46fa041cb1f15e901360cf82de80830d5401fc00905bd00e62d2958715d1009e1c48025804a0e4c017803902e601641988041024604cc096812f265e0bec06580ef03ee06441148fc31c9e009c7b640258eea00e40bc816100b20e34997802523be466c120908f0522562c0674027857e097a012c05902c200e409180270b8a0e34020932f097205e408d8025211e09dc04d4027804e00e40bc8161211e0242013c027007305841988041007e020c0bc8039062e013402c80ed02f605e4198803f072601040768161010600e4057846b07e203a20bdc0af02c20f642e440ed866205840bc803f0072010404183930632196418b86c9009a0e9c07683f701d103b619883190cb2010418b86c9009a0fcc1d3403f86620c5c15a817902c200fc0aa939101da064a01fc16106620c643278179232e00fa0bcc2f9005d05ce198835502e6410c14a835502f20e520b9c173022e01820b9c173002905e600a81cb00c205ce02c8255006e0d8c17c8250821f)) (q (ReplayFast.packedGroup 6 0xeb419881230c524c5c8e2855d0e22176ca428423006216b401a870307ea0aec06a8521256a045201ac23b00c24b741fb8169256a021c2904031ab7e108c0308123002203d49ea870303460fdc9c885208053000c0a8400180020be4001854500510006000802e8037000cae8400180520bec01880150e7e000200cc4b1003500060018035068e1c1454f8a6f0db20a640008b6b00762e1c255803f00822b541918019014e1fbc0748043a41a286a020c003153e410450d82af00c204fc5d0403f800600045b5803b170e2a7c53782990db200d400a86610e0a080c597911b013e2e8201dc00300022dac5378a9f006a0d1c00a803f0076080c59784a309ae2e841e6804315aa0c8c0208fcd0ae60d1412b40438006029434e87548077000c0008b6b153e29bc14c86d9006a0054382803b14360abc5d0813f0c6a018405b8ad4807f407c01a4001806a00fc80f8003007e00d433b801500020294ac8875504061a72000c003096e1c445378a9f068e2b5419180410ae6095cad9903314f6134425184d700020e1c7df404180061984287403f800629bc54f8035002a198437a8043007e0104022850f15a9011600186f517fe0d1c38990410846032c12780610566009420a83870e061d54a2585850bd201bc046404180062e1c01c84030db22a7c1a38705001e12a40cd82031742173437892650416216456a85572082040c0308027009d00fe0018a6f03aa2b5407481b6806b000c00a86610dea00d401f806b14de271c193804102e6286c344822d008a010c19688bd0f8a1f34129953103ba060c5d0404580060cc400c848d02460f2c8188039001e03145974041800601ac53789c7007e0a6436c8035002a1bd456a804101024c042b987f10f9a010cad9903300c22cbc3688a1a8087000c5c3824d0aee1214007404180060b8201fc003009100d6001801504a2005439f8003138e00d401f861d279e4cc40c1403f80062dac3798a6f0532271c00a8ba1007e2b540b98a1b2a62081c3e5911310f6033405482e2807f000c00a8ba1090629ba01dc003094a129c949800f0037006c09b403580062dac00a8b2f007618fc07280348077000c00a8b2f16d60ac401acba1000603a450d9531212e1f1a018c01500062e6439f8029842200a417a82fb003d00b681892f304b900a600181c7005203a400a81ed028a0a640f286ed0d0a00b40cc8287045a000c01b826d2932011c10091cf297a18fc1f583ce805b19dc00a85eb006d00a630d800303ca1d0400a401f800602d200ed04701b5002e001859500c204e42d480c68007005407d8381000500260b687ee8007007c00180590e1e00dc004819f05f20bec1c38061006a00ec88f958700160074090847b042a017c016804500ba01440b4805703ee016c1258225051e18340a7400b800600dc01d9587006216540cf806100120e1c00f82fb05f200a402c870f00164e441c884992c22056c0aa8573017a0c6c20780f309ba012c984821909c20414520403b806a00c40018037033e01840048387003e0bec17c80590e1e00ec073803f04de4a54045815b02aa07ac0ca831b049e170a01fc12101e21a9c0b58f24807700d40018037033e01840048387003e022409086a307f6088201ac03705f2067c01a4031800600dc0cf80610012007c17c870f206e0aec2f9826f017500a600180370e0200241c383f90721007e1c4812a80070b3400f80030082407c0188583007600a40a4813d0086128c02985af0b6e018437b9243007d014e0018031007600a409e81490e720dd403084ed00d2490a021c69b0b660d041f693328053007c00180290b66010a014c31f000600c42c1806500c2007c80f80550b5e157c014838707260b04a4a8070805301542ca8059063e007c0018031203e012c02984a30b060194030803b0e0a00e4331804108b6099c25e807500524bfc200807b18120cfc6f08deb046e209a02ac01f0087015401b403b863e000c01885830076010c044806583960dd42db811908d1010eac3800280774ad4b0793908063010c001803b2b0e0c7c01889a927222f32018c0030076018400f901f00b2012cac384a300821c7c01880748087000c01d801f203e00e402c804b2b0e128ca4687350c9a1a5c044907d22f20fa4221815d00e900ee1ba90f48007007c18f8003008600dc0b0872d00b20194039870f0012023c02a873307120c6c0604003806e00241aa806d2c1e00ecb0a80610006016410f807915822b1452089e914fe12ac36c81cd0de6111456682d304f62b2a03cc32314be298c0558a3280eb2ad41918a4e80db00ec00f80370012067c02c870f0b860154044806f00c2044c1c4802d09d901560048735070e116a029c68901860c8c4f4403b803e0164387803700120e1c1b9803b047e12bc31583f700d900ee18f801f297e00dc0048373070e00ec13392ff08b6262402c911f0e1e022402981b104ee02440fd40538946014c117819b1b063ed47c781671c1d00ee00f94bf006e447c030805900e64a5401c804b0946014c331809b001e08bc0cd80b90063383c03d8029a50227a200fc05903190046008801b8a7e00da009d62b040a083a008c015006e0fe4001805507fa0be40088713016e0ef40308025070e2e2c130807902de0c4c09180d70601004617d801b07f201541fe83f500ea) (q (ReplayFast.packedGroup 6 0x1482080328013000c002836d0662005c08b81cb02f21c4c0048279004617041de8922800f00141b681ef0002176c82095670a4e019c0b981ed0332079c14382951ea50016001817302f20024000800503ca05140e381390d0a58ac46588c910fa51dc0f4800d000e0662006c003000a05e40a28001038e07943428173001204e4b1588cb10fa51dc0f487cd00c200941c38027050e224413f820100ee03e485583dd038628c408e8f1e800f000c0f28179028a1bb40e38061004a0e1c38980190012084c00090bd010a00e40f690b10f5e003c25284ab0352076c15995a501950016001806102e605e43898019001200042e586d50e7e2a7c50d8005007202140068a6f053202c45b580cb049e0accad290e51741001601b80030e7e000400c801300061cfc0008061004a0e1c85e89c70656009c19887130bb61634003800514de006c25781e701a23d42002c0030022001200cc00300120062005c0030012002c00cc1d303f9002e00c800f003e002c047802e8017000c000801d03ca199c0058009049a19c400c80dd001d007e001801d138e000c00e81e5064a08c40008019001e002c14f801f060e411c00a8003000e404c12f401f8006002c16b80e8803b01ac0018019001e002c29680d9003a023c01c8403000203740f686dd0dda0d6c14f80090426172c00a865f0d0a071c11a8c0f05964c3c3f8854d061d007600580dd03da0d6c01480008033000c005829f0012084c00085cb0db612a400c86ed100a228c3f788c9003a071c349823511ca21dc2a784ad0029007603580198006000435784c300270bec006400b801605e40a2400b800601ac0bc8a9e8013000c0bc804900060004004801f03ce002c0098021001e00645b581db003a1f9a00cc0030042003c0008009003e079c009823100320bfc15c818d0dba172c37984a701661aac0f240218006004c00f823100320bfc00482b9031a0a6c00086dd02f212c42c181250f861fbc45d838523ea4c04871806302060434236815721a22ebc05e8039085e05fa00fc00300320612004c02f05f6000c00f800f02f200640058013000228cc5378a5f03da261400487e6803f037400f4019810a005401b8003068e002c009870b0002172c00c800f00621b6c0158573005a07940ed81ed0042129c375829b00c211b44019315000a20e405e8424805b00040058019001e1b6c0158443203e00e2015c0030002002c00c800f006200b431d865f0026172c083825f05f2129c074825104aa08cc379802b056d00c61d483ad291600e2016c00b0032407c0164019868e00640e581a48033000c00c402d8072003c001800b00261c2c00085cb020e097c253829b005a079437580c9100a208489b80be805b197c1918baf155218f445e402b8006002c009870b0002172c0f281db03da1bac253829b012e073a010c0030016004c00085cb03ca076c0f6868501d5002e00984b7001658a401c95b30ae6046484c83ff2386003c00083ad05be027436d801500420d1c33485b10396172c041928920f6055403184371042207c1ef881101424bd45094021800600042ed81270d0a007c39f82ff031a1c2c000803d0331007e001825e8017002c16f82f900060004005800f05460b7c25b84f300260bfc2ed84d1003e00c43f891371046407c01c8021075a417492e860903ba00ac2b9802d002a0e1c1c98c1b0a7a3f940809133092e0254219402d800615cc01c834704ce018c09e857108660054026802c8057000c005800f00621fc489b80010bb6004c17f801f203e00e482e925d044e00ac0ee8609075a12dc01090e7119e208c1a384d10db60184819815f0076099c95e8035252a15bc2b485150a3e04d4097812902161e24891403b801e00041d68061070e02247f38dff088603e201ac3470002099ca2580630c02005497a8435164d00c600f901f0006004c17f84d100160b7c01888b10006010c0f24031857a002c16f82fb00260bfc03581ed03d6000c00982ff09a201841bf81c70286040c818802d0946022c07c8e00803f000c009800b001e0bfc268801f006201ac001800114de271c0f3801d260100c6005821c803f002c16f814505f6000c0cc81e50016003c030801305fe00040c681ed28d2079c20287f1247e44dc0e4925d2c3a00e2005c7110b06002c127853b015e2372005c003015a01840098001003e0b3c005803114de271caf59470806348d40308361000207b4014d4710331002e06c80130002172c80f80390cd200a437080310392002c20082cb038d00c691a802980060004334806100261c2c2e581e5165e29bc2008323143608d48b786952115007e00180d9015a004c17f800109a2007c3338099153e2cbc06e83c10d9e0c8c4e38347203e00e42008a1b0d2a0382009c00300260b7c06c83cb250d004e0bc8029002a02dc24680390796003c09183310c5216548e2857302e60184018803505f6000c00083ad0bb6049c00988cb226e1cfc0f690270331004e342873f002500d600180310002123401c86690796003c1d686db0662048c31493170b2a47142b981730bb6464c2d6812713fe008401a86090bc221ac461962b04a100861fa83c707d6008429240358662048c00083cb091a00e400783ad00c2009431485ad09460e1c069403180c200941c38027091a00e400083cb001e) (ReplayFast.packedGroup 1 0xa800300160544001800102f205cc198800500ce0db408b8319045600240068287000e2a7c5728ba0800f1cfc003400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36732 : (runProg 6 (evenMask 217) (s36732,get4 s36732 0) p36732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h100 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36732 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7812,(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z5270 u48 48) u87 87) u112 112),Z917,Z917⟩,⟨(R u53 Z1874 53),Z6061,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u123 123),Z7003,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z322,Z3793,Z322,Z322⟩,⟨Z1154,Z5430,Z1154,Z1154⟩,⟨Z2023,Z6310,Z2023,Z2023⟩,⟨Z2806,Z7197,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4671 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,(R (R Z5688 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2197,Z6581,Z2197,Z2197⟩,⟨(R u92 Z3098 92),Z7392,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z721,Z5076,Z721,Z721⟩,⟨(R u96 (R u92 Z1633 92) 96),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2380,Z6860,Z2380,Z2380⟩,⟨Z3390,Z7588,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5303 u87 87) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1926,Z6118,Z1926,Z1926⟩,⟨(R u100 Z2700 100),Z7050,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,⟨(R u57 Z1250 57),Z5494,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2057 100),Z6370,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u64 Z2876 64),Z7236,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4921 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,(R (R Z5725 u48 48) u112 112),Z1505,Z1505⟩,⟨(R Z2236 u123 123),Z6658,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3183,Z7432,Z3183,Z3183⟩⟩,⟨⟨Z742,Z5133,Z742,Z742⟩,⟨(R u65 Z1698 65),(R (R Z5846 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,Z6910,Z2417,Z2417⟩,⟨Z3467,Z7650,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3718,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R Z5333 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z6186,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z7116,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z456,Z3879,Z456,Z456⟩,⟨(R Z1310 u28 28),(R (R Z5552 u48 48) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2131,Z6438,Z2131,Z2131⟩,⟨(R u121 Z2939 121),Z7281,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4955,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1537 96),Z5756,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6725,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u64 Z3269 64),Z7475,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1750 100),(R Z5865 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2448 u112 112),Z6934,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3527,Z7736,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z225,Z3746,Z225,Z225⟩,⟨Z1116,(R Z5386 u120 120),Z1116,Z1116⟩,⟨Z1998,Z6246,Z1998,Z1998⟩,⟨(R u53 Z2755 53),Z7167,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z514,Z4397,Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5582 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2173,Z6542,Z2173,Z2173⟩,⟨(R u57 Z3000 57),Z7337,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,(R (R Z5022 u48 48) u112 112),Z705,Z705⟩,⟨Z1569,(R (R Z5796 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2328,Z6809,Z2328,Z2328⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩,⟨⟨Z875,(R (R (R Z5215 u48 48) u87 87) u112 112),Z875,Z875⟩,⟨Z1802,Z5994,Z1802,Z1802⟩,⟨Z2581,Z6965,Z2581,Z2581⟩,⟨Z3574,Z7764,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7837,(R u1 Z9 1)⟩,⟨Z938,(R Z5283 u87 87),Z938,Z938⟩,⟨(R u53 Z1887 53),Z6077,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2666,Z7007,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),Z3800,(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨Z1189,(R Z5450 u120 120),Z1189,Z1189⟩,⟨Z2027,Z6326,Z2027,Z2027⟩,⟨(R u53 Z2810 53),Z7205,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z619,(R Z4904 u87 87),Z619,Z619⟩,⟨Z1470,(R (R Z5692 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7407,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z725,Z5090,Z725,Z725⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5823,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u78 Z2384 78),Z6878,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3417,Z7600,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5308 u87 87) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,Z6134,Z1935,Z1935⟩,⟨(R u53 Z2723 53),Z7074,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5508,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6386,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z7254,Z2882,Z2882⟩⟩,⟨⟨Z641,(R Z4929 u87 87),Z641,Z641⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5734 u48 48) u112 112) u120 120),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2241 u123 123),Z6674,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3208 u128 128),Z7449,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z746,Z5140,Z746,Z746⟩,⟨Z1712,(R (R Z5850 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2421,Z6914,Z2421,Z2421⟩,⟨Z3472,Z7658,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3725,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1087,Z5352,Z1087,Z1087⟩,⟨Z1973,Z6202,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z7133,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3883,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u92 Z1316 92),Z5565,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2149,Z6462,Z2149,Z2149⟩,⟨(R u121 Z2944 121),Z7287,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4968,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1541 96),(R Z5764 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2302,Z6754,Z2302,Z2302⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5182,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1765,(R Z5871 u120 120),Z1765,Z1765⟩,⟨(R Z2452 u112 112),Z6939,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3538,Z7744,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3763,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1124,Z1124⟩,⟨Z2007,Z6262,Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z7178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z535,Z4493,Z535,Z535⟩,⟨(R u92 Z1370 92),(R (R Z5656 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2183 u122 122),Z6550,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3010 57),Z7341,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z709,(R (R (R Z5038 u48 48) u112 112) u120 120),Z709,Z709⟩,⟨Z1573,(R (R Z5800 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2342,Z6823,Z2342,Z2342⟩,⟨Z3359,Z7531,Z3359,Z3359⟩⟩,⟨⟨Z885,(R (R (R Z5228 u48 48) u87 87) u112 112),Z885,Z885⟩,⟨(R Z1817 u67 67),Z6010,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2602,Z6974,Z2602,Z2602⟩,⟨Z3579,Z7777,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z5292 u48 48) u87 87) u112 112),Z943,Z943⟩,⟨(R u117 Z1905 117),Z6085,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2671,Z7025,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z340 4),Z3806,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),Z5479,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,Z6338,Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z7217,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z623 u14 14),Z4910,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1474,Z5696,Z1474,Z1474⟩,⟨Z2216,Z6622,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7421,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z732,Z5103,Z732,Z732⟩,⟨(R u96 Z1646 96),(R (R Z5838 u48 48) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u78 Z2394 78),Z6899,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3424,Z7621,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5317,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,Z6150,Z1945,Z1945⟩,⟨(R u53 Z2727 53),Z7080,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5531,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6409,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2918 57),Z7261,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4935 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5741,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6682,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3237,Z7455,Z3237,Z3237⟩⟩,⟨⟨Z750,Z5146,Z750,Z750⟩,⟨(R Z1735 u36 36),Z5855,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2440,Z6922,Z2440,Z2440⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3730,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1093,(R Z5369 u120 120),Z1093,Z1093⟩,⟨Z1977,Z6213,Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z7143,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z476,Z3889,Z476,Z476⟩,⟨(R u92 Z1326 92),(R (R Z5569 u48 48) u112 112),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2160,Z6478,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z7297,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4995 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1545 78),(R (R Z5771 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2316,Z6781,Z2316,Z2316⟩,⟨Z3325,Z7502,Z3325,Z3325⟩⟩,⟨⟨Z833,Z5192,Z833,Z833⟩,⟨(R Z1788 u36 36),Z5962,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6943,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3543,Z7751,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3780,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨Z2011,Z6278,Z2011,Z2011⟩,⟨(R u53 Z2763 53),Z7184,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4563 u48 48) u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1378,(R Z5668 u120 120),Z1378,Z1378⟩,⟨(R Z2188 u122 122),Z6558,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3014 57),Z7364,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z713,Z5042,Z713,Z713⟩,⟨(R u96 Z1585 96),(R Z5807 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2347,Z6839,Z2347,Z2347⟩,⟨Z3376,Z7544,Z3376,Z3376⟩⟩,⟨⟨Z897,(R (R (R Z5251 u48 48) u87 87) u112 112),Z897,Z897⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6022,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R Z2610 u122 122),Z6979,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,Z7784,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5296 u48 48) u87 87) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u117 Z1913 117),Z6102,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2691 u36 36),Z7038,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u4 Z347 4),Z3826,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5490 u48 48) u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6354,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u117 Z2844 117),Z7232,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4915,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1497,Z5707,Z1497,Z1497⟩,⟨Z2224,Z6642,Z2224,Z2224⟩,⟨(R u64 Z3171 64),Z7428,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z737,(R Z5111 u120 120),Z737,Z737⟩,⟨(R u1 Z1663 1),(R (R Z5842 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6905,Z2413,Z2413⟩,⟨Z3441,Z7646,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z5325,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,Z6170,Z1950,Z1950⟩,⟨(R u53 Z2732 53),Z7105,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5538 u120 120),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z7267,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4945 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1533,Z5750,Z1533,Z1533⟩,⟨(R u100 Z2270 100),Z6702,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7462,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z754,(R Z5153 u120 120),Z754,Z754⟩,⟨Z1743,Z5861,Z1743,Z1743⟩,⟨Z2444,Z6926,Z2444,Z2444⟩,⟨Z3500,Z7676,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z1985,Z6226,Z1985,Z1985⟩,⟨(R u117 Z2751 117),Z7156,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z500,(R (R Z4343 u48 48) u112 112),Z500,Z500⟩,⟨Z1355,(R Z5573 u120 120),Z1355,Z1355⟩,⟨Z2166,Z6534,Z2166,Z2166⟩,⟨(R u57 Z2953 57),Z7303,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z701 78),Z5010,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1565,(R Z5783 u120 120),Z1565,Z1565⟩,⟨Z2321,Z6797,Z2321,Z2321⟩,⟨Z3337,Z7509,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1793 100),Z5978,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6953,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,Z7759,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z289,Z3786,Z289,Z289⟩,⟨Z1137,Z5416,Z1137,Z1137⟩,⟨Z2016,Z6294,Z2016,Z2016⟩,⟨(R u117 Z2787 117),Z7192,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4663 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5680 u48 48) u112 112),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2193,Z6570,Z2193,Z2193⟩,⟨Z3060,Z7379,Z3060,Z3060⟩⟩,⟨⟨Z717,(R Z5063 u87 87),Z717,Z717⟩,⟨Z1592,(R Z5812 u120 120),Z1592,Z1592⟩,⟨Z2356,Z6850,Z2356,Z2356⟩,⟨Z3384,Z7571,Z3384,Z3384⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5263 u87 87),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6042,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2623,Z6997,Z2623,Z2623⟩,⟨Z3601,Z7791,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3621,Z7819,(R u1 Z5 1)⟩,⟨Z922,(R (R Z5273 u87 87) u120 120),Z922,Z922⟩,⟨(R u53 Z1879 53),Z6062,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u123 123),Z7004,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),Z3794,(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨Z1155,(R (R Z5447 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2024,Z6314,Z2024,Z2024⟩,⟨(R u53 Z2807 53),Z7198,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z599,(R Z4713 u120 120),Z599,Z599⟩,⟨Z1455,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1455,Z1455⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7401,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z722,Z5077,Z722,Z722⟩,⟨(R u96 Z1634 96),(R (R Z5820 u48 48) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u78 Z2381 78),Z6870,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3412,Z7591,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5305 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1929,Z6122,Z1929,Z1929⟩,⟨(R u100 Z2706 100),Z7051,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),Z5501,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6374,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u64 Z2877 64),Z7248,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4925 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z5730,Z1507,Z1507⟩,⟨(R Z2238 u123 123),Z6662,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7444,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z743,(R Z5134 u120 120),Z743,Z743⟩,⟨(R u65 Z1700 65),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2418,Z6911,Z2418,Z2418⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3719,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1076,Z5334,Z1076,Z1076⟩,⟨Z1969,Z6193,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z7128,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3880,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1311 u28 28),(R Z5555 u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨(R u121 Z2940 121),Z7283,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4959 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5757 u120 120),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R u64 Z3275 64),Z7477,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5175 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u100 Z1752 100),Z5866,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2449 u112 112),Z6936,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3530,Z7737,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z228,Z3750,Z228,Z228⟩,⟨Z1118,(R (R Z5390 u48 48) u112 112),Z1118,Z1118⟩,⟨Z2001,Z6253,Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z7168,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,(R Z4405 u120 120),Z515,Z515⟩,⟨Z1367,(R Z5583 u120 120),Z1367,Z1367⟩,⟨Z2175,Z6545,Z2175,Z2175⟩,⟨(R u57 Z3001 57),Z7338,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z706,(R (R Z5029 u48 48) u112 112),Z706,Z706⟩,⟨Z1570,(R (R Z5797 u48 48) u112 112),Z1570,Z1570⟩,⟨Z2332,Z6819,Z2332,Z2332⟩,⟨Z3353,Z7527,Z3353,Z3353⟩⟩,⟨⟨Z877,(R Z5217 u87 87),Z877,Z877⟩,⟨Z1803,Z5998,Z1803,Z1803⟩,⟨Z2582,Z6967,Z2582,Z2582⟩,⟨Z3575,Z7770,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7838,(R u1 Z12 1)⟩,⟨Z940,(R Z5284 u87 87),Z940,Z940⟩,⟨(R u53 Z1891 53),Z6078,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2667,Z7011,Z2667,Z2667⟩⟩,⟨⟨(R (R Z333 u67 67) u87 87),Z3801,(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨Z1195,(R (R Z5457 u48 48) u112 112),Z1195,Z1195⟩,⟨Z2028,Z6330,Z2028,Z2028⟩,⟨(R u53 Z2817 53),Z7209,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z620 u14 14),Z4905,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1471,Z5693,Z1471,Z1471⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7411,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z729,Z5092,Z729,Z729⟩,⟨(R u96 Z1640 96),Z5827,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2391,Z6889,Z2391,Z2391⟩,⟨Z3418,Z7601,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z5309 u87 87) u120 120),Z1023,Z1023⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7076,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6390,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z7255,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z651,(R (R (R Z4930 u48 48) u87 87) u112 112),Z651,Z651⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5735 u48 48) u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2242,Z6677,Z2242,Z2242⟩,⟨(R Z3209 u122 122),Z7450,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z747,(R (R Z5141 u48 48) u112 112),Z747,Z747⟩,⟨Z1720,(R (R Z5851 u48 48) u112 112),Z1720,Z1720⟩,⟨(R Z2426 u48 48),Z6915,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3475,Z7661,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3726,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1088,(R (R Z5356 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1974,Z6206,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z7134,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3884,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u92 Z1317 92),(R (R Z5566 u48 48) u112 112),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2151,Z6466,Z2151,Z2151⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7288,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4972 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5768 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2304,Z6755,Z2304,Z2304⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5186,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1777,Z5914,Z1777,Z1777⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6940,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,Z7745,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3775,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1125,(R (R Z5400 u48 48) u112 112),Z1125,Z1125⟩,⟨Z2008,Z6266,Z2008,Z2008⟩,⟨(R u53 Z2760 53),Z7179,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z538,Z4509,Z538,Z538⟩,⟨(R u92 Z1372 92),(R Z5659 u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2185 u122 122),Z6553,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3011 57),Z7353,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,(R (R Z5039 u48 48) u112 112),Z710,Z710⟩,⟨(R u96 Z1580 96),(R (R Z5801 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2344,Z6825,Z2344,Z2344⟩,⟨Z3372,Z7533,Z3372,Z3372⟩⟩,⟨⟨Z887,(R (R Z5231 u87 87) u120 120),Z887,Z887⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6014,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R Z2607 u122 122),Z6976,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3589,Z7778,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R (R Z5293 u48 48) u87 87) u112 112),Z958,Z958⟩,⟨(R u117 Z1907 117),Z6086,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,Z7027,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z341 4),Z3808,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R (R Z5481 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2034,Z6340,Z2034,Z2034⟩,⟨(R u53 Z2821 53),Z7221,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4911,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1485,(R Z5698 u120 120),Z1485,Z1485⟩,⟨Z2219,Z6630,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7424,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z733,Z5104,Z733,Z733⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R Z2395 u112 112),Z6901,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5320 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1946,Z6154,Z1946,Z1946⟩,⟨(R u53 Z2728 53),Z7087,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6410,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),Z7262,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4937,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1530 96),Z5745,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2266 u36 36),Z6689,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3257,Z7457,Z3257,Z3257⟩⟩,⟨⟨Z751,Z5148,Z751,Z751⟩,⟨(R Z1736 u36 36),Z5856,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2441,Z6923,Z2441,Z2441⟩,⟨Z3493,Z7671,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3732,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1098,Z5371,Z1098,Z1098⟩,⟨Z1982,Z6214,Z1982,Z1982⟩,⟨(R u117 Z2748 117),Z7146,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3891,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u92 Z1328 92),(R (R Z5570 u48 48) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2161,Z6482,Z2161,Z2161⟩,⟨(R u57 Z2950 57),Z7298,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z698 78),Z5000,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1546 78),(R (R Z5772 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2318,Z6783,Z2318,Z2318⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),(R Z5193 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u36 36),Z5966,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3546,Z7752,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3782,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1130,(R Z5408 u120 120),Z1130,Z1130⟩,⟨Z2012,Z6282,Z2012,Z2012⟩,⟨(R u117 Z2784 117),Z7185,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4649 u48 48) u112 112),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1393 u123 123),Z5671,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z7366,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,(R Z5043 u120 120),Z714,Z714⟩,⟨(R u96 Z1586 96),Z5808,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2348,Z6842,Z2348,Z2348⟩,⟨Z3378,Z7555,Z3378,Z3378⟩⟩,⟨⟨Z899,(R (R Z5254 u87 87) u120 120),Z899,Z899⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6030,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R Z2611 u122 122),Z6980,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3595,Z7785,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z5297 u48 48) u87 87) u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1914 117),Z6106,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2692 u36 36),Z7045,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R (R Z5491 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u36 36),Z6361,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2846 117),Z7233,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4916,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,(R (R Z5710 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2228,Z6646,Z2228,Z2228⟩,⟨(R u64 Z3172 64),Z7429,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z738,Z5114,Z738,Z738⟩,⟨Z1680,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1680,Z1680⟩,⟨Z2414,Z6907,Z2414,Z2414⟩,⟨Z3446,Z7647,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3710,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),Z5326,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R u53 Z2735 53),Z7110,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨Z1293,Z5540,Z1293,Z1293⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z7268,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4948 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),Z5753,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2271,Z6716,Z2271,Z2271⟩,⟨(R Z3263 u123 123),Z7463,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z755,(R (R Z5158 u48 48) u112 112),Z755,Z755⟩,⟨Z1744,Z5862,Z1744,Z1744⟩,⟨Z2445,Z6928,Z2445,Z2445⟩,⟨Z3501,Z7683,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3738,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,(R Z5378 u120 120),Z1108,Z1108⟩,⟨Z1986,Z6234,Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z7158,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z505,Z4373,Z505,Z505⟩,⟨Z1358,Z5575,Z1358,Z1358⟩,⟨Z2167,Z6537,Z2167,Z2167⟩,⟨(R u57 Z2954 57),Z7304,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5014 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1566,(R Z5785 u120 120),Z1566,Z1566⟩,⟨Z2322,Z6798,Z2322,Z2322⟩,⟨Z3339,Z7510,Z3339,Z3339⟩⟩,⟨⟨Z859,(R (R Z5204 u87 87) u120 120),Z859,Z859⟩,⟨(R u100 Z1796 100),Z5982,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2560,Z6959,Z2560,Z2560⟩,⟨Z3566,Z7760,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z301,Z3787,Z301,Z301⟩,⟨Z1146,Z5417,Z1146,Z1146⟩,⟨Z2018,Z6298,Z2018,Z2018⟩,⟨(R u117 Z2788 117),Z7193,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4665 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5685,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2194,Z6574,Z2194,Z2194⟩,⟨(R u64 Z3064 64),Z7384,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z718,(R (R (R Z5066 u48 48) u87 87) u112 112),Z718,Z718⟩,⟨Z1595,(R Z5813 u120 120),Z1595,Z1595⟩,⟨Z2365,Z6851,Z2365,Z2365⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5264 u87 87) u120 120),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6046,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2634,Z6998,Z2634,Z2634⟩,⟨Z3602,Z7792,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3629,Z7821,(R u1 Z7 1)⟩,⟨Z930,(R (R (R Z5278 u48 48) u87 87) u112 112),Z930,Z930⟩,⟨(R u53 Z1883 53),Z6070,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2663 u123 123),Z7005,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3795,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1182,Z5448,Z1182,Z1182⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨(R u53 Z2808 53),Z7199,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z615,(R Z4715 u120 120),Z615,Z615⟩,⟨Z1464,(R (R Z5690 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2204,Z6594,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7402,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z723,(R (R Z5081 u48 48) u112 112),Z723,Z723⟩,⟨(R u96 Z1635 96),(R (R Z5821 u48 48) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2382,Z6871,Z2382,Z2382⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3677,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u4 Z982 4),(R Z5306 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,Z6129,Z1931,Z1931⟩,⟨(R (R Z2714 u84 84) u120 120),Z7056,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5502,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨Z2878,Z7251,Z2878,Z2878⟩⟩,⟨⟨Z637,(R Z4926 u87 87),Z637,Z637⟩,⟨Z1509,(R (R Z5732 u48 48) u112 112),Z1509,Z1509⟩,⟨(R Z2239 u123 123),Z6666,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7447,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z744,Z5137,Z744,Z744⟩,⟨(R u65 Z1703 65),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2419,Z6912,Z2419,Z2419⟩,⟨Z3470,Z7655,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z175,Z3721,Z175,Z175⟩,⟨Z1082,(R Z5336 u120 120),Z1082,Z1082⟩,⟨Z1971,Z6194,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z7129,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3881,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1312 u28 28),(R (R Z5559 u48 48) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2145,Z6453,Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z7284,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4960,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1539 96),(R (R Z5761 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2299,Z6739,Z2299,Z2299⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z7479,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R Z5176 u48 48) u112 112),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1755,Z5867,Z1755,Z1755⟩,⟨(R Z2450 u112 112),Z6937,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3531,Z7738,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z244,Z3753,Z244,Z244⟩,⟨Z1121,(R (R Z5397 u48 48) u112 112),Z1121,Z1121⟩,⟨Z2002,Z6254,Z2002,Z2002⟩,⟨(R u53 Z2757 53),Z7173,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,(R Z4407 u120 120),Z517,Z517⟩,⟨(R u92 Z1368 92),Z5585,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2177,Z6546,Z2177,Z2177⟩,⟨(R u57 Z3002 57),Z7339,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z707,(R (R Z5036 u48 48) u112 112),Z707,Z707⟩,⟨Z1571,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1571,Z1571⟩,⟨Z2334,Z6820,Z2334,Z2334⟩,⟨Z3355,Z7528,Z3355,Z3355⟩⟩,⟨⟨Z879,(R Z5221 u87 87),Z879,Z879⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨Z2585,Z6972,Z2585,Z2585⟩,⟨Z3577,Z7771,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7840,(R u1 Z13 1)⟩,⟨Z941,(R (R (R Z5285 u48 48) u87 87) u112 112),Z941,Z941⟩,⟨(R u117 Z1900 117),Z6081,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,Z7018,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,(R (R Z5466 u48 48) u112 112),Z1198,Z1198⟩,⟨Z2029,Z6333,Z2029,Z2029⟩,⟨(R u53 Z2818 53),Z7211,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z621 u14 14),Z4906,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1472,(R Z5694 u120 120),Z1472,Z1472⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7414,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z730,(R (R Z5095 u48 48) u112 112),Z730,Z730⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5833 u120 120),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u78 Z2392 78),Z6893,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3420,Z7602,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5312 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,Z6142,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z7077,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5528 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),Z6394,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z7258,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4931 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1527 96),(R (R Z5736 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2245,Z6678,Z2245,Z2245⟩,⟨Z3211,Z7451,Z3211,Z3211⟩⟩,⟨⟨Z748,Z5142,Z748,Z748⟩,⟨Z1729,(R (R Z5852 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2438,Z6917,Z2438,Z2438⟩,⟨Z3477,Z7663,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3727,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1090,Z5365,Z1090,Z1090⟩,⟨Z1975,Z6209,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z7135,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3885,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R (R Z5567 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2154,Z6470,Z2154,Z2154⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4975 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),(R (R Z5769 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2308,Z6758,Z2308,Z2308⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z5189 u120 120),Z811,Z811⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6941,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,Z7748,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3776,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,(R (R Z5401 u48 48) u112 112),Z1126,Z1126⟩,⟨Z2009,Z6270,Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z7180,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4511,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u92 Z1373 92),Z5663,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2186 u122 122),Z6554,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3012 57),Z7358,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z711,(R (R Z5040 u48 48) u112 112),Z711,Z711⟩,⟨(R u96 Z1582 96),Z5802,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2345,Z6826,Z2345,Z2345⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩,⟨⟨Z888,(R Z5233 u87 87),Z888,Z888⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6018,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R Z2608 u122 122),Z6977,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3591,Z7779,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1909 117),Z6094,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2679,Z7031,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z345 4),Z3809,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R Z5488 u48 48) u112 112),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2040,Z6342,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z7228,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4912,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1495,Z5699,Z1495,Z1495⟩,⟨Z2220,Z6634,Z2220,Z2220⟩,⟨Z3158,Z7426,Z3158,Z3158⟩⟩,⟨⟨Z735,Z5105,Z735,Z735⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5840 u48 48) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2401,Z6902,Z2401,Z2401⟩,⟨Z3427,Z7643,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z5321,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1947,Z6158,Z1947,Z1947⟩,⟨(R u53 Z2729 53),Z7098,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),Z7263,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4938,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1531,(R Z5748 u120 120),Z1531,Z1531⟩,⟨(R (R Z2267 u36 36) u48 48),Z6690,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7458,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z752,(R (R Z5150 u48 48) u112 112),Z752,Z752⟩,⟨(R Z1738 u36 36),(R Z5859 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2442,Z6924,Z2442,Z2442⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3733,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1100,Z5374,Z1100,Z1100⟩,⟨Z1983,Z6218,Z1983,Z1983⟩,⟨(R u117 Z2749 117),Z7150,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4161 u48 48) u112 112),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R Z1339 u122 122),(R (R Z5571 u48 48) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2163,Z6486,Z2163,Z2163⟩,⟨(R u57 Z2951 57),Z7299,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5005 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1553,(R (R Z5773 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2319,Z6787,Z2319,Z2319⟩,⟨Z3331,Z7504,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z5197 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u36 36),Z5970,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6947,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,Z7756,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3783,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1134,Z5411,Z1134,Z1134⟩,⟨Z2013,Z6284,Z2013,Z2013⟩,⟨(R u117 Z2785 117),Z7186,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4653 u48 48) u112 112),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5673 u48 48) u112 112),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2190,Z6561,Z2190,Z2190⟩,⟨Z3052,Z7367,Z3052,Z3052⟩⟩,⟨⟨Z715,Z5049,Z715,Z715⟩,⟨(R u96 Z1589 96),Z5809,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2353,Z6845,Z2353,Z2353⟩,⟨Z3380,Z7562,Z3380,Z3380⟩⟩,⟨⟨Z908,(R Z5257 u87 87),Z908,Z908⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6034,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2621,Z6992,Z2621,Z2621⟩,⟨Z3596,Z7787,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5298 u87 87),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u117 Z1917 117),Z6110,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z7047,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),(R (R Z5492 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6362,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7234,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4917 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,(R Z5713 u120 120),Z1499,Z1499⟩,⟨Z2230,Z6653,Z2230,Z2230⟩,⟨(R u64 Z3173 64),Z7430,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z739,Z5128,Z739,Z739⟩,⟨(R u65 Z1689 65),(R (R Z5844 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z6908,Z2415,Z2415⟩,⟨Z3462,Z7648,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3712,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z5329,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6178,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z7112,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨Z1294,(R (R Z5544 u48 48) u112 112),Z1294,Z1294⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7269,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4950,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1535,(R (R Z5754 u48 48) u112 112),Z1535,Z1535⟩,⟨(R u100 Z2276 100),Z6719,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u64 Z3265 64),Z7464,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z756,(R (R Z5165 u48 48) u112 112),Z756,Z756⟩,⟨Z1746,(R Z5863 u120 120),Z1746,Z1746⟩,⟨Z2446,Z6929,Z2446,Z2446⟩,⟨Z3505,Z7685,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3739,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,Z5380,Z1113,Z1113⟩,⟨Z1990,Z6238,Z1990,Z1990⟩,⟨Z2753,Z7161,Z2753,Z2753⟩⟩,⟨⟨Z506,Z4381,Z506,Z506⟩,⟨Z1359,Z5576,Z1359,Z1359⟩,⟨Z2169,Z6538,Z2169,Z2169⟩,⟨(R u57 Z2955 57),Z7310,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z703 78),Z5015,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1567,Z5788,Z1567,Z1567⟩,⟨Z2323,Z6800,Z2323,Z2323⟩,⟨Z3341,Z7522,Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z5207 u87 87),Z864,Z864⟩,⟨(R u100 Z1797 100),Z5989,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2573,Z6961,Z2573,Z2573⟩,⟨Z3568,Z7761,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z302,Z3789,Z302,Z302⟩,⟨Z1151,Z5419,Z1151,Z1151⟩,⟨Z2021,Z6302,Z2021,Z2021⟩,⟨(R u117 Z2789 117),Z7194,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4667 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z5686,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨Z2195,Z6577,Z2195,Z2195⟩,⟨(R u64 Z3069 64),Z7386,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z719,(R (R Z5069 u87 87) u120 120),Z719,Z719⟩,⟨Z1598,(R (R Z5817 u48 48) u112 112),Z1598,Z1598⟩,⟨(R (R Z2374 u14 14) u48 48),Z6852,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3386,Z7574,Z3386,Z3386⟩⟩,⟨⟨(R Z915 u66 66),(R Z5266 u87 87),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6050,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2635,Z6999,Z2635,Z2635⟩,⟨Z3603,Z7805,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7827,(R u1 Z8 1)⟩,⟨Z935,(R (R Z5281 u87 87) u120 120),Z935,Z935⟩,⟨(R u53 Z1885 53),Z6074,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2665 u123 123),Z7006,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),Z3799,(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨Z1186,Z5449,Z1186,Z1186⟩,⟨Z2026,Z6322,Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z7200,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z618,Z4731,Z618,Z618⟩,⟨Z1469,(R (R Z5691 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2206,Z6602,Z2206,Z2206⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7405,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z724,(R Z5084 u120 120),Z724,Z724⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5822 u48 48) u112 112),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u78 Z2383 78),Z6872,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3415,Z7599,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5307 u87 87) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1933,Z6130,Z1933,Z1933⟩,⟨(R u53 Z2722 53),Z7066,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5505 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2879 64),Z7253,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z639,(R Z4927 u87 87),Z639,Z639⟩,⟨Z1518,(R (R Z5733 u48 48) u112 112),Z1518,Z1518⟩,⟨(R Z2240 u123 123),Z6668,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7448,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z745,Z5138,Z745,Z745⟩,⟨Z1706,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1706,Z1706⟩,⟨Z2420,Z6913,Z2420,Z2420⟩,⟨Z3471,Z7656,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3722,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1084,Z5339,Z1084,Z1084⟩,⟨Z1972,Z6197,Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z7132,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,Z3882,Z464,Z464⟩,⟨Z1313,Z5564,Z1313,Z1313⟩,⟨Z2147,Z6454,Z2147,Z2147⟩,⟨(R u121 Z2943 121),Z7285,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4961,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5762,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2300,Z6746,Z2300,Z2300⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7483,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5177 u48 48) u112 112),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R Z1763 u66 66),Z5868,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2451 u112 112),Z6938,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3534,Z7743,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3756,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,(R (R Z5398 u48 48) u112 112),Z1123,Z1123⟩,⟨Z2003,Z6258,Z2003,Z2003⟩,⟨(R u53 Z2758 53),Z7176,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z531,(R (R Z4487 u48 48) u112 112),Z531,Z531⟩,⟨(R u92 Z1369 92),Z5586,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2180,Z6549,Z2180,Z2180⟩,⟨(R u57 Z3003 57),Z7340,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z708,(R (R Z5037 u48 48) u112 112),Z708,Z708⟩,⟨Z1572,(R (R Z5799 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2336,Z6821,Z2336,Z2336⟩,⟨Z3357,Z7529,Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z5223 u87 87),Z882,Z882⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨Z2599,Z6973,Z2599,Z2599⟩,⟨Z3578,Z7772,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,Z7843,(R u1 Z14 1)⟩,⟨Z942,(R Z5290 u87 87),Z942,Z942⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2670,Z7023,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z339 4),Z3805,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R (R Z5474 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z6334,Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z7213,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z622 u14 14),Z4907,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1473,Z5695,Z1473,Z1473⟩,⟨Z2215,Z6618,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7417,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z731,Z5101,Z731,Z731⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5837,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R u78 Z2393 78),Z6895,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3422,Z7619,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1030 53),Z5315,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1942,Z6146,Z1942,Z1942⟩,⟨(R u53 Z2726 53),Z7078,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z6402,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2917 57),Z7259,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4933 u87 87) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1528 96),(R (R Z5737 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6680,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u64 Z3221 64),Z7453,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z749,Z5143,Z749,Z749⟩,⟨(R Z1734 u36 36),Z5854,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2439,Z6920,Z2439,Z2439⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1091,(R (R Z5366 u48 48) u112 112),Z1091,Z1091⟩,⟨Z1976,Z6210,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z7141,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3886,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u92 Z1325 92),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2157,Z6474,Z2157,Z2157⟩,⟨(R u57 Z2948 57),Z7295,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4977,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1544,(R (R (R Z5770 u48 48) u112 112) u120 120),Z1544,Z1544⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3323,Z7499,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z5191,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z5958,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6942,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3542,Z7750,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3778,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1127,(R (R Z5402 u48 48) u112 112),Z1127,Z1127⟩,⟨Z2010,Z6274,Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z7182,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4527 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u92 Z1375 92),(R (R Z5665 u48 48) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2187 u122 122),Z6557,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3013 57),Z7359,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,(R (R Z5041 u48 48) u112 112),Z712,Z712⟩,⟨(R u96 Z1583 96),Z5804,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z6827,Z2346,Z2346⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨Z895,(R Z5234 u87 87),Z895,Z895⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6020,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2609,Z6978,Z2609,Z2609⟩,⟨Z3593,Z7783,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5295 u48 48) u87 87) u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1911 117),Z6101,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2690 u36 36),Z7034,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R (R Z5489 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨(R u117 Z2843 117),Z7229,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4914 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1496,(R Z5704 u120 120),Z1496,Z1496⟩,⟨Z2222,Z6638,Z2222,Z2222⟩,⟨(R u64 Z3170 64),Z7427,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z736,(R (R Z5108 u48 48) u112 112),Z736,Z736⟩,⟨Z1659,(R (R Z5841 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2412,Z6904,Z2412,Z2412⟩,⟨Z3430,Z7645,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1039 53),(R Z5323 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1949,Z6162,Z1949,Z1949⟩,⟨(R u53 Z2731 53),Z7101,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z5536,Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z7266,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4942,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),(R Z5749 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2268 u36 36) u48 48),Z6694,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7459,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z753,Z5152,Z753,Z753⟩,⟨(R u100 Z1740 100),Z5860,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2443,Z6925,Z2443,Z2443⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3735,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1101,(R (R Z5375 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1984,Z6222,Z1984,Z1984⟩,⟨(R u117 Z2750 117),Z7152,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,(R (R Z4285 u48 48) u112 112),Z493,Z493⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨Z2164,Z6533,Z2164,Z2164⟩,⟨(R u57 Z2952 57),Z7301,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z700 78),Z5007,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1564,Z5777,Z1564,Z1564⟩,⟨Z2320,Z6791,Z2320,Z2320⟩,⟨Z3335,Z7506,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R Z5198 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5974,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6949,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,Z7757,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z281,Z3784,Z281,Z281⟩,⟨Z1135,(R Z5414 u120 120),Z1135,Z1135⟩,⟨Z2014,Z6286,Z2014,Z2014⟩,⟨(R u117 Z2786 117),Z7190,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4661 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u92 Z1424 92),(R Z5676 u120 120),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2191,Z6562,Z2191,Z2191⟩,⟨(R u64 Z3058 64),Z7368,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z716,(R Z5052 u120 120),Z716,Z716⟩,⟨Z1591,(R Z5811 u120 120),Z1591,Z1591⟩,⟨Z2354,Z6848,Z2354,Z2354⟩,⟨Z3382,Z7568,Z3382,Z3382⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R (R Z5261 u48 48) u87 87) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6038,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2622,Z6995,Z2622,Z2622⟩,⟨Z3599,Z7788,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z5302 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u100 Z2695 100),Z7048,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R Z5493 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6366,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z2865,Z7235,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z633 78),Z4919,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1500,(R (R Z5718 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2233,Z6654,Z2233,Z2233⟩,⟨(R u64 Z3174 64),Z7431,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z740,(R (R Z5131 u48 48) u112 112),Z740,Z740⟩,⟨(R u65 Z1694 65),(R (R Z5845 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2416,Z6909,Z2416,Z2416⟩,⟨Z3465,Z7649,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5330,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z7113,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,⟨Z1305,(R Z5547 u120 120),Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z6434,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7279,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4952,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),Z5755,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u100 Z2282 100),Z6721,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 Z3266 64),Z7470,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z758,(R (R Z5172 u48 48) u112 112),Z758,Z758⟩,⟨(R u100 Z1749 100),(R Z5864 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2447,Z6930,Z2447,Z2447⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3741,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,(R (R Z5383 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1995,Z6242,Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z7165,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z512,(R (R Z4393 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5577 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6541,Z2171,Z2171⟩,⟨(R u57 Z2956 57),Z7334,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z704 78),Z5019,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1568,(R (R Z5789 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2325,Z6803,Z2325,Z2325⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩,⟨⟨Z873,(R Z5210 u87 87),Z873,Z873⟩,⟨(R u100 Z1799 100),Z5990,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2576,Z6962,Z2576,Z2576⟩,⟨Z3570,Z7763,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z303,Z3791,Z303,Z303⟩,⟨Z1153,(R (R Z5424 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2022,Z6309,Z2022,Z2022⟩,⟨(R Z2805 u120 120),Z7196,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4669 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R (R Z5687 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2196,Z6578,Z2196,Z2196⟩,⟨(R Z3076 u28 28),Z7388,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z720,(R Z5072 u87 87),Z720,Z720⟩,⟨(R Z1605 u87 87),(R (R Z5818 u48 48) u112 112),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2379,Z6853,Z2379,Z2379⟩,⟨Z3388,Z7576,Z3388,Z3388⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R Z5267 u87 87),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2639,Z7001,Z2639,Z2639⟩,⟨Z3613,Z7806,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36732 ok36732)
