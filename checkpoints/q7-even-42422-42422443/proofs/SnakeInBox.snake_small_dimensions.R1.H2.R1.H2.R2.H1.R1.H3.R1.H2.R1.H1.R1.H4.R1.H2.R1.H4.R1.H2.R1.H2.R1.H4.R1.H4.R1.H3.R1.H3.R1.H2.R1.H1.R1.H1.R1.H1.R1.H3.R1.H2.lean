import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 7010591501604692099110) (lf 90117)) (node (lf 100616656707747) (lf 1026938371845161046) (lf 100616656707747) (lf 100616656707747)) (node (lf 111063963566275) (lf 139652339056726) (lf 111063963566275) (lf 111063963566275)) (node (lf 107598678076773038304280612) (lf 90169483231246) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646761) (lf 3514795) (lf 882808887232200764) (lf 1646761)) (node (lf 130304007577741) (lf 119858445107246) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 136347495596110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811083) (lf 96766955749396) (lf 811083) (lf 811083))) (node (node (lf 10182836929063844724740) (lf 981879282806915077) (lf 14898937948) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 12617996333166656897046) (lf 9372081021903331885156) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1085497268139327664) (lf 7969822184643240591382) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 103364831690892) (lf 688133) (lf 103364831690892) (lf 103364831690892)) (node (lf 1116994424628740264) (lf 102260219166778) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 12839492374438441861204) (lf 7010510422517748121612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3260675) (lf 118757591285786) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3342661) (lf 122056931524646) (lf 1335431)) (node (lf 3825541157) (lf 1117018059967332359) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 136354743648356) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 101164599672846) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3441003) (lf 108864402407486) (lf 13624369291)) (node (lf 34637904994319) (lf 8855401021365870575662) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 1080989262411497550) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501029) (lf 107762072190996) (lf 8389501029) (lf 8389501029))) (node (node (lf 7896026202252887867526) (lf 95666571935790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025196665124454420) (lf 131953610063926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603545) (lf 11140882470) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852564533) (lf 8560145016600784257046) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079631) (lf 15436128358) (lf 4228079631) (lf 4228079631)) (node (lf 104466222637210) (lf 9298122885732774887482) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451407) (lf 8191291194421656813580) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 7674701306558673305632) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3244369) (lf 11811913776) (lf 1613957)) (node (lf 3154485291) (lf 8043618180232095678508) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 126450682937420) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 107761669537806) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95667109314694) (lf 3375481) (lf 936856480807256132) (lf 95667109314694)) (node (lf 96218744414351) (lf 8855256909476329340980) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430984) (lf 1035953265466703956) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584210991) (lf 7305604289999667413014) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393367) (lf 12080701492) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 1116992771199762486) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 118753900331096) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988130267192) (lf 999881586957320214) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 15301640268) (lf 12685058221) (lf 12685058221)) (node (lf 139652943790294) (lf 6493929531958414721038) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211553) (lf 118757993938976) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3277145) (lf 8191246182614638837816) (lf 598057)) (node (lf 33538124898341) (lf 1080958476085739564) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1144034160575987788) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 7010438369321756573716) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715085) (lf 3441023) (lf 13288308806) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 98961281613876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076821) (lf 9298194958719975735382) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 87970996813846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 9372080996614564446262) (lf 66524279136309) (lf 66524279136309)) (node (lf 14899962058) (lf 8191020978444014092300) (lf 14899962058) (lf 14899962058)) (node (lf 14020088509751603462204) (lf 792718202986954778) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 125905692565667) (lf 119855827861582) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911309487) (lf 14362001492) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179297) (lf 7674539167076483022862) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 103365099356196) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 103365233573926) (lf 286727)) (node (lf 127005875364007) (lf 1117010364392734806) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 131956025983066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8191102044336818536462) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812045835) (lf 3457381) (lf 108864268189756) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 1035945568885194830) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 828743701471100948) (lf 1958125) (lf 1958125))) (node (node (lf 12147925139) (lf 1035922479140667399) (lf 12147925139) (lf 12147925139)) (node (lf 3959840787) (lf 837769591484006454) (lf 3959840787) (lf 3959840787)) (node (lf 14967054551) (lf 9372081032898448162936) (lf 14967054551) (lf 14967054551)) (node (lf 811091) (lf 7010609507207108591638) (lf 811091) (lf 811091))) (node (node (lf 2214813711) (lf 14362386518) (lf 2214813711) (lf 2214813711)) (node (lf 1116994424494424216) (lf 1026922976333381690) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034767) (lf 96766418878476) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 127553684439066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3342663) (lf 101166881374256) (lf 1597579)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 136354877866086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 103363622961166) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 118760007204926) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 9371927869829187059758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 1144050653250650190) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 8191291198819703324692) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 1026916381612605486) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 100060793241654) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 11812167728) (lf 66526426865737) (lf 66526426865737)) (node (lf 2040023) (lf 882787996511272982) (lf 2040023) (lf 2040023))) (node (node (lf 6375530511) (lf 16107044871) (lf 6375530511) (lf 6375530511)) (node (lf 1548349) (lf 9150566947541339553850) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 999876089399181324) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 104464342564896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3424597) (lf 7969840217733447778360) (lf 319495)) (node (lf 3959775267) (lf 117659287601196) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 139646433083468) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 108861181181966) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473615) (lf 3473785) (lf 972885277826285636) (lf 3288473615)) (node (lf 131404458745999) (lf 12080218164) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080987069898621072) (lf 1144040757645852756) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735119) (lf 8191048005539336503318) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 1116991672560844852) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091751) (lf 9298122883533751631926) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187843141784) (lf 5534662810227242549260) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16711884985) (lf 122055857782806) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476983971) (lf 119855693643852) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 16912449612) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690051105) (lf 7231799294908138962958) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 122056528871456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3391835) (lf 114361557975096) (lf 1253511)) (node (lf 33538393350157) (lf 9371954890327439704108) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 1035953265466703948) (lf 14698504387) (lf 14698504387)) (node (lf 9150634525732254580904) (lf 82473304375316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071633) (lf 100064618266629) (lf 8191327260602071187536) (lf 14027071633)) (node (lf 97318524526737) (lf 981883680853704756) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762089264516544363790356) (lf 9372081014206750490710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 7010510428015306260502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797005) (lf 1135007170716205110) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 117660227125306) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122060489179290) (lf 7231799293808627335180) (lf 122060489179290) (lf 122060489179290)) (node (lf 16980476092) (lf 846761398515499034) (lf 16980476092) (lf 16980476092))) (node (node (lf 125906229469349) (lf 136348502523982) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015844192430) (lf 15435874388) (lf 105015844192430) (lf 105015844192430)) (node (lf 1013431976446263456) (lf 84671925010446) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 107763145932836) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3309885) (lf 7969849215037097885734) (lf 286739)) (node (lf 8486322024707362447494) (lf 1080983766262743130) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 109964384813188) (lf 125359358771296) (lf 109964384813188) (lf 109964384813188)) (node (lf 127558718357668) (lf 792711605917188110) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 9597722763) (lf 3408231) (lf 118759872987196) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 963865983540903982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271347279) (lf 1144031961552699470) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958059) (lf 8560136008302017871892) (lf 1958059) (lf 1958059))) (node (node (lf 3691192343) (lf 1080958476085460999) (lf 3691192343) (lf 3691192343)) (node (lf 29140480991253) (lf 12214435894) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 78071970103310) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8191201127926667378710) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128791) (lf 14630469639) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124558541550665770) (lf 963872580610719802) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 846753701934104588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 792721501521838112) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 104465416306736) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144046255204073479) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575462789254) (lf 138554572243056) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755045) (lf 855762000700489742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 3457393) (lf 122058542137406) (lf 774698310208405636)) (node (lf 105015240155307) (lf 9150611976940543574062) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418129) (lf 1080981565829988436) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177901) (lf 9932865556) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797333) (lf 1135002772669693998) (lf 2214797333) (lf 2214797333)) (node (lf 101167217803412) (lf 100061195911222) (lf 101167217803412) (lf 101167217803412)) (node (lf 103972048137830297449857048) (lf 12348842040) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089143) (lf 8191246163922941165590) (lf 2089143) (lf 2089143))) (node (node (lf 10551960982613844508686) (lf 16643981319) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 68723570810925) (lf 9298276008120105762874) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 5534689832924518449166) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326229) (lf 8191237162221244547104) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3408215) (lf 103366441533496) (lf 1368199)) (node (lf 11745452195) (lf 131952938975276) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 136347495596108) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 8191327224318187470862) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3391869) (lf 122058944790596) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 119858847760436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1135043453861691476) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 6789122477532624715798) (lf 17114734831) (lf 17114734831))) (node (node (lf 7969822190145161576596) (lf 12214255621) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639143) (lf 9150566945342316298294) (lf 12416639143) (lf 12416639143)) (node (lf 51133398278171) (lf 7305550241306580729868) (lf 51133398278171) (lf 51133398278171)) (node (lf 1040507) (lf 7010483408616565243930) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 131948912148487) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705591) (lf 14630469710) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 8191029986742780477454) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162407) (lf 91270471270436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3539291) (lf 999900278654992440) (lf 1253509)) (node (lf 97318390292645) (lf 819750794793762862) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688525) (lf 1117019159478976588) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 7969714097152671875092) (lf 893027) (lf 893027))) (node (node (lf 1543675923) (lf 11543830572) (lf 13959397456) (lf 1543675923)) (node (lf 132503030833321) (lf 1026919677798547508) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400518164) (lf 9298194960918998990938) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856689) (lf 6789194535126662774806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684845197) (lf 963872583899070522) (lf 12684845197) (lf 12684845197)) (node (lf 101717107974313) (lf 126456320278586) (lf 101717107974313) (lf 101717107974313)) (node (lf 51133398294605) (lf 7010483400919983849484) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884832075838) (lf 8191210137324945391642) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8412526037914533249156) (lf 117656804573268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796011694) (lf 17046683732) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709555343520) (lf 7010483402019495477262) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424567) (lf 999889283538714660) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 108862791794726) (lf 1335429)) (node (lf 3288670247) (lf 1144037459110920199) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 13208364209916567371846) (lf 7305739393590442262542) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 10403045515) (lf 3260777) (lf 127555966140476) (lf 10403045515)) (node (lf 26941189349391) (lf 1080959575597367342) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1135026961187029070) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 7305793440084505690132) (lf 7584194661) (lf 7584194661))) (node (node (lf 5838921751) (lf 1144008872278605868) (lf 5838921751) (lf 5838921751)) (node (lf 33538661720085) (lf 119858981978166) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 936830092997951508) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 7674701301061115166742) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858209) (lf 15301640197) (lf 6375858209) (lf 6375858209)) (node (lf 94905178124557991190806554) (lf 1144016568389894202) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620447) (lf 7969876222341210996748) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 101165807632416) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3457359) (lf 108863462883376) (lf 565253)) (node (lf 12416589993) (lf 7895990184446622285868) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 139654889193596) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 7674728318260832927758) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723237347941498886) (lf 3424627) (lf 8191246189211708604484) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 9372080992216517935150) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461298454544) (lf 1080983764853276756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 6493947550754970746902) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796967) (lf 1135007169977630774) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 104460249169982) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 8191291199919214952470) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455625232) (lf 16912449543) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 688204) (lf 139100906021045) (lf 139100906021045)) (node (lf 123160269373654) (lf 8191020979543525720078) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277079) (lf 108862389141536) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3539287) (lf 882806688208945208) (lf 204807)) (node (lf 12550758539) (lf 981879282807177260) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1008926169741606988) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 9530212366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956877) (lf 3506557) (lf 972886377337913414) (lf 9731956877)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114718383) (lf 7674566193072293806102) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698111123) (lf 100064618446902) (lf 14698111123) (lf 14698111123)) (node (lf 12819292311) (lf 9298194941127789690934) (lf 12819292311) (lf 12819292311)) (node (lf 104576584825608357357895706) (lf 78074720927756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347548) (lf 720660608948895770) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414891845003001860) (lf 139647037456460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 16107044942) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 6789095451536813932558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 96768029491236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3318163) (lf 7969849227131725791292) (lf 1384593)) (node (lf 97318390243469) (lf 11677564974) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 1144050653250650188) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 8560027921910960783380) (lf 909411) (lf 909411))) (node (node (lf 10403094675) (lf 94567060308012) (lf 14496268376) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 9371927873127721943092) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 8486529217773582450784) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 96767089967126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12684796045) (lf 1105996) (lf 12684796045) (lf 12684796045)) (node (lf 136901614297241) (lf 139650460008506) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057749) (lf 8191075021639542636556) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114718399) (lf 107762474844186) (lf 17114718399) (lf 17114718399))) (node (node (lf 88858040197222780681601030) (lf 139646903238740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97322144410151951708749891) (lf 126458199326806) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 720654011879129102) (lf 1876069) (lf 1876069)) (node (lf 3227961) (lf 6789194543922755797030) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7231952430489609371686) (lf 548869)) (node (lf 100617059377319) (lf 1035945570965700694) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 7010510423617259749390) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 107764756545596) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 123156980039726) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 138546787287118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811051) (lf 6936804515414115024916) (lf 811051) (lf 811051))) (node (node (lf 10182981044251920580612) (lf 981879285827190828) (lf 15570108508) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 9372026952319524274228) (lf 3959857203) (lf 3959857203)) (node (lf 12617996333166656798742) (lf 9298276032309361573990) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 958563) (lf 8191183113528157863958) (lf 958563) (lf 958563))) (node (node (lf 103364428988556) (lf 1089620) (lf 103364428988556) (lf 103364428988556)) (node (lf 1116994424628740248) (lf 963872580610670650) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839492374438441861196) (lf 7231916387398939181068) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3416479) (lf 999883785980575770) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3162439) (lf 127554489745446) (lf 1597575)) (node (lf 7046766629) (lf 1117018060974129252) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 138553766936676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 7010609502809062080526) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3457387) (lf 936853182272372798) (lf 1155085)) (node (lf 61026184060943) (lf 9298122879135705120814) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 1135032458745249870) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693645) (lf 8191246162823429537812) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870386017198214) (lf 95666571952174) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 11141079078) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 104463671476246) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375563279) (lf 15436144742) (lf 6375563279) (lf 6375563279)) (node (lf 855787295844155546) (lf 9371909862027747311674) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087631) (lf 114358605185036) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3260753) (lf 122057602613296) (lf 1105927)) (node (lf 3020251171) (lf 11543347244) (lf 3020251171) (lf 3020251171)) (node (lf 7047028805) (lf 131948912164940) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 891790797719519246) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3408249) (lf 8191291225207982391364) (lf 1187857)) (node (lf 105015105904783) (lf 102266661453876) (lf 105015105904783) (lf 105015105904783)) (node (lf 123159329702032) (lf 1117018059967332436) (lf 123159329702032) (lf 123159329702032)) (node (lf 8523735143) (lf 7674539171474529533974) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579666835947558) (lf 1135007169977679926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1008925627905540248) (lf 14496325720) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419988130136120) (lf 1044917583902113814) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 15435874380) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 6789077437138304417806) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 999887084515459104) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3293529) (lf 108863999754296) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 1144008871808450604) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1026943867054456908) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 7231799298206673846292) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456909) (lf 3473791) (lf 122059079008326) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 981883680853688372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 9372026971011221946454) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 6125057705276382412822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120409073868939) (lf 1026920779524898870) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136297) (lf 12482871354) (lf 66524279136297) (lf 66524279136297)) (node (lf 14899962010) (lf 81373255860236) (lf 14899962010) (lf 14899962010)) (node (lf 2072812) (lf 96767358402586) (lf 2072812) (lf 2072812))) (node (node (lf 125906229436579) (lf 125353386082382) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866551) (lf 14630469716) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 7969687072256372719630) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 104464611000356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3195197) (lf 7231979452087373643814) (lf 548871)) (node (lf 6715398561535624495238) (lf 1135024762902249558) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 136354072559706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129757943210180) (lf 91268994875406) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 2885787659) (lf 3506533) (lf 936852082760745020) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 1080981565829988430) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941707) (lf 8560117993903508357140) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 1035922481355735084) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 675618016075104270) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 7305757412386998288406) (lf 811059) (lf 811059))) (node (node (lf 4228128795) (lf 14362402902) (lf 4228128795) (lf 4228128795)) (node (lf 1531963) (lf 1080966172667134010) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 7231952416195958210572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 91270202834976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3375437) (lf 103365904662576) (lf 1335443)) (node (lf 11342766245) (lf 1135039055815114757) (lf 11342766245) (lf 11342766245)) (node (lf 963880284776317062) (lf 138553901154406) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1071984270166769830) (lf 7231979438893234110478) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9887797121270329483268) (lf 3375473) (lf 999903577189875774) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 9371954891426951331886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 1144052852273938510) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 114359142055956) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 1035923580867362862) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163456660) (lf 1116992771199696950) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103971162662587912732344344) (lf 882806688678707256) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039991) (lf 8191237156723686408214) (lf 2039991) (lf 2039991))) (node (node (lf 6375858199) (lf 16107233392) (lf 6375858199) (lf 6375858199)) (node (lf 33539064504365) (lf 9298140900131284402234) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523604055) (lf 9395994636) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3473749) (lf 846777891189915704) (lf 581639)) (node (lf 11745468587) (lf 119858310889516) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 119852807913548) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 936826793993306126) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957263) (lf 3187075) (lf 118760409858116) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 12080234548) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898621072) (lf 1117024657037197396) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735087) (lf 8559982887014198624278) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 1144013269854748677) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091735) (lf 9371909859828724056118) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454455960) (lf 5903597691702104670220) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136904835801273) (lf 127553416003606) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 93469629776035) (lf 119855827861580) (lf 93469629776035) (lf 93469629776035)) (node (lf 1564735) (lf 17046683724) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7305586271203111387150) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 127554087092256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3440987) (lf 972878680756518968) (lf 1384583)) (node (lf 33538124849165) (lf 8855473077860397006892) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 1117018059967332428) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579047833768) (lf 84672327663636) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14027202705) (lf 11543085061) (lf 118761215164496) (lf 14027202705)) (node (lf 132503030849709) (lf 1080962874132250676) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632852) (lf 9298167939321234718810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 7305658333195195957270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684894363) (lf 12482723845) (lf 12684894363) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 119859250413626) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555817045) (lf 8191029985643268849676) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980476092) (lf 103364428267546) (lf 16980476092) (lf 16980476092))) (node (node (lf 125906229502117) (lf 138547525812302) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 16107044948) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709958062240) (lf 6493974567954688507918) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 855775194840023078) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1117012563281772634) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 126458870415456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129757741613220) (lf 96766553096206) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10403029131) (lf 3424615) (lf 999902477678247996) (lf 10403029131)) (node (lf 1433647) (lf 981880382318821422) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 1008926169741606990) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 103364025614356) (lf 1663147) (lf 1663147))) (node (node (lf 5838675991) (lf 1116987274514333740) (lf 5838675991) (lf 5838675991)) (node (lf 33538930286629) (lf 12214452278) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967038103) (lf 9530269710) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 103364159832086) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375612439) (lf 14630838362) (lf 6375612439) (lf 6375612439)) (node (lf 94905178124558541550665754) (lf 981886979388637242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338135) (lf 103363488743436) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 96767761055776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3359055) (lf 7674728336952530599984) (lf 106501)) (node (lf 11879653541) (lf 1144052852273938439) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 139654083887216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 8191210130727875624974) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3482023) (lf 127556100358206) (lf 1171471)) (node (lf 97318524510351) (lf 8855473078959908634670) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 1135024762163740756) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 122055723565076) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 3825410069) (lf 3825410069)) (node (lf 103366241058964) (lf 963870381587415094) (lf 103366241058964) (lf 103366241058964)) (node (lf 123709622509769) (lf 972880880249536572) (lf 123709622509769) (lf 123709622509769)) (node (lf 1892567) (lf 8560181045397803286550) (lf 1892567) (lf 1892567))) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 1423171021246464044) (lf 9372062984415078187066) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202833862871) (lf 5903624714399380570126) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 107762877497376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3424599) (lf 855785090444673080) (lf 1630343)) (node (lf 12550791339) (lf 136350985551916) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 138546787287116) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 118756785979406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 3416479) (lf 127556503011396) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 123157382692916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133264076883) (lf 1144052852273938516) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194287) (lf 6936696430122569564182) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 12214902838) (lf 1269787) (lf 1269787)) (node (lf 12416639127) (lf 9298140897932261146678) (lf 12416639127) (lf 12416639127)) (node (lf 52232909905947) (lf 7674485122781442850828) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007707) (lf 7231844337501482516506) (lf 1007707) (lf 1007707))) (node (node (lf 55528894341157) (lf 136348502523980) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 15033172046) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800609) (lf 82472901722126) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 7231916400593078714404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3195229) (lf 12348784696) (lf 1384581)) (node (lf 103915728511147) (lf 9297978763947629002798) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140421) (lf 1135039055815114828) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 720657310414012436) (lf 1007725) (lf 1007725))) (node (node (lf 1812111379) (lf 94563100622853) (lf 122059750096976) (lf 1812111379)) (node (lf 132503030833297) (lf 1116991671688134708) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 9372026973210245202010) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 7010555464011580047382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805747853) (lf 1080966174076698682) (lf 10805747853) (lf 10805747853)) (node (lf 101717107974297) (lf 131953878499386) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605909) (lf 7231844329804901122060) (lf 68725718605909) (lf 68725718605909)) (node (lf 1720444884831944766) (lf 8560145018799807512602) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 8412526040113757855876) (lf 125353251864660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1144019321196298414) (lf 119861129461846) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 827491) (lf 7231844330904412749838) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 11006607396) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 114360350015526) (lf 1597573)) (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 139653010145376) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208364209916567371814) (lf 7674674275065304383502) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 11476787339) (lf 3309929) (lf 7305793463174249873470) (lf 11476787339)) (node (lf 34637904994343) (lf 1135002771931119662) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 1144034160575987790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 7674728321559367811092) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 1144008871808172039) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 855766399216762902) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 7969849206241004863510) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127759) (lf 15301910628) (lf 1812127759) (lf 1812127759)) (node (lf 105016045559963) (lf 8043744288718243676218) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 8191237151226128269324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 8191201133424225517600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3490127) (lf 936845485690978352) (lf 1155205)) (node (lf 15637815465) (lf 98967589650476) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 5637783628) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 7969876223440722624526) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 783705509597364358) (lf 3506547) (lf 8560181070686570725444) (lf 783705509597364358)) (node (lf 105015240155279) (lf 100067638165556) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461164236816) (lf 1117012562409111636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 6789095455934860443670) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 12080021509) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 963870381587464246) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 12751495230) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528305946681) (lf 114359276273686) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 14362001484) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 81373390077966) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293463) (lf 936836689597956128) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3178841) (lf 107764488110136) (lf 335879)) (node (lf 6862972516324592599178) (lf 1080958476085723180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 1080983764853276748) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 122055320911886) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715087) (lf 3359103) (lf 8191327255104513048646) (lf 10805715087)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 9371927891819419615318) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 7969714098252183502870) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 100064618463286) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 9298239977124063477814) (lf 12282290327) (lf 12282290327)) (node (lf 104576584816600607743361050) (lf 6051198665889813790732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 8191075029336124031002) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95119098552483) (lf 9060384846) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216672815) (lf 16643981390) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517664) (lf 7010456380421731205134) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359023) (lf 7231952429390097743908) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646737) (lf 3375457) (lf 855787289467928636) (lf 1646737)) (node (lf 130304007577765) (lf 11677581358) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1144052852273938508) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007727) (lf 90169885884436) (lf 1007727) (lf 1007727))) (node (node (lf 10403111059) (lf 94567060324396) (lf 122060286967896) (lf 10403111059)) (node (lf 1080961229026328720) (lf 9371954894725486215220) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470535) (lf 9372026976508780085344) (lf 52232641470535) (lf 52232641470535)) (node (lf 8892402629997261095088) (lf 6936804516513626652694) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 846764701211852940) (lf 638981) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 136901614280873) (lf 1116994970222952506) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057741) (lf 87970325725196) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114587327) (lf 108861986488346) (lf 17114587327) (lf 17114587327))) (node (node (lf 88859811084653856798556166) (lf 981902375571374166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 131955757547606) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 8191075022739054264334) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277113) (lf 792724800056721446) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 8560118003799113007142) (lf 90119)) (node (lf 100617059360931) (lf 1035945571099918422) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042086981) (lf 125358956118106) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 7305658328797149446158) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 3391845) (lf 7969885255928744820796) (lf 1138699)) (node (lf 130304812884109) (lf 131953073193006) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 981902372551442510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 7231952420594004721684) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 1026915279751708677) (lf 127558247841886) (lf 83418980840614172431630340)) (node (lf 3557187619) (lf 9372080995515052818484) (lf 3557187619) (lf 3557187619)) (node (lf 12617996332616565440534) (lf 9372081023002843512934) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 958547) (lf 8560117995003019984918) (lf 958547) (lf 958547))) (node (node (lf 103364831641740) (lf 1106004) (lf 103364831641740) (lf 103364831641740)) (node (lf 9150418326558640242840) (lf 981886979388588090) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 10335518746) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3227975) (lf 7231952435987167510576) (lf 1204363)) (node (lf 3825606697) (lf 1135032459483644004) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 139653278580836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 846754801445732366) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652990688889487364) (lf 3506539) (lf 114361960628286) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 9371909855430677545006) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1144046255204073550) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693613) (lf 108861583835156) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 963865986829303854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 882802292242808880) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089209) (lf 7674728322658879438870) (lf 2089209) (lf 2089209))) (node (node (lf 6375858203) (lf 16107044869) (lf 6375858203) (lf 6375858203)) (node (lf 103366643761306) (lf 8412697184591615311930) (lf 103366643761306) (lf 103366643761306)) (node (lf 8523604059) (lf 972854491500707852) (lf 8523604059) (lf 8523604059)) (node (lf 3244303) (lf 855771896305139744) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3342673) (lf 127555160834096) (lf 122887)) (node (lf 3959791659) (lf 11543363628) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 136347495546956) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 8191246159524894654478) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973581) (lf 3424633) (lf 8560226106682844512324) (lf 1140973581)) (node (lf 105015105872015) (lf 8043618184630142189620) (lf 105015105872015) (lf 105015105872015)) (node (lf 131955422724240) (lf 1117019159478976596) (lf 131955422724240) (lf 131955422724240)) (node (lf 7449927759) (lf 7969687076654419230742) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 10805780629) (lf 10805780629)) (node (lf 11437260579666835947542) (lf 1144014369366638646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1117015867454570648) (lf 811100) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712016089) (lf 10067083286) (lf 16712016089) (lf 16712016089))) (node (node (lf 11208532131) (lf 9060335692) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 16107044940) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051161) (lf 6936651389728249266190) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277089) (lf 1044923081460252704) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3342681) (lf 936849883737489464) (lf 1106053)) (node (lf 33538393350181) (lf 1144008871808499756) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1135030259721961548) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063144) (lf 7969669061156398088212) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940557) (lf 3506559) (lf 127556637229126) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 1135006070465986612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51132995510293) (lf 9298276023513268551766) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992432) (lf 7305649325995941199894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983751221386) (lf 1026920779659116598) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136281) (lf 12482887738) (lf 66524279136281) (lf 66524279136281)) (node (lf 122060489179290) (lf 5903633720499123699724) (lf 122060489179290) (lf 122060489179290)) (node (lf 16980476092) (lf 6936804518712649908250) (lf 16980476092) (lf 16980476092))) (node (node (lf 99517413531813) (lf 126452763508814) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 15033172052) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 693632414114856974) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 7674728330355460833316) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 7305766428382346068006) (lf 155659)) (node (lf 8486285992611741450374) (lf 1144031962157006934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904068) (lf 138553095848026) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 129757943210148) (lf 7010555459613533536270) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 5033271307) (lf 3539301) (lf 114361826410556) (lf 5033271307)) (node (lf 8707709976289488486540) (lf 1080959575597350958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 1117010363385823310) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 101165002326036) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 1080958476085460997) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579237) (lf 9150422830154240180278) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 855762001170251790) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 7969840199041750106134) (lf 679987) (lf 679987))) (node (node (lf 6375612443) (lf 14630469637) (lf 6375612443) (lf 6375612443)) (node (lf 34638710399003) (lf 1116994970222968890) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 8191183108030599725068) (lf 6510338139) (lf 6510338139)) (node (lf 3211529) (lf 7010555469509138186272) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3440973) (lf 7969849220534656024624) (lf 1597587)) (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 1035937878814244998) (lf 139653412798566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 7674701296663068655630) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3408241) (lf 1044939574134669374) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 8486529190285791756334) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 981902372551442516) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 118757188632596) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410071) (lf 1080959577141149742) (lf 3825410071) (lf 3825410071)) (node (lf 103366442524836) (lf 1135007169977614390) (lf 103366442524836) (lf 103366442524836)) (node (lf 103972048106303450790821912) (lf 936849884207251512) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089191) (lf 107762206408726) (lf 2089191) (lf 2089191))) (node (node (lf 6375858191) (lf 16643981317) (lf 6375858191) (lf 6375858191)) (node (lf 68723570860085) (lf 8855464078357723643962) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604047) (lf 122055186694156) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 7969876233336327274528) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3490133) (lf 8191201146618365050936) (lf 1171591)) (node (lf 11611234467) (lf 123156845821996) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 123151745450060) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 114358739402766) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2214731789) (lf 3219847) (lf 999906875724759108) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 12080283700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1135039055815114836) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 84672461881366) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 1144013270325116980) (lf 14563942553) (lf 14563942553)) (node (lf 12819308727) (lf 8486484158687564480566) (lf 12819308727) (lf 12819308727)) (node (lf 1794139) (lf 6493893502061884063756) (lf 1794139) (lf 1794139)) (node (lf 136904768684216) (lf 6493974574551758274586) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1351717) (lf 125351037075463) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 688206) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 7674521152677973508110) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3473755) (lf 8191327247407931654200) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 98967723868206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119860392116362) (lf 1144039658134208588) (lf 119860392116362) (lf 119860392116362)) (node (lf 9150666052578913616040) (lf 7010483405318030360596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850316) (lf 11543814188) (lf 999913472794525776) (lf 7674638256168252850316)) (node (lf 132503030849705) (lf 1135006070466002996) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974708232082422267924) (lf 9371954915616207143002) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 8191102048734865047574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094669) (lf 12483338298) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750265880) (lf 123157785346106) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 82472767504396) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 7969849208440028119066) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 139646433083399) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 16643981396) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709957996704) (lf 6789122473134578204686) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473717) (lf 114360215797796) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 104464745218086) (lf 1138821)) (node (lf 1384489) (lf 1135026961925505114) (lf 1384489) (lf 1384489)) (node (lf 125357547602052) (lf 131956428636256) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 6936804512115580141582) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3457383) (lf 12617220156) (lf 11476770955)) (node (lf 26941189349415) (lf 1008901980485697582) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 1080983764853276750) (lf 43435743043599) (lf 43435743043599)) (node (lf 130857723052202) (lf 855765299235373076) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3691175955) (lf 1116987273641295879) (lf 3691175955) (lf 3691175955)) (node (lf 33538930286613) (lf 12214501430) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 9530466318) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 7231979443291280621590) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128783) (lf 15033171975) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124558541550600218) (lf 1080966172667183162) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 855760901188861964) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 7969822190140798730272) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3408207) (lf 882802290162434096) (lf 172037)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 104463134605326) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3359091) (lf 7674737355146901635140) (lf 5301739535)) (node (lf 105015240155303) (lf 9150620984139798331438) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1008926169741606996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 127553281785876) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 981884780365332534) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 936853182742134846) (lf 136904298930391) (lf 136904298930391)) (node (lf 1892535) (lf 108861718052886) (lf 1892535) (lf 1892535))) (node (node (lf 6509830169) (lf 16912449541) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665325) (lf 9372080998813587701818) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 7010429358823966933006) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 7969885240535582031904) (lf 3211543) (lf 3211543)))) (node (node (node (lf 57349) (lf 3473751) (lf 104465953177656) (lf 57349)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 139646433132620) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 999877188910809102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088337) (lf 3441021) (lf 936857580318883910) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 125356405981236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 8855419057754612645974) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718439) (lf 7010483406417541988374) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107389979) (lf 12214919222) (lf 6107389979) (lf 6107389979)) (node (lf 105015642742935) (lf 9298185933928534933558) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 7969633027961332547596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 7674566195271317061658) (lf 1007675) (lf 1007675))) (node (node (lf 88253503491431971867082756) (lf 138547525812300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 15301640270) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555735073) (lf 5903651735997144842254) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 792723700545093668) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3277149) (lf 122058139484216) (lf 1646725)) (node (lf 97318390292621) (lf 102266258800686) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1144046255204073548) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 8191075026037589147668) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 94566926090284) (lf 127557308317776) (lf 1812127763)) (node (lf 797232803100295312) (lf 1135006070466052148) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 9298276025712291807322) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 792716003963699222) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684894357) (lf 622597) (lf 12684894357) (lf 12684894357)) (node (lf 136901614297269) (lf 136351925076026) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 7674566187574735667212) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 104463939911706) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 125351037140999) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 122056797306916) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 118758396592166) (lf 1138823)) (node (lf 7046766631) (lf 1080989262411497479) (lf 7046766631) (lf 7046766631)) (node (lf 47834057990211) (lf 126459138850916) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208364209366475784230) (lf 828740402936217614) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 13624270987) (lf 3359083) (lf 7969876249829001691198) (lf 13624270987)) (node (lf 26941189316623) (lf 1144009971320078382) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1135030259721961550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 7969876226739257507860) (lf 7584194637) (lf 7584194637))) (node (node (lf 819738705199775878) (lf 11678031918) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93091568025198314593337364) (lf 125356540198966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 936838889090973732) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 855766398747000854) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079639) (lf 15301927012) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 8855401027962940342330) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 107761535320076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 103364830920736) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3539279) (lf 114361021104176) (lf 1220741)) (node (lf 15637881001) (lf 100067101294636) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 119852807864396) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 882783598464761870) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 79174434898054) (lf 3539315) (lf 108864805060676) (lf 79174434898054)) (node (lf 131404458762415) (lf 8043600170231632674868) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353737) (lf 1135026961187029076) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523751535) (lf 7010456384819777716246) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 12080685108) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 1035927976699134006) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 13288366150) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 972859989058846742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813457) (lf 17046683653) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021037) (lf 14630469708) (lf 139100906021037) (lf 139100906021037)) (node (lf 139653010940122) (lf 5682272792713718054926) (lf 139653010940122) (lf 139653010940122)) (node (lf 3490079) (lf 114359947362336) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598023) (lf 3211609) (lf 7674737348549831868472) (lf 598023)) (node (lf 1417261) (lf 963864884029276204) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1117012562409111628) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 127552879132686) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456911) (lf 3383707) (lf 118760544075846) (lf 11879456911)) (node (lf 62125695672337) (lf 138550545711156) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133264076869) (lf 8412724221582542372950) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856913489) (lf 720658409925640214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111115) (lf 963870384875814966) (lf 14698111115) (lf 14698111115)) (node (lf 855785096552431766) (lf 9298276005921082507318) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584825607806998102042) (lf 7674512144379207122956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675216444) (lf 87971265249306) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063587) (lf 117656670355534) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341879) (lf 16912449614) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 7231817309306648477710) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3408225) (lf 8191210156016643063868) (lf 1384601)) (node (lf 103915728511117) (lf 11677630510) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 117653516222542) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 7010510426915794632724) (lf 909387) (lf 909387))) (node (node (lf 1220629) (lf 963864884028997637) (lf 127557845188696) (lf 1220629)) (node (lf 1080961229026295952) (lf 9150611980239078457396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641372183) (lf 9298194966416557129828) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 7305739397988488773654) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87971266199692) (lf 1089614) (lf 87971266199692) (lf 87971266199692)) (node (lf 136901614280857) (lf 1135009369000869946) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718556749) (lf 7674584201973245181964) (lf 68725718556749) (lf 68725718556749)) (node (lf 140203706269886) (lf 114359544709146) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88859811120685952419553286) (lf 1026938371710943318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624713411) (lf 136353804124246) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 87970459942926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 8560081975002093977638) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 101166210285606) (lf 155655)) (node (lf 127005875298467) (lf 1080981567239487574) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926090784102505085681668) (lf 126458467762266) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 7674593210272011567118) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739467) (lf 3424613) (lf 8191246184813662093372) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 136351119769646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1008923970718318670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7969822183543728963604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645284720644) (lf 1026915279751708679) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 9372081028500401651824) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 101165136543766) (lf 958515) (lf 958515))) (node (node (lf 2214813719) (lf 14362001413) (lf 2214813719) (lf 2214813719)) (node (lf 1116994424628641944) (lf 1008908577555464250) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332690034775) (lf 792710506405560332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 122056126218266) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8560118009296671146032) (lf 1335435)) (node (lf 7046832169) (lf 1117019160485757030) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 131956831289446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 8191201123528620867598) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797105876965343236) (lf 3539307) (lf 972881979291402302) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 9298140893534214635566) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 1135043453861691470) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389501005) (lf 936830092528189460) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 981880385338818606) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 11811971120) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040039) (lf 7969876227838769135638) (lf 2040039) (lf 2040039))) (node (node (lf 4228046863) (lf 16107217008) (lf 4228046863) (lf 4228046863)) (node (lf 104466155389082) (lf 8855419042361449857082) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418639) (lf 118756651761676) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 8191210140623480274976) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3375445) (lf 7231970454783723536440) (lf 188423)) (node (lf 3959808043) (lf 11543412780) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 138546787237964) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 8560181040999756775438) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731791) (lf 3449251) (lf 114362363281476) (lf 2214731791)) (node (lf 131403384938639) (lf 8855274923874838855732) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430928) (lf 1135033558256894036) (lf 131956429430928) (lf 131956429430928)) (node (lf 7449927727) (lf 693636812161368086) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 1035926877187244039) (lf 12416393365) (lf 12416393365)) (node (lf 11437260579116744491030) (lf 8043744286519220420662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117012018962432152) (lf 14898978910) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712016057) (lf 8560289131788860375062) (lf 16712016057) (lf 16712016057))) (node (node (lf 11476967587) (lf 9060384844) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 16643981388) (lf 16980091053) (lf 16980091053)) (node (lf 53332690051153) (lf 7010438366023221690382) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178789) (lf 10738171936) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3359067) (lf 8191291218610912624696) (lf 1187975)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1144037459110920268) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 8191029990041315360788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879587985) (lf 3539327) (lf 972891874896052304) (lf 11879587985)) (node (lf 97318524526761) (lf 1144013269854945332) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632900) (lf 9372062999808240975958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 8191093041535610290198) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 1035927978913873974) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119913) (lf 12482936890) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698496154) (lf 7010438364923710062604) (lf 14698496154) (lf 14698496154)) (node (lf 2072764) (lf 101165404979226) (lf 2072764) (lf 2072764))) (node (node (lf 125905692598437) (lf 126452897726542) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833775) (lf 15301640276) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062288) (lf 8191048001141289992206) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309873) (lf 882795693092667428) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3277117) (lf 7674701309857208188966) (lf 548875)) (node (lf 8486322021408760414342) (lf 1035947770123173978) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571876035) (lf 139652607492186) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070777794724) (lf 7674638246268285353998) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1812062219) (lf 3359079) (lf 8191327249606954909756) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 95663149400110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1135024762163740750) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 7969840197942238478356) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 1080958477495304236) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 9371783759039157452854) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384919) (lf 936826794463068174) (lf 14564384919) (lf 14564384919)) (node (lf 13651140117477859147826) (lf 846759199492243478) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 2214780943) (lf 14630821978) (lf 2214780943) (lf 2214780943)) (node (lf 33539064487963) (lf 1135009369000886330) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690001999) (lf 101164465455116) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 7674638256163890004000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3457357) (lf 855780692398161968) (lf 1597603)) (node (lf 12416524455) (lf 1144046255673950320) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 136355548954736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 7969849201842958352398) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11611021453) (lf 3441009) (lf 12751437886) (lf 11611021453)) (node (lf 97318524510375) (lf 8855464071760653877294) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 1035945568885194836) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980517101) (lf 999880487445692436) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972893719) (lf 1116988374160179246) (lf 5972893719) (lf 5972893719)) (node (lf 103366442524820) (lf 1144014369366573110) (lf 103366442524820) (lf 103366442524820)) (node (lf 103972048137830297584074776) (lf 101161714286648) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089175) (lf 891795195766030358) (lf 2089175) (lf 2089175))) (node (node (lf 10551960982613844508694) (lf 16644087928) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 68723570860077) (lf 9298239979323086733370) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 127552744914956) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293461) (lf 882793494069411872) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3359063) (lf 8560136028093227171896) (lf 1237127)) (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 131948912214092) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 972855591012335630) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 3375485) (lf 13154091076) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 117659824472116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 1144046255204073556) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 6493974572352735019030) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139161) (lf 1144013269854748679) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 8855419040162426601526) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 7010402336126691033100) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024123) (lf 6789122479731647971354) (lf 1024123) (lf 1024123))) (node (node (lf 55528357437477) (lf 126452897726540) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341815) (lf 14362001486) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 675618015605342222) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 7010510435711887654948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3490139) (lf 118759604551736) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 100067235512366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1080990361923141708) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 7231844334202947633172) (lf 909421) (lf 909421))) (node (node (lf 1204243) (lf 11543085063) (lf 1044949469739319376) (lf 1204243)) (node (lf 132503030849681) (lf 1144013269854961716) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726246480931749908) (lf 9150621008329054142554) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 91269531746326) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684845205) (lf 12483354682) (lf 12684845205) (lf 12684845205)) (node (lf 11511308765289616048152) (lf 125356808634426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057755) (lf 6493974566855176880140) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720444884832075870) (lf 855768597770256410) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8412490009117514285188) (lf 139647037456462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044462) (lf 16912449620) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013431976446263456) (lf 6936696425724523053070) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408183) (lf 8191327236412815376420) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3490115) (lf 107763280150566) (lf 1204357)) (node (lf 2751782949) (lf 1080987064797626464) (lf 2751782949) (lf 2751782949)) (node (lf 125357748953220) (lf 136354475212896) (lf 125357748953220) (lf 125357748953220)) (node (lf 57731273252903) (lf 7010591488410552565774) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3506535) (lf 122058407919676) (lf 13624254603)) (node (lf 34637904994347) (lf 1035923578652573742) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232104501263) (lf 1117012562409111630) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613))) (node (node (lf 5838659603) (lf 1144008871808172037) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962077846) (lf 855765299705135124) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8121131061) (lf 7305766419586253045782) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612431) (lf 15033491552) (lf 6375612431) (lf 6375612431)) (node (lf 94905178115550791936065562) (lf 1116994970223018042) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338127) (lf 104463000387596) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 8191183119025716002848) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3440975) (lf 107763951239216) (lf 303109)) (node (lf 15637749925) (lf 95669054717996) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 139654620758136) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 7305793436785970806798) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301985295) (lf 3391859) (lf 891820484533469252) (lf 5301985295)) (node (lf 97318524477583) (lf 9372062977818008420398) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 1035947767908483156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 5903651740395191353366) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 819754097153851444) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930803) (lf 1116992771199713334) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 972881979761164350) (lf 123709622509721) (lf 123709622509721)) (node (lf 1761463) (lf 936831192039817238) (lf 1761463) (lf 1761463))) (node (node (lf 6509830161) (lf 16912523388) (lf 6509830161) (lf 6509830161)) (node (lf 12685107381) (lf 639052) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 7674512145478718750734) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227927) (lf 891800693324169248) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3490135) (lf 7969876246530466807864) (lf 139271)) (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1008923970718318668) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1044913185855602702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219409) (lf 3473789) (lf 114362497499206) (lf 5436219409)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 9150566962934502342742) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 7231844335302459260950) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 100064484229174) (lf 12550627475) (lf 12550627475)) (node (lf 12819292327) (lf 8855473083357955145782) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608357357961242) (lf 8190993956846249820172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7969714100451206758426) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 139646903238732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 15435874382) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 6493947546356924235790) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253521) (lf 3342685) (lf 127555697705016) (lf 1253521)) (node (lf 103915728511141) (lf 837765193437495342) (lf 103915728511141) (lf 103915728511141)) (node (lf 59929625501773) (lf 1135043453861691468) (lf 59929625501773) (lf 59929625501773)) (node (lf 892971) (lf 87970862596116) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 94563100622855) (lf 999917870841036888) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1144013269855010868) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775720983) (lf 9372081016405773746266) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587536) (lf 8191147084731138834454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684894349) (lf 1089612) (lf 12684894349) (lf 12684894349)) (node (lf 136901614297257) (lf 138550948364346) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767885) (lf 720652912367501324) (lf 53332555767885) (lf 53332555767885)) (node (lf 14093884496544365527102) (lf 882790195534528538) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 56628540203047) (lf 126452897726548) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 7969714093854136991758) (lf 811075) (lf 811075)) (node (lf 3211577) (lf 127554355527716) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 11140825126) (lf 1204359)) (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 56630151012419) (lf 131956697071716) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777095) (lf 8191183109130111352846) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3391851) (lf 107764890763326) (lf 11476885643)) (node (lf 61026184060967) (lf 1144009971320127534) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 1144037459110920270) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 8191237155624174780436) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 11678048302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 126456051843126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 936839988602601510) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 8191210135125922136086) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375563287) (lf 15435874309) (lf 6375563287) (lf 6375563287)) (node (lf 104466222637226) (lf 9150548933142830039098) (lf 104466222637226) (lf 104466222637226)) (node (lf 6376087639) (lf 108861046964236) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 7231979448788838760480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3211601) (lf 118759067680816) (lf 1351813)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 123151745400908) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 8191237152325639897102) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95667176464518) (lf 3252619) (lf 7969930296323065118788) (lf 95667176464518)) (node (lf 131403519221903) (lf 8412535051706494795828) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353681) (lf 1135030259721961556) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 7231817313704694988822) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780631) (lf 12080021511) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 1080963973643927606) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 999913473130086480) (lf 136904298930329) (lf 136904298930329)) (node (lf 1693419988130267224) (lf 118757322850326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 123156108083344) (lf 17046741118) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091067) (lf 15033172044) (lf 16980091067) (lf 16980091067)) (node (lf 139653010940118) (lf 5903633721598635327502) (lf 139653010940118) (lf 139653010940118)) (node (lf 3522847) (lf 972865486616985632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3227993) (lf 7969885253729721565240) (lf 598033)) (node (lf 26941055131661) (lf 1026915279751987244) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 1135026961187029068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 5903633724897170210836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940559) (lf 3408255) (lf 999907975236386886) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 139650057355316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327672078421) (lf 9371954913417183887446) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129856913457) (lf 8191075027137100775446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698373275) (lf 981884783385329718) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 9372062982216054931510) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852565098911132447113276) (lf 7010555466210603302938) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499043) (lf 117656804573262) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 17046683726) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 7305604285601620901902) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522863) (lf 101166076067876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3490145) (lf 104466221613116) (lf 1646745)) (node (lf 130304812916909) (lf 117659421818926) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 126450682986574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 7010555462912068419604) (lf 909355) (lf 909355))) (node (node (lf 46732801122323) (lf 963864887317676076) (lf 1044957166320730204) (lf 46732801122323)) (node (lf 1080961228892078224) (lf 9298185932829023305780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12617996333166656897094) (lf 9298276031209849946212) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1085498367650955440) (lf 7674674279463350894614) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 103364831690900) (lf 1105998) (lf 103364831690900) (lf 103364831690900)) (node (lf 833265998702641304) (lf 1144016568389828666) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12839366271999406669900) (lf 90169349013516) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3162371) (lf 972862188082102298) (lf 3162371) (lf 3162371))) (node (node (lf 96218610196643) (lf 1026938369496236039) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624729795) (lf 138552827412566) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7674584203072756809742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 96768163708966) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p32942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4292bc03b007e495a935c03d007e22261db83328fdb0c6c44488b30fd942761e48fe0a137427484d84f91e2949a601d803f05d6092c14552678d221bf2932c7dd1009498e222923ea28345043875261807a00fc1ba8330a47f48fc031525f80c648fc0555257849e495a801c06f00e60bd27e6c03f00823f3480285fd200549762bb9130a4b7462c23f48939126231c41b52598cb2182a92bc3bb051d49564598888a4a70f7458352518d861862927c5c10bd91e3e45f878f00c5493625c9217a42e018a90ec063243a0752925c887118e2352924c14101051ece46587b2a48f14fc04152258296489245bc8d3116e1c3a922d245147e0eb451d5245875e0ec456147918f22018a921d2410206458e42e87a9919a1ea23ccc79922c60b92920c4410a6148fe914878c90bf217c45f8cb58f8606e2632c56f18c9316665a857d18b132fe65f85870b12162c6484cbf997e327c2cd8cdea47b336c2c78c9a990b16442ca8c84a477306c91ccc03197f16745fa4c658ae62f92629d23918a631942b88cbe98a715ac2b68c52a47333ac62f8577197948de0a1811ca46b14fc919c4bf010548c661c83d515111fc646387f0a45f1c8445cc8c711721c3a916c8bf10bd1e8e46587a2a45720fc914c8cd0f31489e0a6922581ce020a911c0e901054886057828ca43f10844f1521d8f921e323c8c791020622a43d6521b8a621886031862110c1485e90b878ea433217c90bc8bf10811f2e45f87caa42b053c04152138d52293a908c245075e0e52907c2eb0da60b42899d10f0e3619d43ac43a387760e8a404c809102a21c23b9c75507a21dca433d13310cd483607381be90a7231c429520b910220ea904c0eb0105481e40a8808a40b1fcc901c8b3112946463aa83d1232148063aa8307079e0e4246dc8db233947fe89c88cea3fb13442c38554a3f71d540aa858d0ab147e604082fea3ef234c43e4833919e237441951958bea46528fac6c30edd47ce10482cea3e3037405e51ef82320d1a8f6c4210c31472e43f91caa3d708e41c451e988ae020a8f3d1e3074947963108062a3c71a4c2b347f98f8622fc3fc51e1846e19aa3fec8790ff9477e2688500a3bb0f943be51db8d7a47428ecc6bd0edd228e4518686a3af057c2b151d58e362bca3c1c78311a146863a984650d4e46823c4c789119e1d6a8e9c2530d29474643f876ea37f46fc42951cf84a60f941cf51cd91ba219a8e5c7530ab2472633e876e8eeb1d443ba51c78d921dd28bec6d10ef921fe3a788db11be1e243c188cf10d2471a3c2c78510fd0dbe031917d06dd471e2ac85570cea1c143ac51c581f604928e1c6bd2291151628d85008a83150403f854485f708ec17a42f785f601e417b51c182320f640fb8ee88ee31b2c3a883db0ee146fe46388e0a37b1d443ac91bb8fbe46e63a886c30ee118762fa861c8ec31a9c38d8760a36f444c3b7489d8f122274343486f8f0a21ba8dac6a70aea46ce2d0875123621d64467878911b644ba8d8c5a108ce1b243a887050ede131c2aa51af91a621a20b0c0a102c211a401851ad8ede131e2638868a357466447051a98b4e1dba8d3c8d7105f22cc41751a591a2234c4565197a21622aa3edc69f232e1b943ed88dd1155468e26785710aa91dae1df876aa343237c3c1886911b61e2446785750eb21c142aa519f8d7a46763a88770a3371acc30647dfa30e236a3c3c7870fbd46664638892a32f090416c82a887070e0c3435195884218728c9c68710da22cc4515191860e0e428c7c247060e0e628c6c4cd09fd1dbe3a8876ea317219c46e882aa313219c8c3c8dd119d1f7645987dca30b1f7445988e2a307030405f802500ee047a8c0c0f7021945fe1b6806322fb1fec310c8a90f210ae60288621057208328bdc03f045607140f85179823a1cdc08f5177889a13128bac03d028e020a8b0c62508a245828b9c6270d2945c60e281eea2db014c8b6516f845a08ac144516d87fe10aa8b5c24f0d290006007800109ca101a8b0c05122c145a6028822f0105459e1128368a2cb157c34a5163919a1f828b0c20f005e10ba8afc05308a2020a8aecfcb0dc23ef28adc16722b305ac199515782e605dc199489f8d0e186c44f88d311211f2646687c8a2a301448a851538456454a8aac14b037d454e02881c5041d454610780190105453e028822d0421208e4658822a29b1d3c3ff88070f121e14467886f0aae156438286750ebd452e3598764a2931d441ee8776a28f116c0415145a2861d7c46787890ffe22d41c886830e1d450e33886770e1e0e448a0c8b9118e200a89fc0770a8544f641886870f0a229289dc4cd0a3613fa89cc8dd0ffd44de3a88307073244943b85135a2561762899c8dd10f5131e3c188de8983130403d84c6a23f17cc39086a5223d44c628d85d8a25f1d44364876ea25b05541cc512ba21621ea0d7c119035d44a638e86a907621d6a893c7510ee5449646f912391a62002890c3030721447e0e98602a23b128c2ec511b8ea2219c43487890f06233c46f87590cde1dba1d1c24f074544660aa82470aae1c341cc51178ea21b2c12091158ee2444e34388df0707234c44f4381870601f41c051118e221a9c3ad510f8ea6133c2b98554a21b1d4c0aa8394a217237446d51098f0a2392883c3ff0865199603b807d05fd198e33180810cc9) (ReplayFast.packedGroup 6 0x133c92fc4670aa949462739235909221aa912c0fb0239484638a85270e7d47f62328558a3471e343f382e4a31f16bc2b05185880a17fa8c1c2470731451611d866a906f20dc42984fea287037405f51378482228a80ed01d0c2e4372899d0750e7a43ea896c3fb085d448628f873e911f119444751198066497a886c3d3223123763a7914491a7091488648cd809a4a32465c4bd2469231e3a791328fb70b643ed46738ce6450a462c3d9230922fe2d0912e917b1d5489648bb87a244da41dc5f5107522d63aa9120916717d492848b184724892454c7552421229e3a991fc914b013c8c14899879a463a447c753234517fe2f985fe820300d408046198bea18620ebc03703ad076601b81d883ab00dc0ea440980721022203c039080d102e01c840a815300cc05440a580660292053c033014d02ae01980aa8237011c08d4105806a041205cc045017107ee02481fa83f301240fc4107806a041a206c039081907f602481fc820700d4081442580961092213c04b084d108e02584228853012c214461b8bea186a442c8d31109205e46e881691032374447484f91ba213a009c8a90025207e454881e8f9b22a43e6479d91521e72421c8a911311f9645487e4904f22a442148259152209a40ec8bf10391ede45f87b68f5722fc3d54815917e20923fac8150fe91f6640a87d88f7f20543df43f991020fe242bc88110ad2136440884c9063220441847bd91021ef2451c8b31145226e45988b0910f231c46247eb918e1faa424c8c7109121de46388869027204c43b482190262082432c81310c9211640988449053204c414487990f2226a408c87910211f9e43c87e68fa721e43e947cf90f21f3a439c8cd10e5206e466881a90172334405477f91961dfa3e8c8cb0fa11c3e45e870e914322ec3874817916a1c3a343c8a70d0d1e5645286868f27228434343f9902e0fe2031c79500c51e363c980628f171e3403147818f16018a009c78100254a0e20286a30e3e121c051828f039a180a434c8e70ee90e562d283d702aa0e4c3868751072a1a1433f877511be234c434855ca38f1d448e343918eaa0e421ccc75507310e4e3aa8392872f1d541cb47598e9e1d623afc74f0ebd44463a791108ab31d4c2ac455d8ea615722aac7530aa9155e3a985568ab71d4c2ad46018be61802301c5f30c050ffe02983fea50301349405237809e48da8f8c04d23e1483e125920ea3bb1b648ee5179809e45e215cc22d0571460601e9180a38b013c8e251a98d9246a28b8c22b22e14586118916084170144105420d80a20832107c051041d084e0288212885f014c217443380a610ca216c053085910ae029842a8863014c218510780a6441a108c051042107be01f81ee81830134060411f809e047a090c04f0241049602781248247013c09140bf809a02fa05dc04d017502f602680bc816300ec058410d807a043208ec04f023907b601f81ec83e700fc0f941f1807e07c2208c0410821105602084148827010420944178082105a894c74f225149ee0269282a4d31d3c93d509d807e427292cc6ad24b145363589268a21b0ebc0aa914d221935fe13482651afd1dfe3bf8012a51b02ec04d928b813a1a52944ce5d03123e22943cc3115120b6452a5243826a00e49215285805a00942365109830a05fc04980b090771b0c30d47778ea21b2424d8777221220ea941c0df25010ffe1ff842ca503027405e527f84a60f84168527d809a0144167527b8ea61d545d551858d9616b405b9149230a0ab293cc6a503a609b28fbc4630946126a87fce35053a40521bcc37923ed405e87f8ff10bfa4332675d01721a5327664e85950b16326264ecc9d0b4233aa93bd2470be149d622784550801491e29e9246a3ef0ddc041517f985610845ff509d80d600840f84f539be63b5c0cd8f52a0173d6476e819b1bf11e263a78788a00317d436390009f9f0f547e748d1a3ee2342800c1f70c353f3e36588db8e9e236a772c13322fd3b8e38c86a10be61d3c44187e9119e180c19084e50ebd200638c86a10eb71d3c3ad4065936e1d3c0209259100249a4032899b127a23b4350871924c2254c935896d048a0ebc39289bf0f124642032c80124d226dc0209259007e0c2c4cd88ed0762074c84e9273136e20040209259133649a447681d31f9e1a8438e801700e2019408e89530be601bc00d803f00e601d439387291342454421789890d8604642d58ee31dca452430b88e324aa18027e7c2530da60f841d3815f0d2a005400d846c8faf22cc3eb48959fc23a4c18b90509113119c88748018082496401e8065003200fc039900124e61db4444899b123a25b449e85f30d96091c1ea92610416254c1f58727060e26840fb900b1f9e17f430d8891112a234c45988010fe646441a183a906be0caa92bc03d007e0cca444c03d007e222449e500180824964395872724e6495c3b68071061601cc1bf80650032082c01e803f07d624744b6895313420f540fb9000a4af495c4cd5001a00239f418b8fcea4af254c48e89a103ee01940398019041600fc92b88ed03a63f423aec74f0eb944861239120a4e71c944df527184e61a52937c6530d9e1be28c3c5ad12f9236e3ad918711b520e645988388fff16743b747898f121ffa8ddc74f23761d6a921c4e32485405e80b8617217949b63aa8247079a)) (q (ReplayFast.packedGroup 6 0x518e44d86e4a8c3442c3b7545f8e3a0eb43ad536b8d6a4daa8cbd1970dc551762bc945b8e361d62a2cc2a703f1515e18b81d4820b138c0788104a8ab199c393866ca8a7095c1d254518202513e1b487fd0f5d513621b83f7020650b4203544b806603443c0461f8c3e10b2a24c6ef0dd21a52a23c3270219510e3a5845d0cd2510c309544588ae505aa21c74b284e51063568668a87f138c1fb84069e63012c0238f308fcf1e343f382e0a87b101c41087a0a87719ac03e8548a87303ac265543780ee152280ed01d21f94eee03e93baa86b00440fc5433a85a040aa18c5cb0b8e43e2a17c451086150b641087b0a85705342a454298dc24412a13c74b0cd5509621e878ea847113428b542181020bf2a0fc68b0d260a22a0ec221006e011c09691e4a83708f422e874b0cd950660118082a82f181420953ed81b24fb23dbc7b702355056016842aa82703c4081541182020034052479f8f9e1e7aa07c7cb0f360292a06d3bd0205502e3048412a81303cc08154078a2210aaa02c7a902051f1e3e887c6a807306c5e5857b1871500604380b8a7ff024406c80bca7fb442c8ce51158eaa44549fdc70b27f346749fbd12507214fd638d85790eb94fce0739154a3d301048f453f18c12105a9f7d24515ba29541d58b76a7db024405853eb910e1d02579c71f0e421c4c57953e994a60ebc5ba53e78cde46729f2c81711814f8e92585fe864b051c1928388a7c3051c19953df89c2040a9eec34b024519363c688790c994f6e1a58141070d4f66354871b0eb54f5e8dc91ab116544b6225912ca7ab221c47053d3838207529e8c27903dd17763ba912b0bb94f3e26684eaa79b04fc09153cb81b602fa3dac1010f521ed29e4c19b1be14f1e2fa92faa707094c9c153c587ca4eda9e1c7110eb94f062669372a5771c6c95d53bf8d464e229dec79d0f594eee03b82fca7730f849dbc253074d4ed62328486a7674794430852ca76303ec08f53af8cfa15529d6c30106894eae1ba832ea753093c1dd839ea74f04641a253a587ae2dca9d1c6b70ec94e6e43788e527354e860e987210c014e7e1ee9126a73b1a141cc539b87ae449a9ccc3df273122d61d688b4a7331b2c3ba53978e361d729cac3d3048e22f29c9c24b05194e4606680aaa71f05541cb538d83a60c6a9c5c4cf0aad4e262028602a70f07ac1995385876e4c949c05383876e0e7a9c0c3b707414dfe23291faa6fb131c2ac4687816e118c15687870d0d4dee3ac87df224d4d169a2877ca6f31a042aa53678e3a1aa49b353778d864d944709148a6eb1b248a453738232147c28053718d4e4af29b7c119084214129b6c13d02394dae0f5860ca6d307dc8009205a40a0d0a9b3c3b10ebd4d962fa88b8a26f1b3489b536385ae0aaa9b0c245075e4802155c0b70d9a0aaa9afc18703163c6a9aed1c50741332e388871b19954d6e40b88cea6b30c1c8f75357a31247ea9aac0b70d9a47da9a9d2fb0a014d4608c8545899a15129a7c711254d477e08c91dea69b1a4c146534b88ce02dc366849aa693050c0915347845e08429a2c691073d4d0e1ce8694a68305342a5933f80f606fa99ec14b070d4cee27c90dea67301dc265533787764b5299ac13f023913fe26684fea64f166436491c709464c9c8fb533383d64cc635a8612a65f19d43ac532d82be479a995c6b726530f1c3b245db8a36449c89585daa64f06542ee5325874a094c1f852179092221c45c84eb061e1d0a25bc4470452485c25b532390de4c864729126a2371c4488d531f91be4c763c18758a6371a8438c8758a633026c0605317849e0e7a98ac1df05114c4e26791c890fb1c6c28d887d0bb54c46202847ea237446c2aa86750cfa1d643ef876ea61f1c8c45c51c98e3615cc463911b0aaa237c8e451bfa37e140243ec87d10f61e0c885930d8eb219bc3b7530ba21647242aa5309816e38d2983c7df0eb54c1642688d8a6030c0c1d69300a6070fec21552998af64a9c251929911b14c063ad91ff07254bfe351851b0e3e13342bb840509ce11fc97ec82f10954bee42b88a0a5f31c4c268851f24a14bde0de85f0a5eb061c7914fb99f7a3ee42478dfca5e7388472e873d1ca54bc646c8758a5df03ec8bc52ed89c63aca975d1af0aa94ba6203882100c513fe28f84fea5cf1acc3b152e5a3da1cfc971c88111814b861af832ca5bf1acc3055251880a494296ec09901754b6e3c188c29c8b02dc72252d98282047296bc7130c621d0296ac24f0749482e1db83a4912f08e41bf489188ce13444488897235e482c42b855d093a066c28252d385a20b4c128820ea5a3134428f910f09fe214c43552cf8fce1e32966c253073d4b2e04c80c0a5933f2c7e0873d1f314b1e3c687e705c54b1631891858d464612928c57124a2223a961c1eb06594b068999104a57f3c8c27c90a8a57b46243af52bb8d521d7a95cc229043620ea463d1af0f06231a95bc11b0f661e0295ac09923e14ace04c80bca56315843458762914f15b423288a6a52b15b494a52af8db21df2956c30307314aae2ff92a989ce213444552a78af64a963538758a5471c44950c6a70aea4a5c8c48758a53f037c05f529d907221b22ecc5270ad6176294dc1890bb94a663c285d8a26315e4898529789a215d494ac4650aa94a4e46b883923ed4a466fe81911ba54a3e11981f2a51b) (q (ReplayFast.packedGroup 6 0x4fc2acdc60903e1506625f941908214f7e079813527bd566635886fa880f04ec39e8530801700e440e878f0016101aacbc317020d56563ce8874ab271b6c262559183de563e017940aab1b1a243488288ab17010407280830046104aac4c7e50f89561e07280b0a28f037c46640a18476451a04fc0a1013e1a526e2c1971b89132e07484caa28b1bd48a2558581be130a911c13f2445560e21f84dd08e6555eaab8406ab030acc06e88cca86f118c23f4cdb889a10b254bca971922168c66d4a978b52167c64d42d380f650da165c2d30d220b2a36ac6d90daa2a5a3dfc5f50d7622720d7c1af0f7e239c8a447bd91ae495430141b18f7a06c2abfc0db256555f609f92e5a762159a3dec7bd11c943a628f92e4a1b71c443804e519ca243a424790daa82704a4a09551f8a22047a40ad51f091a2052abdc14106960472abcd1e510c214baabbd2292a4955d6356860caae711e4ab7c0872add55c603e8079037d55be06280a6aadb07040fc556b807210fc8f25569889e020aab3c34f070d55962f181beaac71b6c2605561889e053428385e10a8548fe04480d1247e5512aafc45b0d6a1bbc336555d81be02f2148c45d2ab90a1e143868d052155760a68c52aab700ac105873504195016296940510b955663048668aaaf27fc29555558c4a083aaa9c44d085555460a78386aa53053ca9454b983da52e40f8554f829e1d2caa6c45d0a8d552e228842aaa930fec2258410aa8f11542a1554581a211d4053554381a211e4053554181a211e4a92c089014d2056420883f102a48a4a928439084554fe11e8082aa7b0534a9dc0db037d54e607081beaa6f036c05e55358cb254ce35686f8aa63050c08f552f889e10aaa96c7c1037154ae07b811eaa5308f41c4552788b217942a45525801e029aa12c04b2849548e00b801f0105548600a801d0105547e21c848d096950469149410aa3b11f4053551b80ee01ec2a5551981d2130aa8bc3fd0825545611e8668812f025404b8694aa27142c62c551188b2050c2858542a817115ca0554b5845652d2a67c079010202c401484108f2300d43c84c658d62533a62cc1432761314e01d80e101050f0e1e193a2857f0afc6298c59189715e42bd8c4a857f319462942b385660afc34a550f81e65136272944c8f3f039404b80b0815302a43cf93d2aa1b03cc18b8100aa1701dc03f84c2aa1301f403f86250cd5541e228862507fd54160a1850b023d540e3c687fd06d1540603d8079082653fe01781f0a9fb03cca7dc13509c2458e08191630a5548de07d9236a85700a405d513f80f644fa99fc14d267e50aa412c21703820762001c82523ca000c211530388964c0a8a3c0eb228d53e615b820d004e02eaa7bc03908824792a7acc110c5e304aa79d25316f20f3c593525387ae494a660c635198153c623a80d1015553be18a8133020153b631a8c1ca9d718bc63854e986324f4aa6ec0d929b9539e01f803b051d539604480a4a7c30e049f08386a43b070490e54e1a9c21e2aa71c78f0f161e6ca08c7a9282153863d48106a9bf037415d82fca9bb024405d54db81e6490aa6cc8a3100a0e5aa6bc07900ee0e22a6ac07f01020e22a38c69928e13316661862f1989534e3178c288fd344e43f451a381a6468aa68c45d0cd14aae35184052555533e17986fc90f321e43c654cd88a6104aa65c2f1047a1be2967d2cf05bd531e0a780830472531aa64d17b0599531e11a828aa98b039426154c38fa21e02643c5ab0b5a321aa60c7210bfa0c6aa5fc2eb0df152f622d86f5287105660ae8159006118a602386291ba51886310852aa9771a2434682d0a9731ad430554b7889e151a510c3fb082527fe40f886093eb138472c46298092382c0258e4913ea050c286844f06b604840168629085d27d60258e490a2a0124705804b1c9218a472980491c16012c724912d1c8252dc1ad915322c238043088e5d0bfa27d44ff851f144152de1ad9161296e05043a654b782424584015874d045e083a8c0c13d230152d60e281eca967095c1cf546b8e2651aaa58c0db25b952be37986ed0d292a562d68599152952062029480a393133c2d091c8a95b518446054ab83a63fd2a54c02b03e1529e36786530ded529635783b90ec94dc64608742a60f4a5c2ba93708e034c1c3b746ff8e021a2437f51ed8bea47b2a51c13f023d219e3ac918924bd176643385d8a9431d6496d873ea53712ac23386bf0d3615bc3ac88d7119e236441c91cd0f0a126c94d8558a5e321bc34d92f0a93f113421852e58d7e17d431a92e4a93b0504091549b9102233a65ac78f1969526635a828ca92f18f439f52eda1a24bb487d549591c2221c39f5493a40e239c8ce54918b5e158aa47d4690c01522e11982f485c30294a4582e0a91b033c16f80a5291748a43f05489a8d21cfaa43d19d0cfe0e4226bc7eb110e22e418e84d70e8522be44388aea90b193c36786f6a907495443654818bfe11fca3fc831111551f622b8416a8f710848d485a711c620e424c54798d7a1a7425786e2a8ef09141c854758c5a0b5c3725473838a082aa38c6bd0c7a465e8cb919c835f0f740d752e191c6238492a88870c021d040e692e0a8c7518c471546f83d61ad41444885910a22b29f5d3eb11c151b631e860128d21d02a35c63d0bfd51a644288c2a8cf0534a32c0e9037d) (ReplayFast.packedGroup 6 0x5a4636983f098c315f42b98c60ad170c1c38d968aad1f0f04961568d899a4d92b45c4cd11b95a262cd8888ad0f15cc9c556858a7e14d409056098ae65822b41c4470f1d5a062029436acff18b4201860aacfb118c451567b83363952b3cc6cd1145135639f84d528d5588635d9620acef18d489056718ae659c2b3ac081041959ceb3688d50eb959c62d1928cacdf1194242566d8602135ab35d22b096959a61dd932caccf156c0c6888e8c371aec31a861aaccb0edc99656638d6a183ab30c15f292159461809650acbf03cc080565d806a00e4277565b8c6a1d0242bc6bf0dc91e562fa84670b36108442b8794acb31294a1b561b8e3e1a74b0d91848dbb101438f85f308ca15c434e9255105e228c8c286dd08fd595e07e84eaacab138c7df547fa8fe4ed2b29c4e7109a2282b28c7150fd6221c26b831d0e861384697564f8bea1b14451564d8d8a22729dac5712769448638a9120ac171c54b0556458d7e5912b25c40528d5592603f964780fa19b2b22c4a50dc5590e35f863d0d321014252946b110b221437156158d32133c38a8465080a5854a358153111620c4426848709de028c07e8182ab7356e42ad5641a7da05f2b1fc62d26d558f607c810c90e31d5443588711172481c341839889af1c5426b4e8988aa10422adc5710ab52246210889123d93a1e2d895e49d0b3a1c7428e88abc30934af0563b8d161a4c1475639807e00ec143563782ca03e40c256358c2658c43065633a6664dacb18c457082158be03e807705e958b62318486ac57038c05855bd82da0a3a82bc6ab11453e6e11c82f49daf077c1474ed382da0c9c1434df39be606a476b4def9bde3b4c0d48f9a9f2f03ecabd4e879d12138427290569c4f37e476e81a91f8537167138dc51e21389e0c9818f1c4d39d673a8f969d0b3a1426e8e869f2f3e5c76881a91bd939d6ade8f03032e370a6d9ce5f1cea06a46d94d659af2352c0d48d64ac530ed498b5627899e168c233855cac4b168c44752e383ee4b8ab11c07900ee0e1ab10c6350dc9587e31e8d02ac0b58141d3455b899e156a941d255105e4a0aa36c69928d9156e232855aac3b1a6431e961b28d558562b89614ac3722143725619902e220ab0bd57b023a4126085832e87fb0ff420a504784720e1a741ce8309ca1384823904908aa104ab0ac71f0d3218f4267840508ca17fca41855aac2706140719108ac23078c018560f87c24b32b06c3fd08214c9699283a0a05f018c42284b4a05b061c7c84e7fa05e39fc270902cac17147c3a1506d8c5a0734306506b8b524f0282fc149021922ae44088aaa0b341b478084fd20bd3a268358e8909c64162b04c4cf0ab5581e07582feac0b1a4c2b24ce3994a33cc2cd8ce2ac070b348f882d4ac0300a405e52e38d7618d430d92e30e81205623c8814abff1b1421088910c3957f61c38330a1d31c54874485790ae1412975d2030c391ffe3ff84d10b3a4bac46f55fb913a22aaafcc6b10df957de12383072beb07dc1a182a92be71f743f95315849a4c52af8c1df2bd957be36982eb0d621be4144862d039a579aaf6c251040a072aaf5d16d0acd57a633f919cabcf1a8438c8600abcb578c0ac8562abc711a42b053e1a7c20cb2af0c1df0395577e34c863d24aa226ca3584730dc55776234846b02b200c4084817ea4031d6c8ff9200abb7093c14455d98c7a4fae9f5919eabaf1abc3b254d98eaa5362a31c6bd0d32467c31e9462a40b07dc90295d58c624002ae9c8db2b77233c33f95baaba3092c3588694ab9f169489355cd8eb61f7c9cf55cba2521f7c9cc41b18d9616b405b81b10ee948ce25e9232a8ef0c0c1d59476998318f466055c986c21d02343c6cd0d0d56fe3a895beab8f1a6c98f541980825062aabc4412aad20560688814a80b04d4a0240a9842e02a2001c04b0005514609994509123168c44845db8b22176a9bbc75126ed44363aa910c93ff10ec4ff41af8b5606baa3dc6c928f5510e11e9442a8771174a1d529b8b2e4a6a9fdc67927f5494638f92508fb71b043ed44078892101aacbc1332b2d562e229958aa447013c911550d82665432a74c21729d153e606e94f8a9971ac4a65543f887650fa082c12f0209515e1109456a84f08f4a1353558b324e7a463c573118d17de2cb935487f317dc1fc55b181c656c2aacc2372ab1566e11b959aa82f116ca0b514588b64512ae2c3c50ec9549e0a69526aa5704f4a9555118bbe5442aaac2312aa9519e2f29466a7a7085c9e9546b8d3251aa994c6b32651511e0a394468c3f114430f51ed8d8a47b2a42c6ad2909501e2269406a8030314a0053d184664f429eec14127b94dd62d6937491331d5444c5473845651ca314c0450c51570e2258a20ab8311341ff5171807e45c2a49c3d129264642adfc5f5222646e2adec18f0326387a98fd31f2339458e09a9162a7270bac9c9534b8b464d2aaddd139072156e64048396ab6f19bc33b93f8ab6b11742a5521584724852ad9c413005202c2ad8c23304f20bfaad7c45b0dea08ec33649ff825e0fdc27c840b13fe14b2ac1c5d12b0556b622c8546ab570f8499b82f4aab3115caac55a9810201ec13c93d1004e02c2ad3c047025e1e3aad2c60b03dd568e040807b05ea1b4c17f55a18382075a945c00f0171095612a82c72515567e06f92b2ab3b14d428b53f188ae)))) (q (q (ReplayFast.packedGroup 6 0x34ec60c973f16da0f2c3978bf52de65a2a26acd3b26520fa460c973f16da0c1c38a87390e5e15045fa84cd0a3e04646998a4d2e86305434d8f3f24024f74569968f09a95d0eba196e7182134ce1838755075e4d846998802ae870c1c3aa85f31172205c401888326c257bc5265741aca2200ab9fcd3b26520fb2b9ed5b711b54f9e26793e6ae77233c33f913923211f6e31a81f70fb54d0e2af9342ae730c1c1cc51df8a3e167c8ef56c98e2a5b22b98c01f2e615cde35886f8ae535b941c85709875e4d84b72d1ff0ebd59b63679708917b167c45e53e78ae64c7e9f386710cf24c7a66ec68f059d318e345856698af5ca42d588532dc9135626a871518c65ba446a88870e5a337226ac74f0be618f426a96a10afa315a900c74f0e2a0d841d6945f24022354341966c89ab1a6c3a787150eb25cb446b88d524aa221c26a57358b564deab28c3612ca15cce34d8758ae6301a4086468787b217d4343572f847245d2b96c5f326b64c6ab49c51f0e2a5a4ab95d6192c954fee1b083d1060e1d54a4393fb2cd95c9e1e883070ac2159c2c281532e4e449aac6c2452925532e11a958d29955ca62d593c0a5a3119c968537991aa233c45c91cd26f14bae2fa972890ab4bac42a57298c6a5a82b92c2cb04624b4a98ed31d11855c263569708ae2f116c261570b89a622e2ae3c6bd2b8d522612397068d0f07dc34344d58e2a18f426a52fb89b24bea9b9c245075e4f648ff8390a5f718f4a44946aa0a70e2cb3b4d3b9a7633e49b94d3ba6e64ca458d871516da1d5418392fb18360f448298c15233e5c5c69d88e11822221cb9288b8a0af118c82b5053a5f6306cb8a93730d5e2db49948b1b07a21c548ce88e1110e414c1e883070eaa1c3c45c83a90be65c2a962c71525895c9e8928398ae4b1acc829d37326522c6c38a87392b8a2b4c1c083610e86134c82957218b4a22f297dcb6d25f61cbcb9056f184620842b02c1f70c354bee39787550e72150497d8bf4917b0f3c1838755099e0554b8f855d0d031a14340914111794dce9b98c1b2de25812b91c36120e5581660c932916364dcc60d93131806581439c83dd2cca2b4c1c0836120a958169b98c1b2c0a5bc62d68bd2a7cf1d3c45b88b911be23549f35605a6e6306460d932916362db438a877311be1e0cb7853738e5e2fd4b028c030b3e1cbc5fa93291636133460c96051806231c4289372ac0b5c8c5b6872f17ea5c942c2815f2c095c96266932916364dcc427c84f11824ca458d96652c160d8456957238e5e2fd439c854118321d3c97d972197ea16a45e952fba6522c6c183851f099a1c541e793731a6e4beab8fc3cf060e0554438571d8c6a1862b68c7530ede2384b6888dead431c5426696a0ad2b1334b4a571b86060c82b49c817108e2304b49570f87be46723f4c303048a074c1cb87e906415c0e1eb9476a7f30f54365824727f10c3631e86990e2a238c470971724aa221c300830d0e814ca699497032cef2db467cc3bf0ecd337666e967719f14ca6b81970f265230445df970f0e2a2f4cb7d88e324aa4614318873518254ca6994914b149a0ea41228bbf0d560f5c7c68bd2ae3322e44358554a46b13ac91a8554ae2f18f42f987510e2a238c4709255110e135445c57158d922f4ab89c3972e2344e4441570f8e62306ab86d2e718215c2e8a58c10ae13193c37c57078d9a118c44e52bb875e22a495d567988ce59e2b81d7031831155e2678556ae0b1a4414657038e62306cb8188df0f061c54b785703adf62f4ab80c6ad0c154f9e9f38758ab972f4c2d695caadff05742358568adfb0814b0156fb8d9216b43b756f98d620a32b26c5f52c995bde31893a08c3b1b0c30e4fcf875e1aa47e7532fa35e1e0c9979608aba70eb418195b72ba6517ab7ad1c917a55bce2be8bbe9a671c54266851f1a6622e2b78d6e9177d4f661d793d8a5a3108496856ef86064d6ca2f56eda3125a1aa7cc22d29f15baeb1a8082add315f495256e78d6a092c36982eb0dfa1be4146865b29895b964709126adc70ff42b455ef849657bab70c24b05d6483c9ff828cadbf424484c873d20a15b763578762915347fc4545611ac6a58427c6c6c908c64452706cf8d1de6063c70656db91b24a928d6d1ad111d155e0aa85a52736155ab6cd47d082e114c37b56d790de223ab6aceb121f2138c86756d38b424a32b68c8b92d9f46bc9bc470f8ea21c3ab66c59d26255b2e365919cad9318f4a3584dd0e7d5b1e263925ea90f200ca43470fa7f61c3c45c9207290f2384a4353fb8d064fea649d6c70b5a169464956c799da168c64f56c5876e583ab61ce29032e3e728e9c6d323a55b06848908309c63a4ab5fc5a52625574636995d0ad7b08b417a56bb8db2474ab5cc15f2701508603d9420ad6f3f04729818f1e7d5ad626b88d4ad67057c8f156b1a12e38a40d48f12ad5f05547b456ad8c9e1beab55c80927153e967188f1d031e3e92b54c453082d17660aa855a8b1312ac2c485d92d315a9e1df960ead4b05340df5647ab6a1174b2356998ad65a62b51c10b06e60cbab50d3e522415a7e22a8416a27b44f4a1b569d8a4e5a6e38a964b0c7a5222b1ac041007e184ab08d6112c695a662c4928ca4a3133c9284161ac0608140b05389a4964e22b4bc15f04a6482a2ffc73f09ba17fab4ac51f2d274484b3fd67f09cd) (ReplayFast.packedGroup 6 0x30aa697d65327f62ffc9c48d2f0e2a0c1c3aa8bc92932308c3569692a7f75b7469753899a5e594c28f8739066a2ffc35795c525fb0e04b918ace9a5f1c5497e93890eaa0c1c6188d2f25d630ac3968770a7130c1c3aa92e71a8a22dc461938926b70f143b352fd8a3e34beb2983070eaa2fec5ff92e717ee5bcc5dd477183ae594c3b884cd18011dce97e84868ee3594c38a81d7060e1d546008bcb0a3e1dcc3b88d2f18711dc63b886ad03ae594c60087152dd22354829c849110e414a3b8c1d70eaa0c1c38a8c332ca6300428f84cd0ee230946978c3927f635149ad4d2f83ae594c60084cd0e720c1c3aa83350d665a4cae2838115be0d8469756ad8af22f22b1ac6b32c69594e397866f8cde075cb298c38a86f1014a1b565387160cd4b29563b89ba3a82337d63b0d5e1da41e7866ea27b118c89e5437894650daaefc597253122be31e9493115e577ab3fc077098958ee0eb838b066a58ec61c965387da0f3c85796438afa2f2ab1dc1d718662f7c1e7866f22963094b218bca8cdf0ea433751ffa3fe49b243ac87510d5577e35f84ab0dc556667d1818f1c5d4bee38a92fb0ee121d635985270e2a21244438874a8df100c31692dea7f71d64952869b17894f961b08a6ca7131d0c1b08ad929262b5293ec8210f620402936c30724d934ce0eb8c3890eb59fc9084773984a52645e547718be64f94a49466f83ae1ce43aa8335078e0f1456f8d3314ad154e612863d18650d1e35895d104964534175927d0df21bf4b29941e83af154c1e88347233a19bc3b8919f03ae0c1cacc87150ee64fecba59741075a4f9c5258a8118122b4412586b105d62ef4144946f2dd207349c48c048ee70d1c1e8919d0cfe5c9c9fd9741068e1dcc2c283d1233a1b243b8919f03ae1a2c5228bd912fe25f453d887505d64c54af253fb868e0f449fd919c83f751a40fd5599868e0f448ce86c917994b0e175959890eb0f441a3919d0d922f7456583ad2e950d1e1a3855383ae1d9a1a3c8df0f06577c3889741068e291cb748a42868f577c388830707a25ab42a9871111be1e0cb90970b06be4b0c38888df0f06238c92a88e103ae0c1c3aa834717822ee42f986a1263615e445c84d920d613343018bbb039a58ec19543478e220c1c1e888e10fe20d1c46f878311c6075c3b6838b066a1a9c95396e917ce17cc43a8beb0d625d3c1f696e114f95c2e961871111be1e0c47088870fe20f441838755068a0d0c3a181f52bc25d545e08bb90be65c2c98d5755a54e5ba45f28985130657942d7811917c14b0e38888e1110e4dac316874106be4b0a2a9c55327ce2ee2961c1d725855c865f196e917795ab6aef974b075a1c4446f8783159a5ba4564563ba922463c0b6963aa73b448c8d7939cabbf577c5f787152e41577eaef8bff18ae2fbaaefcc0d2bbe0f441c583350eda30642d783ed216216b45ee54bf8d621b4ca5f55df91ca1e145e48bef0aee149cba38bdcabb312bc34e86e6a8eb1af43715471895631caa35c6cf2d590d1e0248047068d518e9b5947528dd21d638895c7233e238444388e324aa1af4a3195d928e251aca4995df01ae0d941b194f710ea15fa9ced39d0ab959f63508602abd31a9cb3e531f8be61a8cb6345538d4e15d49bd92a5263e154c467910b227257a2ba7c2472d8e1184b935741875e5d2ab63c7550d96091c45155c98e2e5722a4bc755048a1a7c45154938e26525aa43c595238d3e36ba085a12d8d07ee38986a30c01075e1d481fb2e96524c0eb974f15b9075e1d483d1060e521c44387f10fd64fe47c683610e2e572418e831b068a0d0c10e81d70f5e504a0ebc1c103ad573e1ca91252b9d524e1d4974b03f6524aba9c24b0da60bac1665751a40e239c403886f09a216743ba867d0ab95d3e1e08a54ae9b1b4c167574b8e225caa94ac58b25295d262c58bd083f70f443b6873907160cd4ba4830b06c20e041f6905483af1f4c3e781fb25ae075aba4c3c51f1a2b32ba2d2e70ec61abc60f5493848a524c9fdc6c917b93e36ba283a90e2a5cac9fd8add07822f241d4830707a256dc52a82451f1a2f72ba2c3c52e895d1e2ca911cae8b0ea49fd83c7075228ec12294930d922b2aba1c5a717e55d0636485a10ee95cfe36485a70ee95cee0a4817c95371b2c54d572b860e0f44adb875b2e765cf2b8ac24b059d5bd6345868f0df15a562f595ad0bd909ee138827b0d292a6e3648a9aace30c9c0c255e9abd20e62b29c2372465594607c905e8c571b3c31554998be61014b294c5787ba315a9d6c10b02a14ca61279498824304f409051df816e16b4719506ba652135458d50538e2a5a52427c3bf22951356427905309a934ee1b093ac909f477c1d48c190e2a213c60185732ce21d72427cd3b18365a6c26a8bd3109e41aa69dcc191a765bd46014d3b9a760f2cb8a91df075230643a784d526521ce4470966515a60e04b28570d849e0bd2b38c8cf239a59c28efd70d1836477c99684d4ae1b5c3460c5715ae2a4672b86c4d52dea4cb460156f38e2a17ccb9551df9806306438a8bbf2dd2235442991df2d371cbc5fa5671ace22f4a900c6ad2c21135690083a909aa2db41838d3b07961c541e383c5149a2b4c1b0947710061fac18d81d32e19480626a914b18222efcb9f872f0ed22fd4357851f2d363052699c3812e8251da26ac4d50752)) (q (ReplayFast.packedGroup 6 0x48729cac755272959e62338bcc8abb13440aa855ca72b168c0aa84672cf2201443693950e1a1572be0c3af14ad4e4e3589392a9131d54a4457bf880a15f486757bd976a13545b057bb8216061264dc59719355ee62d48bdeaf6f18c445957b587aa0f6c58357b38b5a2f42bd8c57326355ebeb6388e2ac97592c92596e0af5b09bc067826caf570884af357a9a1e617947e4530ba39a4c2abd3c52720d55b26b6491d88bff1a8431891f511c6238446f9255110e1e0c2ff931a94ef1b243658a768ff304dc0dc87f906d15e968d0939eaf472f8c2ba8bb8a9870f2c1ef938314f94f568ec93d5292507f6a6181fcaf4316649cc579f8fbe1dd2bcec6a128b94f3e28d93ceaf370ebcb9542638d0a098a89ec405227959e61239678911322242b992bcaf3310146e4487190e21572bcbc07b00fe06fabcac6690dfd5e462669790af27133c202857109dd1ed607881290f695e4628d84e6af1f1d4436484631146238c3ba578d88ca15c426786a3080a1d442f9976b111e4944436886b24aa20bc4518849230a121c23f86c309de088c22380d1026a192aa3fc40528fe4efa42ac8550a095e2e3a8830722824642bc0c6990afa1014bc096e0a4b71a642b5840508ca223c257925aaf131af43ba5353899a146c9a94867899e15cc43357878c5e47b2468c4ab28ba234489853538eaa0c1c08c9352a18b18bc862534ba6965892bc2c0eb09895e0e2cf9296af03469cb2c56edadda5172bbfc57d230a492c3af47e185ca1f8440583b2ae1f1b2cb87577d8d36517293ed27d08114f662ad9189a3125b82454c8a927b15dee3788694a65f15cc99757798096012430e5777806a00e42785775a5b65b82bb9c4d516e1528634d86352941526e34d861b29361d629a5d29d269550e622c9438aee358bc906575988ce5d62b64c8e311c2495444396c8998b0f745864cc19982331267fc6350c5e33fabb7d10b2e7d4bfe32c86fe84c7098c24348798946118c97f464b90f2192a186c30d23b15db68ec84af22695dae4479483277d5da60ca8e58aecf1af42d5876ea4431ac4910576581ce0bfabb1c025023d5d8604c8164aebf16b48e3575d891e3ceaa9fc45b2a7d5d6e72d818f1e915d6636487feaeaf1af43ff525d8946163c92e57558b224762ba7c59b25415d2e1808723116d5b6e3ba88c711bd5ace3ef96e0a63b1c5434d8573263a4482b50c8390939487610b921cac2b1ca4091540381c60bfa9dbd185080a51fa70bd65316f2385c61c83bf2296309482d8c0f0ed22f2c5f886af0ae25854619505bad665a8270bd65316f25b6c607815f0e720cd49c2838120b65b6c6078bdf2ca62de49db8e1715154edeb298b792db6303c0af969715be0c04ba788d50fe24edcba587572922500c839574fadb6303cb298b792d2e2b7cb34912914ad5d2e60083cb274d385e0af83350526385c1f88259074d5b6eb6d905b066a1ce41c08bcb0aea41cab6dcbcb0aea2f7c23187112ca62de419a974b2e9e094c90581530b465b6c2ac574f8aea118c35387110e9e2a2cba08a57226e17d43848c2d2db6497c2cd873318015d2e5e585750e22235c9524e17866a2a2c1f880c1016e0f6470b574187e24ea2b96c59f25415b6e43796daae4f13442cd925eae47579c925931aae43166c983570b81e21e42b84c46511455bde1e2914aade70eb456f55cf87ae573aa65c2f129955ba635296f6a8d71ab4a3553bf8e3e4efab70c71b2dd1461638f9184a7431a949d0542788ba509ab50c3bf02be0e92970c71325c1485e38b9216ad2701e4336567f88ca15b424241fb8c6207ec96b47ed8d4a4e840e987ecace74a04167565383ae13545f854698d4a18c49d0946925ad590e0988790a86f1a8ca1b5611848a28daa4cc76327f716c49bcc68b0ac14bf61e5917ca5f715f4b454c5b8ae615f462d510f8d1e158282dc36115bd351622c84c29a67133c2b993790ebe19c433a88b910d6443a698c4550a8d1dc611b832a8cdf1aa4b8444d58cde13542668d330ee21c5439c83070eaa0cd41c08d31159215f456e466fa5ce13542668d330e2a1ce41838755066a0e043378d3115aa17ccb5086311a8913563b8965320b613542bb8bbaa0b7594c3b8905b25d715f45dd505baca61dc46998acf06c21ce419a866f07022eec5ff857125ce2fcc5fb85b1080a578c20a905aa40319c4a2f4d3186c234c4b054d338ee234cc26a85790aee149c183875517920f148a596dd17824bec5e24d339a661dc4b29830725fa15f42b9875512ee25e45de8bbb1d0e00bc013802b0e5a2f0c2fa92eb2d422f14318920117814bf69ad8d332ca60c1c3aa89b713762ffc97e8c0d0b623a1c39695e3004e00ac61585f525d65a8461886312402308a97ed65317fe1c5445e4d338ee2075cb21935b1a6534be35795c4931301fcb3f47719a5e1334267965317e64fec56792fd0ee21ce44c484d50a82149c87c49899316262438a85b12bca1cb4b7f95e30ac22eec0158bf90d165ba4b0888d717ee495496253fba5fa34bc38487150eaa0d841d696728427072410952fd9a5e1334b2993fb0e720cd497e53fbaca634bc266935b17fd35163968ad69a5f1c546978755060e5cb4b298d4511aa4a943ac8bbb0d2e19c4b498bc09a8b1c543aa83071a8a22e2698c8c31a6222da697d3fb0ee234bc2fa93898e5a) (q (ReplayFast.packedGroup 6 0x1e244e8405981361ad435880451ba23cc45108f2b00b23ce406f84c480b33cc40248eed01361ac435a80091e8e01546b5878908ea274202ac007008a53746e84009846211443128666800f001c12a8d6a800f015412e805900120cd40228dd100923bb415b8ef7000e016c1338ee7296a0c2c19183291e065144733425580aa097402293ed1ba10176226844b1e7211d479540599e22012477680451ba20adc77b8055008a374412e826927da35aa02ac0451ba2012477682b71dee0a4c002805b291a4ffc6b54009808a37440248eed058a3c7c15b8ef70526015402b805900ba09548a98ee704ca09741428f11050e002418c8e6702da05cc170428584ca026c1428d6b04ba01146e880491dda0adc77b8293000a016ca46426580923bb412a91531dce01146e882c51e3e0adc77b82c704ce09946b58f1130a605dc170cec903163b7a163c2c704aa01247768f3112122444170891b0e4a1cbc48a91610c6a3d1a170c04900961872163c0491dda09548a98ee7008a374415b8ef70526026c345800500ae016c36d95d127da35ac13382e084ab012477680451ba20adc77b809b0d163cc43128f4704aa5744356917127da3b9c6b58267120e17f4160d5c31e55095679880491dda18947a380451ba20adc77b89a90dc2081e79c80df22ed026e0228dd100923bb4798809b00f6037406f8f39040e0b0416282c71e3e1a54a8383ff1e8e1bec39a872d0f122c841ee8a30840f01146e8809b01be3ce406c8d6b01ba3bdc03c80491dda3cc4103820b042251cc0e486270c4a3b9c1458f470df6099c3c48910840f01146e8809b01be3ce406e807900f601247768f31040e0834313862522e63d1a04dc0451ba201247768f3104aa026a3c4c7890dc23bda8b9cef70df61b844d4409b817600a4013809b013a45ccb3a842c84ab01146e880491dda095405e47898db6012477680451ba20adc1168788a857037c226942b0859614e13281711e216146545984f87ae29d2748c3171d21613624f85e6a9031a8ca40584bb096430c24790b8b097125c24990b487330c1c1cc584987ee108ac23c0d303714ef69de9524b08b10e48f25843887a4792a96c1070f5254b2c11c0dd304555deabb878ab0831b6c17f583f847a47a290cc445096a4864295583d8372562416f583ba70a0fb2c1cd7f717c902460488099030545d611e9174b06f05140df4ca381c25a925c4c5951925297e6518a5f075e2e22b85c1292e1560d609f81beb0670ebc3af5831899a13ba91cc33f12b93216642923898bf04fc9d84b7d98be05545be582f88b21522c16c0f72a0960ae29597a70a5d60a604480cf0149609e2ef8560b04b021c052582385764b72c10c5df0a85607e06180bcb03b03443c5581b8576450ac0cc14d2419605e13593d2b02b30140e98a4ab02718c43178c2eaf7b013402882d4ae530c1c122972899a75ef466955f78d8e0f34afb581180fe02041c3580f80fe02041bf5803b00630ca3dec6a10e321ef498d580daf9230dabbfc71f2efd31e65bc83cd164d2dfe5978c5518f213545bf5711a7425c44a3b580b98726026b798b78aeff1a84bbf58078462083246ec46711b90b9611280d305c9515622e9454b00b30b42108bdeb0072a2c16c8a56b00308cc0f7479589a21e52bffd51b08b21322bfec68d0d221be293fc6d324fd5fee2328467176d3e6e0738f9aaff31164919854a9feb3fd482182671b5918768fa91ab0c395fde8358c16afeb2a0416c8a4a8b9f3f1c87885cf22015fce7e390f90bae43c2103c02f040e10b2bf8c5d52fdf174c87553718b1615ac38a97a726164dc2bf6d7a70e855fae2c68558afd3197c3308082afcf5b7426257e5a1da395424790deafc7393424b90d6a9431c44a5057e1a1e6438c2478e5aafbf063c7db848f1f75565627080a72b2a15fabeecb7317b2165c2d48bfb2cc23052af9c3d7273244948c141b187be06c2ab4c4f509f23d224c1c983130a020a9b6c0f726d950de0299568a51715dca1b5113a3de57cc156460382824ec2136c8df224623843f588e30fae4954352824506060eac39081d327424644136831b2f5a0c843018443044e3b92414c5f322251e969168530884b018c3c788290f4a4a2c21242a98d8e0aa2bedc3af048a0f543658706ab7f1b0c12286ab2b7d5d462ba92a4a6b30f44b454e458b52391294ec3cf26b112762339727253a127233fc1891c650e662ce84d12ea24e741cc88df0cfe1dd241dd1b9235620eabecc5ab0ee95f5e266870eafab0ea43b357d3a24a5cfa987c4cf261d23762d185588f13037417e46758f120e5a244c7090e061c2c46e4481891219d4240566f8d4e15d4b3753f7adc2492c9df470791b6467438393f6a4db0f448cf52658d361d6a154c3cd24da07dc93282a8afa308dc0f7546b8d9e1ab48a3946aaf9f0ccc197823526795f36789818f1c5146563629194a3a31b0c8e85323a6461562addc3d70b5a1dd2adbd5b72e7a56ec3ad57cb807e00f4198523d997e48f2be4ce17164d57f6039803f007a01c4afe5773aee62c7abe3c4d516c945be8b78210af8b18f43188c26af873884783818f1f312ebe5d78b2097432e845b44baf89aa2dca5d0c4d5162d1f2e3e58b4896b72d6c26a8bae8fc72ddc26a8b248f9713545d04009843e0b7c3f187cb0f1e00240ea521d8092) (ReplayFast.packedGroup 6 0x242618193f891eb0efcaeb48b5916a0ef4aeb89b6916b0ef445a89b691b70ef44db48b5878e23b23eac3c72c711e261898e90877b19441ef897700e201bc0398075077a237c3c196e113050ef61de91872f1118461d78706877b18441de46fb8e3616844444611934e184438d8017123a25b47e783d511da5b2c46f9123116a24f41e092568c23184492b83b507521c6c00b891d11da1b2c35483df11b5184649e86fb2dc244a44768611049e539c1d487888df7005c37d4789adc24e5c2b989c92cd223d237dc8cf22165c3c48e42c7858e23b2372c3d51169194600b891c8c231ac447a44d7a312223a1ffc5730e361a9c95e888e85c347643ef9732858f10142be86e480bb238c44d9474802f0b1c00b805d05c21bec8a69261077a1f544a989a712da26dc93687df07fd0b1e16382e087ff5b844bb42e1802e017493083bd0faa23b44a983ff05c226dcbcd84d685c323b41de803b008258d44cd82e112ee24dc202826b1b390b8600b805d24c2254c484896d0faa23b4170958c87ff1c7c38d899b2c6a26da02ec3bd002e1f54038806f007e01040398075127a1c8c48988ed1272266cb1a92590c22184c32889b7134e0bfc344868d0d2e25dc4d083b10afa1af41ff8701079601743c4493991da074c49bc3bd007e01044bb84051fd1244e49b899b122625da49bc03f00824cc2489d14d134e244c16389b692270ef4bc0897c921f0f441d797288dcb4d9c925911e8c4f0914bc545ff8e3e5e3226bd26b12d90c76023970a85c31b244be4017877a0b843ea8017135e1c44038806f00e601d418e805d0dca17fc467910b225e1cd44f2431d863a0b8431380172bfa24dc0e993f712ad0c76afe8017135e1f5417085f30ea2189c49e912907620d8418096b485c3189c3ea8017135e1c443a88071008201cc487891311aa221c49c838505c227cc4b1894306c20ec418e874285c300fc02082e10c210c763f583610602135c18e84e31a550b8648988d5110e005c4d787110c5a1d0448782e1127a24e648795fc9227005c31386a9135e1c443ad83a924ae005c31391291279243e3ea807100de01cc03a805d0dca233c88591f50e6a2682372c0170c4e1aa44d787110eb60ea4b0792571271183e356860e8c4f23b48a689a704961f5400b89af0e2200ec01f80410d7a1a6c313828b29ce0b5c1d4926511ae226c372862d0c7a183c4cd4627877a005c4d786b51336592c4bb42858d7a1a6c380401792ee26dcb1a899b135e0ef4202807300e2005c1c3806f0c4e254c142825d05fe243c1b095fd1279243e01d803f00823f6c6c5826720490a163ea8405007600fc26a82850d7a587447682d704961adc145428592e60a144874627a29a23b41de807300e2005c1c3803d007e189c1e2832a8c4f10140398071070e24f401f804103a63f6c170c36112a5005e1de807300e201bc03a805d2c6a005c1708627131e266c039807100de01d402e888f10d621244369255099e1c543ea87510be65dac962979311720c4439a89448c4f58d450f894914265dac0e982c71225005eb1a8071008201d416382e1002e5fdc2a585770c4e5e9c86484051335189e01f8041143e244c4a4840503a63f9a00bc2e100e601c4037807500ba58d400b8a1d0b5e047c2a38735141a5b740378075098a189a506c07500e2151c5064627807a00ec518862708fa13746af462780ea006c215806f007a01040398e9d1d32398c27c8626946300ec02084e509c2366423c90be943b58d403880730712287401e803f00823fc475790cd20e2101418b8942943b010450e8a2189ca434250ec03d0076010474f847d1ac1283601e80412da924e6894875b075e24e2501c59d260d0c6e1b08301063527f602392b693bb5d1c895912e93a3530488f49cd8be648ba4d4c1a303363b7a48dcdfb033e36fa48acf5127923b523ead2730fa9234634d88d092233ebcb2a8e7292130ee492b47d5937e1f541de89af12da1cc426a895291a3163c46849078842463247bd63513350ef603a807100e601bc4c14285877a0a123eac9bf0e6201cc03886d907ca094c037801500ea1cb48a896028f13454416646fb876a495a378c5f3113a1f5493c46678e3e4aaa32dc24b05fd189e50189fd13ba01042628667140e12948624255aeea448202ec05d0106461c12a439386061c8c2be86a7072518762be92ba8c0b101488f4393875a5b941c943ff8d3646f2170c3c524ad0b1e1e3828485830f5c18183ad2e790a1612586b729cd095639889be80bb1cc412a89ef0e62095402e426580a20134349868f05a9095639b82078b5616b44ef409b8b4a16b44f0405d8b521cdc5064059a3d24ccc17f80558d5a196cb754009aade123cb35400781363cc400386ad0582002479c80491dda016404d80070d5a45c477380551ad611d447b89cd04ce17f477b86f11e8d00260248eed00b2026c00386ad22e23b9c02a8d6b1e62113437986ef14423bdc7a38f2b04ce17f44834007808a37447988207000e3d1c3c4805c800f002402c80551ad6001c04d80451ba2012477682310c0a181c7958ee708ea23dc1338ef701ba0be202ec0551ad6274423c8f408013016402a8d6b00923bb4798917100123b9c7a38789143a27442fe805d14423caa02cc0551ad6026c0248eed1e621ac435a80091e8e0164226805d1e72))))) (q (q (q (ReplayFast.packedGroup 6 0x34d600a92229a67005490a4159802a0562050c015014134b600a94c69a5700548844d25802a49da1bcc01506f1347e00a92469a3b005491348b1802a22c2465c0151195346600a916892c700548af4031802a00c2041c01501050e760b3839c877b258c1de903b08ea40d21dec47d0779258e6c38d8508e6360a1cec96301b6039c39287270e562e241f683f1073a0e6c1999153059d258e392816b27560fc4199832f06fa05a48aa9393002a0fb40af82350e521d2468c923312c6008492c81ee9a3317042f34d0f942a282c4f58891145132ee0fb8a3084cf364c1338fe097131b44b484a31a32a46acb9f421184224d1c118874c945f0edc1964a2daf3e4992515c01508b2482250fd291034e065477041e78102533c0f38416943b170c9b84a178b264d4a509c74f1a651e56362879492a7012c4a94a118ea64c3a487c6a9121d12762cd849c941b00dc90e4a078d465a024fcc5c32479098e33b826290cf1c6c43348898e362222032c4a500c927ce1ef984e93cb1aa4c1949d78eda2e224e4c6c92b7526fe38f979291231b1444849b78d464eda4d7c6a328fd269e388949a93431c6c99747e987561fa243ec59110f9002e094800a933710dcc244997842e55b2003c047000d263e38d93e692fb1d3caf447ed8e421fb24bbc3df23bd1fa639087e892e70f0476946dd8ea61b724b6c71328d9258e25e941890fb15e443e49578d3a596200cc01508ba08ec913400b81e20402002c47500161e6c0538005001e00621a7c34f25b1254e06a9844929b25347d48fc9035a37f24a6c94d2162065472d494d8332065c71a49498b32165c5ef41638f06448c181945f0cee0e420b0c01502c61a3c0b0494582be159a4a1cf7f1c9e066c79e493d9e8a39640c78fc692733d140cd8e58926f06246e749338aee10148604919832a069c76c491392f2265c48984a3123215dc4c24919809a013c48c49139226265c011806d138a104c499857713b524ce0348067126e06fc499493793c610144ed4933809a013c7d78e3d031e3ca248ecd771f7611d47d749199e6e392c034806700a62462489c91312f2265c2bd806900ce014c026804f12fe128c79b8e4b123306fcbef4913a5ce26ea253c139026e1d0a05ac463094e02d424d490da92a5bea484cd6908f23c9247bc19503223742457c06900ce06fa449c88f290646123ead77d0fbe5d523acc72722a51c1628593488de3036c8aa465182820d4c28981228c3309a4c14460d802a54fa278c0332aed13a66c78daf0e7a369a205c3f7086e102a238c03301a21e32216c235064e52a4a2343e38292115417cc7490a8d0b1e0a685e10e92152a14bca2b0d6e243212dc07b00f219aa106c6bf084218d4105c61911261262054c7110e3632ea03ac7110e3a4752039c26b015101c621f8447217501be34c8523115d019623186bf093101061da832c807f0d2cb0a93da807b13c438284e880771ab432c860c803700540279248803300e423a843f25d1005600a97cb04b626fc03980710faa1cc41c34015802a25da00bce5d21660a9c811401592fa1944378893d00ca0be400c8a2d0e3a00f42518a17016e00542d985b1140e5d3c508401580de01d403284c50de2005400b80bb0076006c020872d085a11c423a8d57091a354201ec06505f2006451686a7127a1c743a786cd00de01d426286f1002a005c05d8071007a01cc01f80b71b6e343c1058317254a386c46b88cf2bd2522417e837f12e6383c1f182971c5900fe032806f00ea131400a8017017600fc05b8dfe80330b1c252869d00de01d403284c5127a00f401f80410e9e1c7400c875b0eb2083423e8fe506323a6a106c03d007600fc6ae83191af9082e01d80411c7211f46a94019894a1a74366806f00ea019426286f1002a005c05d893d003201cc46b88cf11361b9c1058d0f2e0e1cb414a820d1c0d082e252869d002e00f400c803f00e60a8414c829d2e0e347c69a8d191a3a082c1a483171a59183e0ca81a71d9d019649e825b137e01cc0388065071200fc02082c70c1e266c35686128c1f26bc307862d0e6223dc4a9880125b65722307c60f1336005c48e801900e61cb4398820d1342254c1b089088c1f00fc020860e858f0be44db406585f226dc0209259133625dc17c80650d6201c4037807300ea0b1c4c1490983ee3f3247bc937122523b68158d8904d63f62154c2470551236e390938c8fab1c9437847898f12413c18c8e8a8de3096c4df466da516462cb4c42f9adba0be2238d84b1c7238fc2468e3685f3096c00b866d126628bc36088f713ae1a8c3ea806f0076010403987630ece1adc1d4891905f2090416c90351b06349423886f126b62532336c7250cd91f5612d89d7080a27e2336c017123a58d44cd935b127a005c99590032c6a23b40e996dd135e00fc0398075134e19b416c863d1fad096e328825b11b658d44cd89a7002e01bc03982fd00e2010403a898312ee101481b82d90faa23b245ac3151cf10ef623c903284b70ef44db825b0752575a12dc8b52c6a266c35286af0ca2090412e86cb002e005400c8909127a575c1dc825b12da0f54ac693fd222a254c460846124c21a544d797cb0d9e0d7c96b89a0921358d44cd88b5007e074c7f08909077e25b2484c9090ca124de01e803f06260c5473d4913807a00fc7ef83191d19) (ReplayFast.packedGroup 6 0x3948b9523f90021c649f149af935e290a91ec2d9150d48ce7838f6703363882917cf7d1f7a061c79d51878262461a913c4af094a2f4a911c72d0cd548765e497231781112e029844b01053b0e1348a429bc337840c78ec2a42b454c1995209843e44628f1c73322a5477e13480aaa31301448c444c988b2179426451d5808a372a6a5c0c9019e352a8e5c025016146fe078811aa35754840b251a79e96063c72e5189806207141994e67832e063c7334d6b831e35aa8c3c13502523b6a732c12b02723992730c18f032a39828bbc9a30c6a26ca8b9d5212b0d45a60259842a2c304c4a96515f858a51ca6dac1911b6945466ff8a8aa29b04cca278106a26b0534aa34c9b8b1a326a895c4732a1d445621f923ea04f10fc1fb89e4a00b50c487d85d122013ff613c962a9ff33ff47fc8227043240127fccffd1ff208748134ffd843608a41128ffca227401c10c9028a21350b42054425808a123c21c8424a18b08a4b414a1d899e28724eec58b26fa27721b2c365068a04bc3a150c19d7a3d440c78dda9ba337440d0818b033a36fa6e8c9150312061c6e349a9923626a40c3818d1ba10b0e1619318923743044d4891aa183375475b81a91eb542fe09987909b3b42fc8608dab08e63672860c47508f2433a85fd0c71b4611f487850bbafc2124c2468e48a0e335642478d9ea07736ec2478ea49aff3d142728f2c91db10fc002426791da35fc1334f478ad63d1a81ac56d26fd40ce33e96d08fe707dc2d484210fe53ba60fb81191dd1409634e889b105e11fca3786e2873305541cc50038bd6179c306c14b01d218327fbc24b0d6a1a52463c5a51fee15cc26788c7272e237c4678775239a4eba7fbc5a50ae60f741eb83df272e233c8e691cb251a054c53d8b1327722d92308c2450c213fc635497da9fd31a4c2d885608fe702dc36691ef22261fcc34296a09fcf04bc27c852e800311cc21f80d1096a210441f881d24520004a8e4fe5838e07b27efc229006a04cca124fdb806a538a7e8c6092b2110ae06d960108553f3e07586f508b6131215cc1c50572115c30491712a2e09ea7e6c14d0a853d363a796ee935306244d44dd79bae3d340c78eb89f77146cbaa859122693eae266936e9f1b043c8058187031e37927c4cfab08fa35d27bfc0dd01053d1e2c681552d564e3a118c0510462020a4ebc5c313ad3ce6122973896031c7c3918b00958f02dc3bb49d187562742560cac707a22b02676cf631efa1b847c44cbf8d1a1a24bde49d186065c44a3b862d100a200c3a692550fd60d7c4e84947928e5de44a74c918b2e164c6484c878b32321a4fcccbf13f1275e4eb9748990b020403e854293f332144fc8cec9e6f1014445884d00793cc6562830116153ca6161927b0d293c9638e83ad2e553bde2cc97889ddb057c773d1e3074d3b4e252934a9d3f089465a4e9d80ee0dfa74dc7152fd932a605b8ca89d33133c2328405277e5dac748888b0b9620c423f4e91880a4aa49df4e8b8aee5db2743c72306065f5a73dc6d704a60f8410493b92c06026416a4cc380fe4ce257ed1710c9e454a4e6c3031399193e327970095e72bcc57e8723198539e6bd185730afa2ef2722c239046a0a1a71cc0f129dd38de01980cf23c9383e068952493bb162c3b744b78b2a27720b1c3ad02c5129e06a87430e7e129c25b467d8cfa19e4b8c4dffaf6a29bc1e88a7493cb551423a943c935f2f1416c8a78934b01440e28d5c82c3094c9dc83e104ca05824bac9750b165b5a4ccc2292f55261e0a49546930308cc196497bae96237a4bac58b264125ae361877492a3168c3968bd6927704eca81491783760542482c097016124061da9337049e4e1c35a81eb2b7923f6311915291e71d4cb8447738cb21bda240c0330072120214bc297135a1dcc4c0871b1c72211c8e68729130e5a244bd48eb9fee3fac30b8fd091671c6c2b98e0f260a5cca446c65926d522066b68da709f2367a425c23506fd1f6625f92f68ee726b414b899f0fb226044c6871b109624ec440896b265a25ec1d4877312e9220638d83ad1c6e1fac46a9396909759944b5884b0e52261a425c71b0e9e17d401b8039006a1334c18884b108e212492a881711aa0c1c4f2895111d60dd4b47967d133120b621085a921c51f664c0857d12e91dce3538dff234e1d7a276c4211c890a5e4cf829713690ee601980390ae2119434e87731c1d0a5e1dc8981006600dc01c80350ec61a2c35b86af0d660a5c47989050e3e26bc9df862f1202220c4459499231e442c440884d122e23f48fa84ed11650ee64c096dd006600dc4d289750d3e0ee44c692e70ece26641d493bf111a1f6482d826f048a25aa1dcc69f006600dc01c87530ae226bc23293b5133220b4415914b10921efc70782450e4625ac1dc893a9ce712fc17986fe9cc747b48d591a889f716ac08c91bf09f5393e180936894071c745014cbb87b632ea27dc5ab229113b627a84fb09d938e62b98e0e9c6f00dc01a83ad2e35120625784809c1f133cb2e4e0789a23e32419d34f106617da6ffc033007258b26dbcb63075a2b2201fc141007d3666a7483190f9a363e3d6800a9b17086419f831528a120de21086c50b36119c26888370931005600a97f89b070054bf44d7d802a50da6b4c0151d0d357e00a96129abb0054af24d53802a57726a8c0152465)) (q (ReplayFast.packedGroup 6 0x4d2462092f480031c94a9386db0e5a4d9c805814d26de151c22a94b726a60004abf80bd0e6233b401393492aa203cc9448eeb1ff23d4c8059437289a3d5427286e121a5000639295270db609cc3969367267e05342a38455296e170c0008731279931066ce90bb176d00067a9900b256e4bd46ce90bb00023114620863521a5513695b900b24e65134a27c0cf01a240f2a26c31d217e3c1aa1ec73107d11e263c48894a5eb3cec87981a91c99353697a90189a97352c6a64e8d826204dc74654379b3a41a475590f121ae431c099944ca863125c72549a99c9a068c879491b923626a4a12cecd03263e1a6b9c47908e635ca9b4d7cd1f394a26398820ea34f469c7e542738ef64a24139872526d24dbc95954199df2064481853698bc24da41395401a2ba469c95d86e11ccd4ff61cd881ca6d3544c40e534d818e03346ac52f5867e3cd23f9c3d90fe5399e7338fbca50b54ac48a52238dc2431a8e5cbef0ade2f8a82fc12902663c1a509c71b1425352e0698d4aa05b04ac09b8f069ec33d2c77c86e11e753afe37090b29beb0d0419f905486773c8c777833b1e0d09ce36d82730e4a40b42a0936f0b6217840bf8181029254ac6fa8ebe9d9f09e4b314ebf8a8e4ffc22a8dcd126e37842398f609beb4d6c99591cb021924e61d78b70921339347be819b1e750c9649c8f8484ff45746768187245e3e343708f4a84e71b6c192872526a63b3c0a4854726de15042d894210db20bfc13f82730782417c942869486df488c7ae8ee1033a3ea2192cecf02921c94aa68ecf251254ac2f081490db61c948168ced22ba3d4c6fa93ff256e35bc019808926a64dbca5b8547064a02fc21a845506de061c75f82c526d23fe4775879b09e2547448452b79b1236bc3708da2a5131c942a05223a4463dd40c88ecca447062c97a500ba0163a02767c6db0e4a3b3c2a093530bc205f413e94029d9f1b6c392902d0a8217849a986db02fa4ffc6fa845d244537d68ae8ecf1bea1b84944436f86de4572816c4590bbe330c2a4500b9d6a1b847554eb9831238d21b7cced1d720dbc0c586e1214939e673c8bef179215c46064f619cf22f227a9d0f120821b848814dcd9ea637340c481871b913d568208e8109ca40da767d15d19da06247264df599da06247094db39b663b3c6f4818f1d9937866fa8ecf1bc13bd69bf90f09d9f06240c38dd29baf375c7678189030e3702767cdeb03363b3a76ccef5205a3d826faced91bea066c7aa4f8da56e3d8a49bd34d1f1a24dc8055227a44e2edc2558bbea2bb45747c953f99f06061c7a04d8b81e2362a7b9cedd034e37e2790c5790ad630321b7c36f1ee6061c79053e795862b3455d84d515b54f8e01a8cb4a7b7024c05853c9aa0a24529dbd2810ad14ebe0238f2e8fc71f8c5f753abaee62fa2090c0f702414e365658acf21d22b329bfd37f177e5ab45dc537fa6fe30642be8be4a6ff15dc2bd8bee9de3011c778537d88aa58329a9c08126a54dc603680690a8d4dbe03d80770a8d4da67fc8eeb0f1d4d9e22e866b26a701f42a3534d9f1a3b1a877d4212776151a67fccff21dd4d2e89f96a4a4e309fc9384ecb84763dfa1b7c18b03223b2a140c13706dd09d613a82810d294ce68a9941ea6631cc49a4532f8e62588a990c68b26994c163449704a47b18f431a8c68a3c3113c218409d813a03028eac24529b146ae34c8713291e524a85ad23d14a53f76a9191aa9ebf0ec45214f198db20b3a782cabb076228f241bcc1d17ee2f5441b8c0499ff110c21e90b4916b45fc5ee427d82fa09f40bf47899bba1e2445a8fdc99fb33fcb0f8cfc9dff2f242578c189c0b012c02480451c093bce0138efe9aeb11748f04d6f9ade35d2716c191031e38b2778c04b23a93ae675c818b030e3bca75ccf5f03223ae26eecddd29da308275fcebf025604dc77886e11e0936f604c82c5018135be0698d6e9aeb35bc06b80cf1ae9356e01a80370066356a038c43900e124566de89149dff00ac0b24ebf825604dc77f4ddd8c7a534a6e6cddd031e3afa48ccdcd12323c62969c03901aa4c12775c0471dd5417624b905c9ba31cb436c873125a5245648a8dd11baa069c75b530f830e06440c98f70a60f034cc1e5305887e32d2775c04b00923baa6dfc0471b7d4bde028822d01054ba60228dcea5b7036cc1a52c59c263d8c0cd8ef8a57b4ec47b152bb9f26384c0c78ef8a56f3e4c0c38ef8903b287c71a8fa9031e3c8a320d21505a9001623a9545000a1e6c320881d08194aae3468251049656926dfc0451b7d4aa606880c51c994a4601a94e09d8b3b140c88f6c93cb10fc4f2528d9b4660947265277a9e202940438e409eff01347bf50c1aa4202c27c7c7a70f5a1e8c3ce8f8f280136f66e890c1032a06446de436b867e0daa939d27321ea10f486b5273888e10e487244c981d21b6c264526d846608e41954f8f894a55ba6c2d573208135be6b780cd01aa36126b7cd6f01a23e3a6a6cd4d1bd603146b74fa19f4237d22bfc54f0afd36ce7ae8dfd03363b826d8cdb11b653e8648c8fa09ccf39340c78f3a9b63399c6d881931b7149ae62c817e9cc3013406c80829b6b39846da8db0a4cb08cc11c8330a00b40142e797ef1f7945ce22991729a9b03340638d4ca4c306ec0de8082a4af175481e524b9ec63be4924c19f2085491e2e085eaa2e7) (q (ReplayFast.packedGroup 6 0x30443508c1b17ea30645b683d72e69379e1be8de6a75f16fc8495367aa5624da9a3d34726cd4df67e390f90b9a44029b3c5bf129244029a3c5bf0b894cc685485d31f514a26bf88fc10ba23ef22e2c5c5251148ee15f9331247616da998cfc721f217342db490581ca241297ac9f90b6d4b7656883b114954a267e485d321f517162e285c91f8116de2db9100a47b30645b683ad15a548d66fd81a71dbd333e0eb84d5199d2ebe5d78c2ea45f2c6cb298b6ca39730bc590836115b1329663a84a319491b3e36791f12f2944962cc83d722492ebe5d78beaa067162c2b59032a24b51dc8929126a067133c81950b78da257e27a7cf412cf63e0a777cf351e96185c7774c4ba1c6441430b90208adf15bc6254f21887a110c85b4ebb8da65c9437c4dd99e42472a6c3cebb1bb2063c7a74d779aee06440c78e309aef3c740ca8dce99ff33fc7c880cf1aed33fe06980cd1b0d01c60388cfea3f31164ac251f188ba116437f41ff83fe0b3a8d8cb1306c22b2a8aec7170e2a2bd28a8cbeb183e10145e250ff899e48d2136c3d704d9434e17682ef010541ae17882f301053bd6892896a9d9b1a2c34786fc9bdf0f5c5bb4de786f6020a649d1b10eba233c88588be8ccb0f5c3324c6787ae25d255ec30706062af2434c8e3238d19fe3508a4e8ccb1b24255d477078f481c434426d84da25aa15ec2bd07dd037606e928105650cae19581951bcd0cae33f8f7084ff1b6c13f832b078e1ca4255427d84fa5902195c66504fe6064766832b0a1616d46f792b502be207439b83ec86573b34332827f30325bfc2b091f126fa0b4c286905f065605c46ce85c7187d0cae913832a8ccb1424766827f30320afc39791010b8e324a255c6652a3647e42a542a18542319c2558c488b9f062c85845c78b9e171c7de85c921e5171e2e385d51f91379e0c58de69d9b1b6ca1c827e85630ac415e86949c4f389c8698f41031e39526f8c1a31be10a862578c66853743fc14d82a11c153b060d581ad1ba537fe6ff8ec1033a06846e94ec19bd2069c7664dff9c6a3c8c0cd8f749bdf489c9174c799bfe31e48a84ddf87ee10dc2134dcb9b96377c0c78ec09b9706240c38dca989b4acc169d28905a65d6a13fc72904fe142c0a18def268256d42a58f5322ba3b8422a85c9182e41ac91e81711b3a313213fc729268209fc6f78ef484ff37bc39486db25ce591c96e827f02de402c973969f1ea63d646ce84e517714b760b8827ea497089c87a523fa15e3d140d38e58a47b4574676827f031a142c7704def8e521b6cbff48ed81a223b2516c6bd1459002621c80089b8b37146f747958ea61e52635d34718d50e661e88398a4471a8491f4c918b3232427f3c43b1fcd46fe2d09742a1df04a48df50d58e9654a2732c1311cc93f4611b8fd09f17085cad043478da60d1a105c6c5041513c606684f080b308ec02c400981a20022160c71d0581319e64f84a518cd3dbe8188f63034a410a706ce591f8e06247c24deb9e3a3dbc0cf90aa9b833e2c777818f1c15183e706860f1b8206446f550d38326065c6e74ebf9d7e429277ad2271de9326e64989d793ae326a85dd85113e60f4c5bc4fb380964eba7c4d22721e13d668699223206d3bae22e87450a8d3b9606893bc9dc343cca1490429c233d247c3819b1cb5221606380d31c21180644286009ae736848768da908ea4332139d23d04e524766b9891c9b433b846cd84731b413b8623c847d21853b3e344868d059935ce6b98f8885cf0ba4173808298d751cc1964aed84662bb2623cbc10c5e2f0a61ec0351dc930ee34c869f149d2bb619781f295d32ba49fc818d03263b1a574cf591dba067c7e149a993523d74770819f1f910c961928fc695c3037c96e49a9a84a061c0c68f48864b35ec23e8fb284e753ac635400184e60004392854102925a5400081730e4a09cc4d486db1dd600040b381490a8e1154ad693530e5a4784a9597652656158c6ce905f064a30ec61e8573188d26a6392854104e600040a496950e4a00040a486db04e61cb49b395ad02ce05d43b3856328d91e26a1890d485530ebc15444b184ce5392195c9a91ef90006998827300021c9419590ee85a7065c0c98dd2800312c422c827300021c9419582d32b2512c613980010e4a0cac39686db0bda50ec9ff940086570cac25882390e621c9499e44b180020384139872d0db60caca1396a50bca05a49ff92f524961b8472e8f4b03524412195c6db04e6053400080e102ee5a940b484b10e4a56c42f2872d23c23bac9a993670a8e500c22a932b1d9e417c2b1832b064a1e245768ae10aea2ba282fd0bb2fc65f82258c00101c205340b496a50b861794392872d0db64d9c00093ff04e61cb48f0900b1ea64bd425884e50a8e115486986e1206d12c680592f519da03cc92584b10dc2089483b44b1806a3bc4939905f25ea51342588790a8db39e47a9461383c2184aa26d0bb205e50de06580d71c254cfe73c910285a70b4c07285eca5133b847e481a91bf931067099043035a40c2000cc4100021c9413990ef8db615042f684592f093baec0d92af2285311679488cc98831b6c3928c4108b24dbc2624c4180021c9413985ed05a63104959817c988309cc39680010e4a1b6c2f6943b280231640be40018e4a09cc36d814d2a4e151ca5b8455000243bc39892af0576) (ReplayFast.packedGroup 6 0x8dc196428b86460a2a6e5c8c717a1370e13c948a9b0f372c6eb8d871b9a08946e18039258d50b62a0923aa6bf26744d9863113453aeea5d8ebaa2271b447ca4105820a50b4a1f5007a68e43e2375d7c717b50cf6375977a86770cec19e90069f6b1ab4a2294cd0dfd372e6e68441086e372c7da4dc3826e370a76dc3ef07da0d5cb8a4ed1a6be444a717ce2f032a062c6f44ded9cd2063c6dd409d813a1a526e1c12d02763b6a6c3cd871b8637b40cd8ed09b8706240c38dc2a02b1cf48814df5a02a37d47914de1926e37342398de0a337425484885d12119318e63187629f2b1bfca2086fc9e03466c96f81ed005e104267dccfb1e0251b47ca427f84fe0002a84d50921d554a610e9168aa4f138c4ff5523806a00e475050078682401aa75d4eb159154861ed8a7caa2f30d456e83611649543e9a693071af5542637090fc854f0a6c8188fff054e384aa83d51b2009499e3469266a9ff3b34b8b96f4a9e310ec22090bca7cb1894c034e8fb01a16548d84ccd982e33345694e65827604cc7474e5f9cca397a85ad0b5185d461e5e68bb917e22f8c8da8bee94df29bc9f28a869c87461c8d547899c861e228c3d1b10b426032721c48d0926390a738c3131419397e8c38e71025e397aa37c6e10975413e827862504b533ee09c946e8a772d945ed9653162514e629d8539010528de51b8a5685430a8467d4ccd86c22c6a5adcb5b19992ab631a863d155953b65ba8361160d41968329227182953ae5e38361162146c68d88bdaa11f093c35b930526421a52788d08f09f23c4274ec0791d3909be0e986a504dd325e64b96d2996f09143aa964c969b32dc26a8b4ca9d31cb45b85471894651c28dbc7510d9609048db54e78b0a4762170c71105c1538ebfa8c088ee71ab43b94f0d89ea13f478646018d321802a70d1d9178953665668bed06c22c529ddd3bb14f128de51e83db146d0b6616c8a7ca9a7211425d4c95992a16842ce8c8a992b32542d38cd4a99f4f0c2d094c98b3a2f3a9e1d74317a14eee5e583db1621497e2fa86c711e510be017842ea3572b4458c8361181544de354913699af1a9c521449d8b361d4c362849c898f131c8e34cad81a240ba5d0cbe117422ff25a3cb47195a135466b519596322f8c26a8c0aa25f0b6453f4c9790de23948974b35992e135459a513d8c7a46aa510d10114423aca672c5f322791f2e67287cb1965421e9dd80a08fc72ee426a8b108e7f1c4439f45218e361c445cb449d884217d4268925f093a464c43680b3047e480c8ca82d489430f4458c44878fc630d2238c71b0d4e1d7c46a884911ae20bc92a84cd08c61014bbf8a07277e139c24384a10446075429087cf08e14216bb788ce8fbf44bc3ef93c29e17421c84284f71e1522ae45596209e5f13dc27a8f2ea98f22ac371519388ce464cb934a1191c2237cb678a10a98318f49d054ada1223c4c27b90968417108410554a98c5a0734aba519583ea4652909c80124261d6a7a6c71d1e99526e129970c8d9f1b3c37e5495860e22e2a49d0e50acd523e36982eb2bf1523634981ca8c4f17cc38f8626a6fb095c0e550e58d161a3c37b4ed58dc2439275fcebf2061378e76a8de31f4d3ade7628f5103563ada738ce65230e39c29afc21b044a3ffa983d34d018a37f2970c225019242fa158c2b105e941969138bd909462f12827c4512a1208c26eecddd183e5f1461747bd98621ef460f435d846a0d727fbc225044e413a7d2c23503d93a9e7539065062a422a7d1cbff16d20eb45674f57a6fa2fba6bccd791eae3e8c0ce8eda9ee339141438f6d864e0e2278fcff70496532202ac65d00a9071e0e398009ad735ac78f8fa28b9f173c7e44f3188a6583278fcd6b1eae06846fb408f8112023c6ac4799a4f61bcc37695808c3309a43cc86189dbf03a48aa4ed59bc63b7a719ce331ee2066c78f4deb9f063d040ce8dea9d930f5c5b14e09aaba00a4aa94045809201147044de39bc64c3c76481991d793b160cf81a51da93146291851b18a138be7ae8dfd03423ea26f1c18b030e3c7a0edc1db039535e69af8ec49ad735ac7b681891c5d35ae0c581951bc5355e6bc8d6b1aad337e7198f1f031e3e9a64fc225260d321e6438cdf0b52327a55ecabd1e613dce31e92e09aef35dc7b98fa48c271ad43095489882e105404094fea9071c7418186749e4f13947564e3b9e4e063c71d4aed84f22bb2a3fc449087a4362a37c12f28dd51ce015810ca8df04ec7684f01826e04ac7804edf9eb6067476f4ce781e2590a02ec05d2f11329603d969285430a846524b4b9696135467340e581ca4f6aa36c12d1db5513638d87190e3a2bc2a1dc1f5253950e6229844d080150c60ee832c8cff1aa433f4b5989aa2d62669ccd31a1150a6388937a83ff09440ff54278d1a0b3aa12d4ad0e81500e3898740a803098c36e53f98e562c6a9dec5f30eaa0c0cb0c911e9f6f3b747db84f91f7d27363aa89cca68f4d1c5f0852717f93eee56c84af0aee3eea25bc5770a4e12da453cad1114e2b2291dc76724754ebe0868d2aa68f148c28d8beca4774d1c91d93ae99f70a8467d53af97ea306c60c8c150b56476446f878317ca5b845df537d948e0ebc5b35289a5125fca2e2c5c526f948ee91d932d268e4dfc9de8c1b17ea16ac9d753bd98322db491e83af149a2f94bfb871b111a)))) (q (q (ReplayFast.packedGroup 6 0x362476880cd0ff20c2c8c045d79d0240fc82185cd036641042f584e117c9062628981b32a56175c81e94e109e240fc2eb903d28ae54ac0c4811f02823a0409286291c26031c0ca903106aa3b449f185d32081515e220843b206e40e41fd9406a7c700d49468cb48baf062408f80770bae40c40c581951ec64acc70945d789e240fc22285d70312047c0a0952b024a4a341aa8fff1da2012406a93e31d01062607d8f630312384c0d980f71d020094278903f017a01dc06f903d0bae1114a2b84f329fa4102a2bc1230e6217c42df44f1a51a515cb0a96192062544ca82850b0e0a3d8c016802506aa06247ff8ed11c2601249ff80bd2a5e362406f9039207a10e42788479208158660a19043031a4bbc7b15615a8ae40c49ee8f970a163d8c0c69042a8af062c0cc8f632a26410a946c137025604c48148ef91d020d4c9b65277a4ae4102920d4dd24f657449f6506780d201f403f9260a0c304a4078831d020608543d687b112c6112c40f8865208a40dc2068643248141769f6825d03824174a2b8e80a0bb4fb40bc825d20560c4c9e94e1fa7fe362270dc47900113866954928d255249da249c4931c3e419c24790608927124c70c848d1c35124e249905c96f72dec82c4d8da0ce363470f800920c1584e2de85c4ac03055c99b55fd95a62b7cbd088e3107217dc56455f9a36a2b7c3978acf0b464a8c3928adaa98f1b0431a94c72c0957a63698d5121a61bf23b0c57d0ec1579625f8c64abbb1c9c61654e1a7fe567c0be544d87e22e241674ea9874e05ac1cf4ea38d4e51343af4dc38afa2f8a5c9c04f1b652e465b88b91172622445c04db981c6370a3cac2410f2935867518d611d5200246dc518b89c214aa3b8c45d010608f43b848ab89aa30ba39dce0b067e374a1a2c3450e76140231cc8ab2c09106e20d863927ad44de3a79136942307a401d467b8cf62842503d18b140d4e8e34e9644a0b7452c9d18a4e9d0f2eec5dc94e120b61abcae295d715920ea41df8b631d923a1aa70c5a7176d416e5e28bb90c4e2eec82d8bc729c2238444391210c6a4f5639a8bc2a0b7189c5dd876d178e2c44b298b6320b62ef42ce8bb90a3e57745e2884f27aa2f02aeec627178e2c443b6965311ea2d8a313cbbb0e562ee458884cd0ece4b9c99583a9077e2f04521862716c5570e4838bc2813b4c6404e55bd848a0c0c1d58f46a99318d444847ed8c621fb2671cfc11f020624729429b853640c264ac6a90eb52ad64b789bb075e23c2558cc9519c52abe1a68380955b2ab4c098ab30c7a2ad2556cab1155a2aba5bdc4f909ee4182290c52116f64a845cf53c396d60ebc5254cd78d52335a794d7c116f1173e2e78f869bf741d47cc81931e0d378e8f891129bab378c6ea8dfa9af33ca46bc51bfa1622a5e54b93c3152e46fca6443ff981e0ffc5e555bb875a2b42ad8cb5319ea13545d553aba75630a2ad0d36d293a0cba8b5c6b122d5564eb179801208e0cb2ac8c6ad00aa1bda99cc3e9291e4fba922c3e90752491435882eb2ba2311499c9714ab1b1694bd25521aa422c52a66c6ad299933161eb8cc4894312845b55581a91e55deae8927b241d296635486a714b14656b178896997346545b54b4f99722e9c61784d5169d2cd659a8b84aadf167c2d18c8eaadb0edc19755538b3e168c63e4a8187be2a02170c5a505c1551e2d29547111d55361ef8a78aa8f21bc4729788aa7f1af4b6d47e38fc62d8a788c6a30d56293a786c69d0d56294259fcb3f185d1f8e3f18bc69e173c2c7868f10a99b08fc34a4ac787be2b1aa50d49b295d4d96acf82d29e5316ac2d68bce85934a7c1648f289c9f2b841694d79af7230026b5d59f27620b4a64bc5a310cd2e6e2d08c96968f35ac4528d788dc72d1c5cd452986c2393a19cc8870d361c6c35d9621134e5284b2d863526ca086402485290dc60ce4a6646eb8dd62c4aa96cbef2da62f72679ccf3185d533606b893a884f0fdc2134a1194224522a5dc68d0d221bda961c1250246009403b80bc96b71b4c96143db95020f6c58c485596b630ba386c70d10a94c3e61a8b252ca62dda978c3df150d4b3e8e2881ca3b725ac8e38c7e99e733cc5a781d7174d46262d291da91bb4bc446e4ccfa312578206ec0dd22852cfe59f8ccf1729469635d971ca25f5b845e24fa7844e4b3a7adc3552e2a0fba7a8c3dd16493b166d9981b06dd3ade8978a489bf7378c7628eb7261e3af26f8d1a52c8937560cc8eb6865737c419581a5033206b46ea432b9be20cac7ad81a11bf537c67d394bb1be23d42a5dc18d032e376a7d3c32b1f4d520e1ac83eca8df0f5c5b3522b887e48aa717c3cb1c5d4ef6223946ea6a30eb4a414e8b8e424ef2293c5271d153a662b58e98a10f1bd48434ec5831a3b12983c0a3260d0dae096836aa2bb164c9a851158e224572138c5df23f1071e13881c6800b10fc00244258196109233ec035222919ee33d867c9d331c7c74c546d88b25f9a64fc137193d1846354861086d7086c1b54fab8b523eaa748c71f1d21511609f94648c33033c30c522b88ea0344aa2922b097551062fe8a1aa87f13742398bb895ff11cc25d4af581e2458a572caf515ca101457f52c7a7a206126ebc5df05a5316e07190c0989f11cc6278c5b18e532f64b78941075a26ea469ca4711a62d9a659ccbd1906331c4488cb29b9b) (ReplayFast.packedGroup 6 0x1e6c81f87ab2d4a0404a77830b20520d3474e435b811a3e4c0b48d8902d640ac0b38e812082029c1a7903900223be402380052b3e519c76f8e13207e40a4062843b09f2138471c90bf280a1e9c1b187b321dd029e04680a71f250d3e0468f93014e02347c984f7208202347c9957f1c26059c740835b09c240fc283834e86b702347c980111df204a400285d7207a03a422684c2869f02347c98005226a3d520fcc14925dd06260a485b2818711449f28625085d029e0088ef901ea03c43e28f62802300447408035027e001496d86291c260624c1a957128ca030c070803f207a3624814813303f23d8c912904106aa55cc768879b014e431481f90450e8a546a0fcc13f000a4b6cc1a9465207a384c0708d8903f21e6c6c241f980223a040c480052ae200fc8148133306a04fca32903d01864b6c31480350f564314a8694092cbe41147ec830b1eaa1824a804189800a4b6c70981f9206204fc912818883f307e439b8c5e86970a1c98293211e3d07e6818818983423d8a093cc91190d029e062803324c655ca008c0f7027e45e2007c3db181d00160028ef9001e029c81f81351d0203dc09d9029002255ec3288f6e814f003c053928d1f25029e00885e11ede003c0028ef9014e54ac9ee8e81026640a2053c0050a1e3be2008c00f024e001477c80111f26059c7409225026a04cc81f90292a260d2cabf8c4080234a34007c189001e40fc2f2903d0bc2410c0028ef90022143481c848d0872012c82085c303f23d8c0b392371d0200d4abf943718823e5c1aa8ed1014e40ba118d57f1c2507e60028ef9001e40fc008850d207213cc2f090430bca40f482085c30346384c40a8e1e8023003c81f85e12086001477c8c5f1ec6528c01281a32a6e384a007c0051df2003c7408519096a54aa007c189001e41042708519000a3be402785c30462410c2f39003208a11241ad84f329fa462c7b1886310ba03ec7cb87d30f524b641a79031066a3ffc10e8103002207e4a2c829315c2384a1add045089241040028ef90b86317c7b194fd09ea40e42269415294508c60028ef90ca2003e82084e12052003c9ef8f630312041c18a816b2055029e23c84f6813f1f0c1b387a4801f0624814800f1b12410427085c30f62219420390450f5a1f340028ef9027e038404f80a708b634d41188215046e3ffc7ec8049062e2094a7b93d30bf240dc12e95b2814f027c0028ef9027e40a40078d892082170c3d888650f5a00d481e8445231613cc09193ff0c5247941ad8ed0813f40a40078d89000a3be482084e10b861ec44328407208a1eb43e6805f231613cc62f8f63013e40f49ff9436813f03840028ef9027e116c2f18d350462410c11b8fff1fb241740d18e12801f410427085c30f62219420388130f5a1f343ce800f013e017c06680c523163e4c70984f30bc6382482184f52071027e822845b2082028c0028ef90b8602347c9813f0bc603a469a809f0462410c11b8f631ffe153c7ec857f29ca160418b882508fa09ac911409f88b604fc0748d35046208dc7ff8fd9062e4f4c0b58266801f1ec443287ad0f3a146482080051df2170c81e85f1088a11e409f918b1c1e13cc95e40058312027c3fc8e81000a513c57a40058b86027c3db904110ae40fc3fc8e81000a003c81b903d088a05147b189e52072349c0b98d890066022400480a71c261e6c3d0804d01b648b4ad388451fce085425d864723d24112693c47915e927962e1809f0f6e410442b903f0ff23a04002800f206e12d4981400fa07a1114097810f09ba560c295800f258a21749ff92291b12513ca8e4005a07a11140978f6309e613e481c81731b12513c0448479014e1e844229303097640dc26e89e5000a0fd4aa5904495eb05cc6c447f9a0821edc7b18af509c21fe481f4af58f6e3d8c820812901ea027c81e85c302061eb43ce8857207e11148b184f309f240e4981903708e6383c6c480e127fe50dc833906090af1edc7b187f98bc249223dbc7b70f8b059c74047b7a082027c81e957f1c261f1409480f10f6d1f16abf81671d024104270903f0bc2410c0d48e128f6f13dc2ebd40d2ae5027e2e185e30bca410c81f9041013e40dc22087b689ef05a46c4409f8bc6410c2f2903f2082170c3e283fb0bae3a040cf84f71ec6112482294170c3e027c0d4955d1c25175e2f185d720851f162f190430b86179481f9041207210ec3dbc4f71d02175e0cf81671ec513de27b84e115e912d681f808d1f26051425a8ef90b6703dc8bc44b5811a3e4c0b38f63028a4104279810f033e04bc0ce80f5258a410c81885b3096a0b0ca9b93ff207a00940428d89021a513c23c920b014e0fb43cd83350f6d12d62f181899f2602360d981891f1a4aec6de8ef90326410cacf903d0bae0264c0f804728324a346948d270ff2410492b8cb524ee06e49f18d890f821f1423c9229104e4e4405384b509761a7c046808b10ae1afcafd53e3844608747ec8fff22bf0d248af5277831206cc9ff92ba8ff306cc0c48f8d1b7a1fe40d981891f1a4aecacf92769b7b00d40198e8102da36223fcc1891df2064c82181b325763e3404c981f251a567c81e85d7008e506465a8dbd1da1175e2228439087e40fc81c903709e3141c981418989e240fc0c49043031a17340cc8f63206203ecabd90290bae4db40b6833506aa)) (q (ReplayFast.packedGroup 6 0x1d8c35b92e72e8a2b645b98a511bba5c420fdc723099e0c0433d41eb98062db42ab8c1a83b31cbc9e641318a1e4d22046c0fb266901ce2f885ed0a12553a006c08d00e60034714804f1b6620741cd896e811f10eca7d408d82623884033915500a639240068e2902d637a40278dd302ea36ec72c819f1cb6170c2f185e11c9a394c21c84f929f901ce1c5800d1c5204c4710804f1ba601cc0b5881d011a0d344aa408d866a04641f6872f131501ce0298e491bd2013c6e98b93033e396c0aa88af13261784a488e5309f2262a006c0511c16013c6e9806900ce008c035806d001a37f403981731b76023404781d9075e366470088f103d6267420989792f7e260a0ecc00d1bfa01cc0b98dbb009e374c046830b00161ebc408806900ce01ac03681d9076507069438004811f02349ad89ba811b00346fe807302e636ec0288e0b009e374c010806b011a366470081ed265626ec4bc800d1bfa01cc0b98e591b760144705804f1ba602346cc8e01213a17e409480f100a639242be801103823902046c00d1bfa01cc0b98dbb02623884010825d1f4a380418c894080e70234b988d59001a37f40468e590382390423e81671bd2023c0988e2100a2382c185832700e63802046cd59026238840298e4900a2382c0278dd300d200846dd82311c0202340fd959b1cba185c4258735134507ee011806d082636ec0278dd30616002c3d6884300a2382c1188e01025200346fe83a900a6392403586290bf24e1c3048e5d043a185c21e8e370c920014082c6db2ec902360278dd300a2382c6ac82311c0200346fe80531c92019c010806b1c8210dc1fb808d0616002c08287ad04ba09a440f81ef000a17e420482ff08ea193c92c9701228a3932046c04f1ba6014470582311c02023484e410580a639247208437009e374c0948d590262002c3d387ad0f62208c3ce881f10ca3864a338e5309f2138c082852d084e07ec205423184d63662046ce41009e374c09480f100a639242fc808d00234424081400d875206cc00680112e620612008c00d00223804035802103da01447058279000a08640698231009e374c0298e490382390421b808d06390706011806d08210046006804f1ba604ac0298e4900a2382c034806b006e085c0e08e4105065cc46dd8d99002209743d6917312a63932141c0511c1600340278dd31ab209ac6cc8230838301447058217009e374c09580531c9218a421b81c11ab24d34135911908fa39620e0c1c11b760034b9841c180a2382c0278dd300d2019c035806d062500360288e0b009e374c034806700d601b41418dbb001a4d34069800503823804189cd9903b3097486041c1803a3ff2006c30b009e374c1418dbb00161eb440f879d0f5200d409581b30752014c72480511c16008431495291cba070470081d90f16086400283131c8200342fc808d081500360288e0b043200140988e2100a63924010806b03de4f4412e8d591c320034ad7874b1ca50c4e30492c683b3014c7248023086e0d9a0e0c30b009e374c1418dbb00161eb43e680350256014c72480511c1601a40358629042e0704c0b81d912a647946ac85f91c9a10dcac58e4085070c2c0278dd3025604c471080531c920144705802300da0c9c700831305063564135836314190a0e02781b305050c4e0d9804f269a0a0e0b68db2826301440278dd30e760d6c1418313026236ea189c04f1ba60c4c0b9816d1bfa061c6f443139ab200cc0298e49004601b41899307062e0d8e21b84111c810c5e1418051009e1cec705821b1ba604b4314950286273564141835b00a2013c39d8e0b0436374c09680690c52059c6f4819f01ea396c08d87bb0f661ff48b38005241a178c2f08e4d1ca61114a254283804201ac18583131c0207b418b82831c520c54118431780d60c2c01083131c0207b41ad8051009e1cec705821b1ba604b40298e490c52356401983171b7643bc18a87b91c5209dc00280cf1c6e45a421b8e5d2b36390218bc30b2e610c4e0278317062636ec714817502de36ca1adc04f1ba6014c724806900da13cc27c84fd1ca6396cc10835b009e374c0298e4909f2394c27980510e76382c10d812d00d201b41b187fb0a8e1ce41b64367a81639021b1c0531c92393421c8051009e1cec4748dd309fa396c27c8e531c16086c096862912a647946fe85e112c212b44ad435b809e374c0298e4909f2394c279872b26e108c6b988dba82631ed4877400d88b6085421d800d0432388400280eb0036374c27c89f508b603ac00d8dd301e2458c2e194bc801b10ec6fe8131260e00cc314821b0f161f2400684e31c824fc47008317104a17e4a3e400d8c524c1c6fe813100661e2c40d922923ca1eb4acb879125223804006830b046e029412e8fd103e639042fc840a814f086c19f89fc811b139472c40118632002a002c0a7000a02347c9823100224b141a7c0db306d08c60468f930022029c9628e1f1d0202347c98011014e3d8c96280db000a5a9482081bf207e4f7c03f87ad2b0a1e74aa0903c814f02347c980111df2029c82181a904610406a859464814f4104053834f207202347c980111df200140b38e8106b640f421c81011c2654f481f84f909c217448b14101a08202347c980111df2059c74081691b120d6c81e816b205604a40538005034e175cab9903109c2) (q (ReplayFast.packedGroup 6 0x4f5c39f883b091e107c09d8f3b0c920cfc3bb8fed2ab2431c08d881908165b84204411b8f661f44a1a811a8eef20943e389968563019c03586ff21ca0ac239dd48f0e76247a3b1d069091e418a39dc04d0dcf02dc00646c18796014c028804d0e4e1b9c82f90e320421b044f3861711c6312c92a865913c627148c289da8dcf1b9cb6e89eb0e521b9c39396dd1416275451483cb0d82238c901876d004601b48f6862d0dfe1d8c872873b082236723b1c76d0b811b9e3b687290b821ca4029872707961b0446f8783004601b420892590dce4c6c8708a01243e286a373c02300da1044029872707961b04470885311c6480c3b680510dce18b437f90e50e7636745dd89cf138a271c67584dd120d1cee033801d016209d44a282bc8dcf1b9c2be89f713b6398c4f846e79776273c8f689c48d8347d48e389e68d6f24e4485467b9c064034247900e8c9f11944ee4649ab92262c39b89548c33014c027959d2cc225bc4e981d70e6e2562304c0f109c2175a2cac7892fc916060c096510309155e6f9819703263722251cfa91eea0634858449b85ee600c0024419a3fe1d72174cacf162e0d845fe42ad8d825762155c7232d1908362d88562816b418c83a84fd1e0d02be155872f016a2f240578c3105563e8c5ee85a9041a1c9461a420d88c612941069388815f02bc91e8cbd0c920aae05a8cbd015e48f49f783a905d2602c1e583ef07da092c1558c310da64e4c17593ff17ba10641678d5d03ea08242d78c2b14623e8a155c0b530161af4057923d05d20fb41e58bdd0b5a2f2439b8fa32fb2238c41c80650e6a22d2057c0b50b8602bc6188eff0982128c15585b500023e8c5f7937f0a36439a155c0b517de170c05784c1016a2f746188eff179215dc2c041b58d965f62057c59527de1ac42e183a9036a1b4c9c982eb015e5c5c37c41b58b2a170c05a849b2a1651945e48bdd0b2e2b7418189b9136a1b6c544929f048e0f4c2ab86cd016e17dc41e88390f0e238c15582ad043218643048725186a1cbc2e1950b27de09747d1982f0a4637dc6aa81b5234610d4a62460995121b34c0597d912d63e8c3998c2a8b2b02d49f7849b17922f74251948f1512091c2fb83d3107a1e1c9b190b68aaf17dc1e988352246460a251c4a3016a602c5ee86090a3216646f791c711ca1e14ba3857717dd128e05a8bdd0946155c87544a3894618222abc0b5301616646f78bdd0d924fbc12e85570b2a51c48e390a50bba26d44dc8bc91862238c1f781b7036a1a7402e889b05261b9c2248fa68b2b155c05a980b17ba4fbc3048def094616548514609816a2f222cad48f07dd155e2e1937e86ff052c1bf449b96ee02d66db86a70936602405a83ad0aae2dcc65e874f16ca192491e84a30af616543044649a7de0ea46b485b1083250f48be4609a47a2d9436893ef0d620ea42cb860927260bac9ff82891e325b9c8bd460996ca29d404e80b71c963954a8585b522ca0a0ca3293668b2b2d942318cbd27de08fc349824b049a159c53a8d6925961b3491e85f7016e20d468883828aaf36dc05a83ad16ca1294231849b301202d41d6872f1f4616a43928b75041a53a224dc0b5075a36dc2ab849b11bd155e05a83ad2df62d9224dc7832dc22d9a23bc5ad158d0d2e2cc91f485d34fbc5bb834b04960ea44dd8c391bde0ba47d1918f0b5e5bfc3478d5d2dfa1ca498742e985d2483c6188bdd0b5a092c279973f11c6238441c87f11792019445a86d70e6a0b54a1d8b24869702d45bb92310752602c18189bb15122f742d6834b0b5e3e8cb9f88e32be6054c23b93ff0aad11de2d6847686973574013849a85d34ffc1a582e9256a15fe94085668aaf4f2c0c0447796ee2f245448463016e11da24dc0c112ed106612693930da64ffc20c4499a50a05fa23bce310eee343423b96c688331ac41759715038a0a2205ac55709ee2b4456e93ef016a2b7c3688419247a16c48be87310e5a5794922933888332b242ab8acb15ba4fbc1d486a708c6128c2bd841915b64d3c46b882f1072121405193930bee29b220cc0b50e4a2b7a05acacb0aae2b749f783a90eda1b2405a923d2bfa165453695d1272636dc23080a30d4e128c2bd848528c220aa05acacb0aae13dc5688add0e9e2b0c9f783a907ae16b46db86a70afe21a424f84630b5a1b243b686db127e250441788390c1202d424c849b14da106405995d105d64e4c369957708d2507c051971507da120c0e289a506920d5420181590bc6177c6c3457f95962b749f785571b6e118c35385ad15860f5c2bf8adb285215f456646098fba118c56183d70eda0a4c12380b7263e5b1c1f7964f05562b546868ad705ae51aa2bfc3d70d62529ca478ad714da17d4bd7896a8aaf2b0c56e85572de62b3456583d70b5a471c46f87832dc22b222abc57f159e155c91e8ad915ba13dc56885b51b6e12bc2bd8acb098216062cb90ec8aff155c91e8ad915ba2b344688aca8aaf13dc56885b12bc61cbc3968acb159e10cc4168ad689ef2b2c56e95f91591138e18395f2896b162c47191d8895b054c43f442f88ea32b2213cfb11c7e063c79543db826e034c74f436d9eca067c77d43679d922f2a1b1cfa11c5a24621adc155206a202479c43279f323d9c0c69074863b308456a836116390c5e7d48eb91ee90c4e85a8004850705fca9c81828463) (ReplayFast.packedGroup 6 0x25bc1d585f30d4a25fc18186c923aa118c4bc4023801a008c033806d0bd605acaeb84c480a3545ca6c85732355007e0348067003e0efc9ad932b275d010e021800d00d2019cab2804d009e24f2021c04d009e389c00e800d00a6013ca338517040e4402011c06728d9007601089c302361cbc368800d042e01a4029805100460134027806b00da010c00e85b10e4a3fa40af917d0e620e1c1f482cf05d6029c2f2816b02ce104419793ef1e165b044f840a780d235aa00ec0430e5e1b44006821700ce007c00e802300d611b40b294a122d61cc40538051009a0f9416540438e5e1b4410b801d0046010c39893c5041a11b48b580a78e4a029a021c72f001a085c026804f0e4a07f448d85e5041a1cc48be83e900d601a41c3872d003a008c23695d11366010c6878a152ade44ca021c71104ca27ec0218bba84cb1c444c9897912fe2ad4b9041fd801a178c0fe42618bc636ca0fec04d1725029e3968261014e28a44f58a0b03fa57fa053c72d04ca273c5dd88f9138a029c49086a90f2909963538575054a0ac4132892313be497c436978284cb17d42ba86a70ea61b142d1919304ca1a1c4ae42b18ea6013402789e7140a259c49581190d9a02dc6859192854b0a94491824111f50a9602685a30dce099649292a3125d098650a8a0f120627844e58a5912be249c3a782410d0d085eb6e811b801a019c03684c4814f2eec08c895880430034033806d0985005e09680a6801b008400b89ab1386244c00689bb12f2014c0268217132625fc82f8261094a16bc86b898b023613e42f090ea842f46d44bf400d809a0034029935b26564b9c4a0909d11e226740e98feb1fda123c4bf41fd83fa24c200bc97f0042005a0feca2903ee25a200bc1fd002e085a0fec053009a417a00bc0170e5a01440278731070607f4132872f070a0a944f38ee913bd0a96026804f054a02dc15881191b8d0e16029804f12562494491842102323c5a0fec3e5123e0e0c39689a303fa25fa1c1c73112a9005e4d5838307961cb4392806b00da19ac028804d22ee005a0fec1f703f90e0e1e5838304ca0e14392892e870b0f2c1c18265125a248c396892b00a60134027806b00da1ce431a866b0e5e24942108e47034e3cca132c265197e5aea1c1c383123e0f4c4b743838796019c028804d00d60b2c1328cbf0db2196c34a42b192ba07dc5024021804225fa152c05300a2013433d4261809a0034029804f04c100860108053009a013c006809b034e0986bae8f348137429424790a0808715d44b888ff0cde2572010c053009a00842c2905f00861c944f78729040d010e02680530b0a417cb6e89eb001a013c48989db00861cbc4f7809b0352186411fc57d1e89010e034806d0a8e179a010c97f0042010c11f804d00a61dec82f423fadba28d2021c021009a00340348067004601ac0368043047e27bc05b89350da6523c3b9841b13b108fe3928042842f0134006806900ce014c027806b00da046c0df85b11fba24242478f3503363dea0fec04d001a014c0289019091e406a021c0211386010c035806d0e5a444c4bf806900a6013482f85b1241a046a021c72f0085046e02680531f7200340278e67031e123c79a404380d601b439691130e9e0134006805300a20074011804f08da010c50489df177627ec502871108c61a9c2ba975111ae233cb2791cd047e156419e819b1ddd010e3968053009e010c4e289cf08423cd408c873112b1010e00e802308da1cb4029804f0086278450784211e6a0464398895e80871b4439692a325424a5c4f48a270e061c6443686c512fa533451140218d8200844bf86af2b8a4b9c84e806d0046104c00f8069021a0134006805300a2010c027811b0196123c81d8f35203242f47f5812901e210fc10b879109ca438208dc1fd004601b4209909d218e046c7f641fd809a0034034805300d601b439a8733070a151c3b182a521d5046e02990d7009a0034028806b00da19a487a873b28810086360804d001a0f2c028804f00d601b44bf91c711c6238446f9203110e046c20482b1004228940fe848f1e76406c19f89690e6a19a43248a2883fb014c028804f1a9a5edc4b48735145100863c192550d921d44026800d0796014c028804f00d601b401082610c5a19a439f87350e660a9424784451a7a40646a6821b12ca23a435081fc854b014c028804f21ae3cec80d84f9247109863c186c90ea20134006805300a2013c939862b133e286c2f988010d4226641d481fd21ae3cec80d8495067e0e0c4b382a5125657bc1f086b683fb0134006805300a2010c02780cb091e122c79a90191a9a0e0c09682a503f9008638892030ea20134006805300a201ac03686150cd2192420f873b21ae122c130802124250986026800d291e02dc494402180a60144010806b0cfe07bc527964f04c223aa39dc48f0c2e406a20fc41f27ad192631897b7083f123c87a441b882643046ce44098796471c47088870d9226cc029805108121c44a12862d0c564d7a204c05300a22894a0192d70c5a18ac514411b937652144d186c1023626ca158c6c11365046e35683cb238e237c3c188e1110e238c90186c1009a0034033806b0e221cec204811b05260ac417a862d000a0a7441d44098d92509431682b082374ae41e5841b0d5a52142fc804d001a013c158862d1cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db49dc8b1a85cb1af435f8bde84bf0b94ac4984684871fcc08c85a908421c320eac69d1be25b820e8c571140e5b4a001c0d5091a000a0e7c4e12825070e6b68d59031e35ea052c3d308ce168c0aa93950e121c0c385887081170f5c308401397e2073c0e184cf179611942b8932b0026093c1dd81d1014a1014436808b105e4a0c4ab86b11a0d07460e7932b1956073c0098bcb0386133c2b8808b014b156c0a993368027004c5bc408b880a1c842fc886d10d621bc92a884911b24efc27783191d45004e0e7801303861c842a682430bf60754467808b18aa4cac63d8c61075a1d7a045c1d5119e211c4158013048617f40e181d10bf600dc18181cf04ba1c842fc846504be2fc42678571276a26fc3c384e708fe034418c8449060a1e2c91494e5014a022cadc4305a65628ca121c1d5039e070c4418243277e2fc212fc575075a3a8a121cc5504864cac63d424386060eb477141d5979647342ec8bf0839f2f2c5f884cf0386119435184050ae2073c52b81d30c0a5dac748888b0b0a1464418984d08fd073e0e78a690cda298a0e7c6a303a63a6460d401380262f2a07fc59f0ab9004e5f888930b3e1d4c0e1801317e2133c8c28883111621344df80ff03aa0c440e741d58e4217cc40b41cf861e25b207fc753099e26dc2b886670e421194a4080d1095e11148c28883239a156c445884d137e1e1c20280ff011212941dc85f30a5e216c42e88232452029440b8305039e10a41fc89ed0efd073e8c288830d321aec3df825f2c35004e5f88bcb099e070c39085f30ea6119420285710d4626dc44991850cce5204441888b088a172c8e6884d0ab626fc3c3808901fe073c50c801310c2167cc1541cf838615c426787211126199c2329481093e14642c285e68027034401988270f3a12e40528491091a22741fc82430025070e2fc8ae7129e252c57b8465080a15c458084cf0eae170c3b88585038626dc8c2866729020344441888b0a32111424f91cd109a156c4df87870112597c3d688270f3a4794052821504ba073c0f981d52c4a12e20eac25d042a1b6c16d85e92eca3f5ca3e8fd283872b9c3ab8aef15ee070c4369624838718b457b86a30ae210142329255105e4efc23f93b50446034422381d50116098ca0781c283ab2bdc20286a3105e4ed4232857108fe034424f9255277e1dc42e185f91602252c4a785f311e61b7435c8491160612e492681d5107e2c149148787108e21248e688d52c121d7c13594e48f0f133c2b88405137e04d427347718d462bdc2b8840508ca252c4a785f3111e224c928976b10da21ac437862d04461124417884911b211fc9da89bf093e034409a878b0f92070c47986dd0d722c0c0ea97b11609075635786f68387070c13181d48eaf2b9c57b8afb0cda2bba389d453266e564a343c6bd0cb612d216cc2d9148d163e88591d883f716940fd45218e2a1c5c3898af0878f5c0c1eb83c68a07039cb0385f0847f15b42b88be484631c9411f8b7716ea1e1c279873126b608c4a4c85413072148c1c0906f0d0e43e2118d35b0e622dd43c382310b0a4b9c28196dd174e2e5497c8bac8a0713cc0008b670a3e0e0487c906f235615c4a6c423196ea1e1c39892af07961cb45b8932b09e64b9c9ad87672dba198c1c083a90a0608c4000859f2581140e5208ba5158a46ac55e87ec847f2dd43ab85210a061e1c27987310b1e1e241068b81238a08fa2c7cb870ee21e1a290c5030f0e163c290983909e61cc42d8872d16e21084871843123c250bcc0892c08a4316a43c345038f0e1e542908bab170a1e942d4873116160464281851f17c51e966e18baa8a071c4495288d510a6140c21094e88b1f1c44291858e8f2b2ddc3c3859f254614823c4c119161114863c38ba917622e342cd84f30a411e1e3978b688ee31c442918b650b1f163c94c43378ae6516a100c7150ea240cc19b8a1c83b708040ed476387ae2dd239dc3ef21763ea238cc24d1dad0d261a4832c8ab34e2cb3c85588dcf58dc0c046c587ae3bda360c5a518110d76115835c86a754ac1a9832e8d6f0dc40f2832c8d0f15dca6c467f962a2d9cb298bec8cf73a1c5e5466f931217c2334c0df1889196e2b68465095e4092324d267092a5ff2315c6d32c1e094c35882eb2726576c9ff91e3059d1866348868d228d183624f910b29ce179a006c00d0ee114e600695e8898b0034ac84495801a1832245c00d0a7111b6006908680ab003402a441f801a5cba20dc00d1bcd102600690d2870b003483542e7801a0b9a1c1c00d24c10de6006900285630034c1f42a5801a28aa00cc00d00310a46006917480b3003402c4015801a0052132c00d1b0509860068d68842f00346ae4207801a354a0fec00d1aa105960068d3282b30034629411b801a0a42053c00d02b1028600680a081070034696406d801a47a2035c00d1a4901a6006837880cf003468f4053801a3472027c00d1161013600688ca806300340184043801a020a010c3232ce1007e71d8fac803b1714c1c400d801a0134027801f004200744c58261009a0034010801f00a6013c28b85e512350076010801f001a01340278261009e007c026891b003a25fc2d38021001a1794029804f004743ecab490e2803f008400f89bb008625e42be8984803f054c00e800d0046178c9ad932b25ce007c4a088f1133a) (ReplayFast.packedGroup 6 0x3e7401b90970572027c8488003800603ba04fc057006e14642f580033072027c070c0911d25027e39581208007000c28a90888007015c7ce850f212204e401b90970b9a0384279809f087660ac42d88231336108c84183f5000642342298410800713cc04f850f212210ec02b8f9d0272038401b90970b9a60ac42d88230852108c1fa899b2106218441380d5000612e431b963121310386070803700ae17b2070c057006e17ac02b8037212e062407080fb246e5b0c93d8ae1231e583cbb0409f81ee015c04f80370bd503de21e811d01ee00dc84b850d2112125c71493ff2b3e060a08ec0f7013e015c01b9097211a17bc246850d211103de04f8057006e17ac077c43d00ae49aa070c05702fd027e04f80571f3a00dc84b82b900ae3e7401b9097190e06347b587312389027e02b8f9d006e425c04f90910b9a16b43978c1a813f00dc84b850d2112123424b908d23f238a2048c4e12129017e02b8f9d006e0ae484b4057827e015c9778f6a80af00dc84a909700ae424402f843d1d25017e0a9856309c20fe202dc2192011015e287813f023e317c7b58037212e0094a9b81a31c5100de02d865120a203dc7b580370bc2142cc1695051d2604ccab0908900965444846805f00ae328c6c9405fa0a2086c1128229044203d4804902b21323f840f8908280af19f489a9082806f016c01b80571b26034402f4057806e024402b90888123016c09f93ff2a3e38a401680cb07ed015e02b908300b6194482880f702e63dac7499091212a04ec895805f80be423202bc05b0ca2414407b803702e63dac74980f321224254270805720564f7c3d88865027e017c846919b0196101c714909908ae3b2a02fc5e32889015e749805700be4b8471480912a6d00de848805b006e364c0b990951d26138407b8f6b1d2603cc32890510276027c844804b08761e44112822101ea40ac7f0908315da17e4008409f81ee3dac079805b01c21944828813b027e4ffc20586290f2208541148963213100de3289051212204ec07b8f6b00b604fc04f90890a22102ca8f952b005a03bc7499407211a04743338475210600dc07a8790823b4c0cb60409f81ee3dac019865120a2424409d804b0876027c8f287ad087a04f4749409f81ee3dac044865120a2016c09f8225045210f407a902b2132027c050908c81ef1944828805b18be544c0b384f30a2242447328e93211205a46c9957f1c52425404380c509c203dca229095212242348cd8479081a486207bd0910876012c749803520a239942e185e30c42423407a809fa1065b04813405b9f3a016c04f852d2121027e273951302fd016e7ce80f7023a062c84480f71f3a031c828813709624244205854b260638249ff952b21065b048468d93013e016c476454b83164224258909108163e7407b80c70c5254ac04f44b18316422422780f7282a54120c5cf9d0962544c7b5818b0e0a0d6483f44e781ee54aa258c0f72a56424421d8f9d009603dc063809f023b180c08e8f6a827b4f7c84a411d83164f7483f409f9d2600d47ce90910272027cb608cb501eb414411080f4813f3e7401a8139196a41447ce81390372027c8b040f581ea3f8207bc0f70a16424428890891f3a031c2968e93212210ec7ce813909e6139c84a40c7819a031c2588d9281ef04f407b8737023914b62e99094887b04f42d9440b888a0adc1fbd4072119018e09784f92106426421e8033008e172481583f7081627fc40c88211046377c30a86170c76402435f806287ef011c84c908309f204bc2e4902b0a320fdc21e80330c66208c42d852d2dbe190c3c080cd0a963e72319c5c9205610f40198ddf0c2a185c318863320124ecc35fd4f9018a38a22e4c43d0066033c113878b0f024ecc40d8823081618c46ef454b825e420c9f985c30d7e555a258d3ff1c510ae62e4909481eb414410d82250452402481582b9213100de02593032111005e0968047044200dc0e685e102ce05cc7b58d9301ea0be400b878b201248a411684b085f30344062908d2b0a38a2138c4550a960be4138454b8a96177c84684470872426484485072a9d152e0a785430a96141c3a59089087a4262138cf130a1209c217cc1cd08aa544c28586dd02fe142c8c083e3065909c601b84550dba3e74138804705f205242a38739030e3dac07c83e3021a4144185822105010be622a86dd1f3a09c4381814f05f11c0e74981cd20a22254a0e8d8e84e30354063908d04e238a236ec5e11f990ace36982b30df1181e0b3819f1ed5103624783fbaafe38a21a8c6072fa10ade21d844121120fec84141f1856e07c4828835111f90ade11980f701f2556c15b82b51bfd07c600c909102760d7c22080ef038a100c1198e93065e5b04a5a81f104f217e46c9840d0d7f11f484a440da866103234cc0d5087240bc9ff848f1c5119b609a8035088a6072333cee52811132e1c184ca8c4b34142be8cc88c2331742b98c768bfb17f45f1857d19e117f62b88575198d17ee1ac936c8b9708cc029455d88b217947e6455b8bc65612297c7270e66151a277c5430e52152a0e4c3fb0c3e505caaa86250392570434a44e790be462a248c4e507f3153c5f1422d845a014a1e9d58f2b350ee683e8f090352388a18ccdb51cd90c3e719830f0346067c6e3430f9bb606a475e430598360f7c1eb83dd1506)) (q (ReplayFast.packedGroup 6 0x1c5c18d40c78d463a62062c24d03b5030e2908af2814301ec040806a813f15f42384091828e3dc2031c75320650186a61946e80bf091c1ea978e80b70cec6fa4057952e440201cc0190142179a01bd05521521cf48594035a0e6405487c40338e5e048a008c1491a61000e00880ef0022000c78980331c5203140cd80cd1b2500ceabf93ff002e060a008c0350072466c02b800326d20044844844d0072170ca8c401180ae00e42e180352122000c78980171d2603c40948047087600dc3c8803301d2016c84180352122000c78984f90876005c74980f10252501400886432e2e426202dc45300bd015e01c803500ae422402d919a80bf085407a814b0085016e01a909100063c4c2e1801727fe56146c9845308b65b0403140578072170c02b844d2b09015e01c8035233500e601a9091002e3a4c01c8091006a42440018f13002e3a4c078812922c6040c2228441089210ec15b87a7211a420c84c9089282e1ecc30f90ef066a07248048341067e41fc8288669092a4da201cc0352122000c78980171d2603c4094804709e613e4844803702061eb401c94f700ad00e60018f13002e3a4c0788129006e040c3d888650f5a209c01a909109f24224a5684f300c214c439c80391f3a016c82896df044a086c228902b201245b4061904f055e0cf202dc061042a052c02d9099044e191c81580e727e6112c2f19083211a2bfc84a405b8296000c78980171d2603c4094849508a24234215815901ed00e60d980031e264da40c381911ed641fc01c92ca806f00d4848801701c100d602d805f1f3a031c2e180031e26005c7498129006a011c9b481870322064c7b5907f212e00dcc11908d000a425404f80d51d3e1e3c8f28ce720a221043d684e5029e002c841830b08aa09c486a8fe1213208d49de8e6108f2364a06ac05f1f3a000c78981871ed600dc8468193212e10e421f908909e2420a04fc219044a087c804905122be3f8202fc05b00063c4c2f090972d62067cabf8f6a80b7036402d908d00063c4c00b8e9301e204a402f809f01aa52c40b480f79c52364c2eb909481ab027c02f800325964da204fc0031e263dac04f81871f39017e06c805b211a000c78980171d2603c4094804701aa053407b8f6b03360674714907f241a1bc4162800520a2402476880d7067e1e44081914d086a017c3d640f781aa05a46c9909500063c4c00b8e9301e204a406c805b211a175c1fd40d581b2016c846800326d2000c78980171d263e7406a829301e204a402381030f5a1ea40c887e50f8241fc0dc82bb058a001480482192c8612cc17140d98006005c07b9369023a03640c2411d80063c4c7ce9369030e4acc7b540f7802e3a4c84a84e5210611540a684ee813f053400b828280bf0c2c0018f13002e3a4c0948035008e414444a85cb000a035c11291e52ad6111c84183d32131016e02d801728ce05fa02dd467006f567c019c00326d1005e01b813b006e005c84680e9028a000c789819f2aca425a00bc03700063c4c09e8f6b002e036c0cd8e28802f005c714813d1ed6000c0cd8f12802f016c09e8f6b093e005c01b805f0bc205cc4c38d932106367404480d1087e55145dd9229006e17840b98d93006605140018f13008e044c3c58215241a1bc4021800508ba3fda02fc003027d016e04f9091088a364c068909508f204f47b5952500063c4c0238033025e1e6c3c78f6b006e000c789819b1c52000c7898f6b279600e40ce907e8073606c162805b0009005e01b816700063c4c7b5818d1ed604748418017212211040018f13025e13cc01b80390b86425426e852b013e21746c9922901ed00e609c8f6a802f005c299807b306e00da00bc03702ce3dac08e9083007213cc0018f13008e42540b98d9308fa067c84b85e1058e017c17c9051002e54940968fe10f361e3c2e582250009047601b80031e2604740b38f6b031617840c6c19f212d062e01b811d08aa0514277411d8006047409fd097006e181c789413d82ce00da09dc1671ed504e601b814500063c4c0cd953b1c51047601b81671ed6027c6c9803300063c4c848812f008e066c0ce8e2920fe047409c85e301ee42349e5981b0f360344162800500b61e3a09cc34f006d047621a84450ab6423207bc0890bc64234aa19094819b05a47b5409f82e600da02fc441086e4244283908880af4c0c841403780063c4c7ce8057006e42440018f131f3a04ac02380f9212a174c0b68d93006603340c8936920fe567cc11908d000a111423c83db20a2511c7f08267241100de7ce80031e26015c02f908308aa00dc04f85df211a3e74063814900063c4c095804702da364c2c08033061603dc1f1854720a203d439c872b1dd614bc196909922a6111c804878d0ffa0daa07bc509006d017e7ce80031e26017c01b809f0bbe423484a8473087e00e47ce80c70b86000c789812b008e364c0c080f903224da483f9823000a0f6c8288073288e426413382272231027e07b8be52fee027c3a49050813f3e7404f908d212a03dc5f297f70292000c789812b008e13bc3a2807b08aa113c84c9083211208a401c84730d324da407dd2b30301027e0a4809e81ef05247ce90950baa423404fc45909dd017e0b68057830e3daa01bc0031e263e740c990968007000c02b80370bd6017c04f8be481df031c7ce409f80ae) (q (ReplayFast.packedGroup 6 0x159c29f853d23c216140a992b502be10241c2872b18f203dc043920711ce476a043cc7907de026c5988b8111322a3a016c62d00122ee42ba8be3097e12f4043853f0bbe019c10b802d0ac24bdc119948c810f00245dc857517c61ca425e8431097e127c31687250e721d34034841b01f652745f88be1179a2fa4231842128f63a9479a90dd01e21124a02404d8be617d4634400980120134b6e8e790e8a00b637f96f5304d0026004804d0a7e14f4204802d2d3e1464b6e87291cf21c948a1932d21760fbc6bc808718b206240c78cdf09b2177c395836308e62eec53c8bcb0d9609320c4c53d0bc217942e58019045a085ca5d81ca810f14fc29e840922861ca424c85e50bc2006487285648013013429f853d0812450c02681890a7e14f41c287290e4a021ca9593b12a6200943a2962b21ca05f4abe85e1152e0022043c72b010d05461cd8db2810f013429f853d0812021cb6e838507921c941f8872902a200248eb8a9682a317842e0815f1229021e026853f0a7a1024016969f0e521c941db83ef21761cac9a480870bc205ac1874087922a063c0b784e506310136395804c80e3057c6d9405389c258ea026c0530bce17ac25e804d0ac201c42f384bd0bd60de402796f4809b00b402985e72d5212f425f85eb0e4a0134369872903762a5c13284090e9a5ff420d8d19059e54dc012810d25d9014e026802d2dba014c13d87290b820544393808682a35b74c07841702a20ea499680ae82a3603c3ec86d32dba0544330829107065b042f881b10dde0f24482815f02f90546b6e94bf01f65b041e4815f0ace5bd4872879f009e05f207dc147083e58f410c40878fb21b4c1bd966506fa0fb40fe8265010e17c4a5d957f02ce05ac32040538e9a197c33083830e5201342f8874d0dde014c392866103fa1b4c0d8890501f6042c0a891c502f906c6abb966907d903ee394804d0be212fc3a686ef1f9e014c3928653285e00b4a3e86d305265b7436d890501f63bb40af82c902fa352c21e8ef11b0d03ee1f683c901f63aea026c04d097a12fc10f841b036217ac2c2802d2d521ca4a4e929f050617041f882a92776063c26e81e685535b742be83f1122a09c41548a9b031e137426c8ae5080a34dc5aa82af8ea225ec8a4418f9e2a38ac0c78f9e85532d846748cab1a022ae408c80b72f310a0eb6e827b8b6239e210fc7390e9a194c14b804d0e5250bc25f82652de23f3c0d8802d2d525b7494f8e050e4a17ac2e185c107e23bb463c821f177615f45ff421f843e54ac8e28e851cfe2d1c28e84e109ba0f6c737421f82a2245484d816f0216137405790788363013425e81b100e301c43a641b1809a178c39284bd2dba1ca41bc804f0e4e5bd42188561043e2eec54b949d004501362f8804d035f1d3432f80718cc20e0a026c5f10296013403886ff0dee1ac47cd40878e8e524a026c5f102960134038c7d904c9013639485e70da25b742f885c10a9a2e2435c868f06be1c9c108858503661bfc16b8f9b01ce02fcb34856702a601c40b48167009901c62be8071010e2ae40d78aa2810f021c31295f71769021e0d881af09c62e0a038cb61167206c4539404d98f2170c026807116522cbc0d88a7080e329e40fb8bc2809b403c6c08e7d2022380c06580872b2900b632c803b00e21cac3a681030da600b42f892ff02963e6c9b5884a805b12fc32c80710e9a040c3699259097a104401480bb0e521a3c395804d0e4a17045c48567005a09c60af8c78820700ec11a92592a6a1dcc07584bd1e6252bc20d827b1fc900b6026865900e21d34328803b24b2104401694470206052c18c84e103cf566478d4103807619643a682350fb2010a038c04d24b21c9401d87290a3214fc29e8e8900e2177c016877325fe1ae43698385046636e40818f7f0e565a140298b8904e2079c1b184791a9e359c0c78d7084e32eec266824d962213ec5e541e7acca31e204dc09b1c69014eb6e8e78809b496401d8659008a103c02980710bda013450881e70312160210fc5710afa17f466c8cf7154e326465d8b5280e300ec2f285cb25fd014e2f5874d046a0e0a022ce890822114c2f34009831214f429f87290b8617b40bb821f08120e1400c80e700a65af40b2823302ea0854393803b1ab64f2c218969f008a35cc5dc8d611b1a04cc00484e51b5243b42ca8071085d00266cd90c32172002471f421f8bda14fc37f81bd04c9062629e853f0e5212fc0fe85df0e4a087c1268a970311093629f82652dea15820c4c7290bbe15740c48c5926c90626394855d031205f42ef87290aba490448d82218e564d220c4c1892dba177c29f84bf04ca1ca429e81fd043e5bd42ae849f0a32246c94f80bd0e4e1b4c1598029004a54d47da810d065239e480b8836843f1574b6e83850de61bb43cc8905043e05f40c4891a843f05bc62c926527fa0f2210cd6f50acd07c636994bf2bca099206bc0d7019e368a0edc3532b4107268fd8809271d070638888e111be221c3c1934f094d06760b38566831b0bdc0e0418b87924fbc0014159805254da09fcb1902322fca09ec6631f9504eea3e96a90dfd04e61a6832e823b53c4865843721b9043e417928a820707b4947802f0822496207bccc9173229945a282a9153d03d679b93be81df1d54a4a40e19d6e2fea06cc3cf06b503560878b7a819b) (ReplayFast.packedGroup 6 0x1ab43698659020654d404386f68503350490b427d842e009c128910f2df909ee2bb84cf10ea4a52138c8d511c24c32126c01b0e9908de6548ab68467168c2d28bde844f4bc461b41ad835a06ac6e742238dae47ca10fcde503523b1a10cc689284d084685581a91c61082e9ff82ca8093093c02483a483e333b40cf8f6083635ea48808c4f21a1061e8d5849317a101260b48048827b554c5f1412fa362168c8d54049a3ae423c0c38049025e04f464d8535152d051e15f9100827b39e4880412f830e093c09e8147073e0e947cb81b102be059c0f886f1193644047a490f31b5a43ec7598e5b025e18220f8c13d0bcd079e2d28bbc83634ca414381b1028f093cb7c813d262e051c96a8153030e423c0af85e9200a306c60a8c19057e46246014147828e4cdc0d7c167065d051e14381cd211e4ca40a38acd15aa2b749fb8ac8828f4ca4143824f2df20124a4483cb027a061c0e6908f2cd239e40d781e70e4e0e940b38ea7028e1b841de8c4683cf39e490e97231ae630942d28c04835f30e46188c0d17de551c5e4413d809204f43a68287049e012409e81af03e203a40c38e4502960e7c1d28043007e1134229815f02ce1c9c54b81e71896008c9768cae83e303a4127874d1c8a052c1cf8043007e508a0f3c72b0eb1072e2be857517c506be12796f9035d06c62168184835f17ac260413d849e5be42608287049e5be409e85ea831339e4713413d88b608dc26540d38e5248ea024c1870312093c1cf83a5009206bc19783cb051a1a5c14381cd2df2423c994800501a6059c1c58fc90362072c61b980d0aa61cd409e41cb9f92467c2d2815f18163dcc60241b198665f7436040d380060894185838b04ba034c3f081370616093c1cf83cb0362467c61b89bd138260346128e17227a1cdca818525180106c646f87830362308c5e08c210e225d44b348c048363238c92a830b1ee626c461a89ad050218fcaf341af8312093cb7c9329035e1cd43318ddd20ed06be0c48049065e093c1d2936d02ce37ea024c2872652093c0c396f9051a012465282370cc65924a2a955f0e66063c2f381be82675f7455840498362061c12796f9211e00140018189050e4ca48bd8ed1074a073412e813302be01246ee8733238a2a5c7598f4920ea362c8104049a0ee06bc0244133866a1cd409941b1830e093cb7c908f000a062499483a5073e059c0e581b11bba1ccc39a825d02be5d0454b829322023f2483a8dd9193d072eb24963c8363059c8828fcb0bf6064c7a541339bba001483b8daf1d6a06bc067813328221fdc1b4404995b63fe400290771b5e408c75a980d2a2e0c748e580cf009204cca0886bd0e221804336913c835f000c18a8eb4831f17ac91d4189849e5be41cf8e45069a554499e83870bd6330c8029838830f093c1d2815f2df21c94994872d0cc6423c6ee933e828f45443de412186da413207dcf451f8e24f40c89823215d03de5dd85a91891014e02996d48193004c636403b9b3a2ee2016c1af00371ca400d814b037a0994392872b0e4e4f34016837b03fa1bfc87285e701921702016c01b029606f4132802d00121ca439c980f112e212c9e686ff2dea1c9c01d85e308625aa42b08a97219a437c7a08eaf21ee405ca9340c981ee159c9e58211019605a406440cb869a0fc2064c009028e006c0a5823903fa52ec0278435005a032412e81f10e56603c185962918f23a5471890a3215a404c8538d95026a032c10e8fda8193013c7cd95a305a9006e3a385f1097e12f401680c90472006c07d8009127903ee2f8959f04f903262f884bf097a01a401687290192567ca4e80092dea062439c85c31cbe3ac40908fbf1f223f1476e822701e2490c7d7813b01f61ab467f82b329b9048600490f900121ce42e18f8529b604840c38f4282433b6411380d301f6433a064c02d0be212fc25e80690312048406441898e721c9c14b41218be212fc25e80690e525272064c009220600240648227044608747ea87591ff5032600481471cbe17c439487390b861b6c064888501f60484a4f86150c96112422190c8828f011c9744121910a397c39c85c31f663c8487c96d5243503ee36d954902763ecc2fc947f0c99032672f8fbf1b7e3e446fc8449019255e490d8fb72a922442016c0090e52051c01685f1097e12f420d806902420434b1e8025126e1f6405e402d828e1f6413281752dba059c394872501f6179c872802c81f7059c392872b264a051c13280090e5212f42f181fd083603ec54b94cb27de424a050c6b1051d00b62b385c080131c9c01680092dba2fba04dc79f02f9021e25e8fcf081214fc3a6402d8e5200245dc8725005a021c24f8bf1179a2f845f484630b4e082a043c0870cbe19841c187450be1021e395802d00122ee42ba8be30e4a439437f809b0e9a159c29f853d02be1024043409b8dfe1cac0168009177215d45f1872501ee021cb3496652329021e1f58c79216500b639580870c5a00b48728009177215d45f1872901ee026c218912d0142159c0b48d9c81ef1bfc11c94bb21ca1b4c177806b0706603c2b3839d02ba05ac0b392152c05026e316802d0dfe021c1af82d721ca00245dc857517c61c942b3857517c6057c965827107e6026c63f8b31170257dc54740878c5a00b437f82d721ca00245dc857517c61c94394874d0ac2)))) (q (q (ReplayFast.packedGroup 6 0x91418181552b710c4600f92e726b6004c67c801f26b61c7c2f984cf0ea61694447976b10d621bc393872b109223944509253137e25ac1888ad68027004c612431b82aa16941ca88090ab1063e35786ce82f35c0c0c78804803f33e4995817926b6007c9738319981e30145688b6b14963024b818805031e2ef20e7c6bd232d05e6aeb935b003e4cac1df8c0f15a22f445b58a4b0b5a199200fd6dd003d03962f685e71d9a43940a68038803f007c631816b0ecd007e631831925ce4cac95885af1d0e007c0bc96a901ca0c920bcc5f12d3e24740b88766803f4b9c18c92b10b5e3a1c18d92e706324cac0bc92b10b5e3a1c18e93b12d52567c07285df1cbe170c9a681b9127a070c3e0847d0f52007c75081cf1e590c6e2f8969f06361d9a18ec07f00ee262420b8d2b063705c46ce417982f2158c0b7876682f34d6c8c092e70b5e3a1c18d963d0ece159c0bc831d24f636ca18ec3fd1b390c6e0a4866e86334d6c973932b19f22fc45e5831929222b7c5bc8a57184a300420284cd1d150c663b3815317964cac9ad8cf917e20ea418c8adf16f2295c1818605048a5c4a18cd2e718490c5eb6c84172b4604ea18ac2f729c60012187c23927c10c261df8b7485f34ec4177d52b02f90b8e44387eb2b9241b406642d996ea2c8c73d8c2885ab08f4aa842c7811248aa161c73701190ade43b93a0854b4f1c7d5408d811a16bcb30918f0e5e524493d82a5056e17941f6894c811b1ca42d782c3011a17a491b8562811b16bc046856285870b0c397966107d9036e06d957f276d0b0e16182c72cc2494a163c72f30190b0e161918f292255fc0b382c702d616bc349868b065e0ee43b2839f015d0b1e99e8381046a4562161c5af0bd90ade2d795e30e66145c66d85e6856b1bac5e642a5811a48dc2f5429181c20012145c3030e2e22e2141c23114e903fe18383cf09a21a0407f84d12e3d09be5f08bcf10ce2fca134cad7271a2b6212cc3b702ce5f3a06ac0d520b23c0c27a8efc8347067c0d18dce84af0b645f542198d221a24145828c83f30f0417a41c7af4e15ac38a858b099e2874985835f065e211cb2b41c58c7a1af438b94c103a6220c3068600831f1f5c92a85f3048a0eac88f93a124f209bc36f846f292d05ee39b835282b710142678e8a829753fc2b440d395165d7c53d406b8d56445a00ec01d00d6056a039c0430522373200ec01d23e201ac00a86ff01a60cbc0a780732b69034e0a495b50292151c28485ec80d7005400e86ff0e8a1ca400a85f103f1007611c817b003a052c00a810b031e01ac13286590ca651f4177872b07e20e7c0e3832d288601cc069406b831e052c394815f0472529400a94bb0e560e7c1f882ef00d627e415f85b6831f1c940a5c15b002a052c0c785090b8e60e20c7c14b0a82056a0a5c15b002a17b42848239031e0e7c3bd814a831f14249b7949a82f70e94a4d80e30301056e00a80e98be203a200ec333003a0e941298db902f503a6944983880fb0d343a49550803b0ccc0ad8ffd030900560e2801d00fa00540c780e903b60862074c0e928ca4554824421980fa007400a81c5031e4cb454b94a5097a0e0c15a83a1074a39e41618f4e838b01f400e814ba65a1702018d27b01be474c05f401d803a057c10c401d838a1cc4396807d054a005410c825701f209a400e877b293e0e7ca59869304b2052cbfe803108025aa47e8828284d358a43bd801d8bd6007212bd1cf04322b8403e87312b420714aeb801504ae58a43bd85eb056d095e1528731065e588c0e28d2a843301f439895a1038a473c1d083a50ef6186448d41c58e621b4415297cf02ce042c1d2946502961a3432497fd04ae37341c1415783de4f8203ec72f0e6e01f40ab839f0c560fc203ec07d054a1cdc0e28219065a4f84823823d2de9086639b81c502ae0e9403e959f073e0fc45c483a5054a00547988afd059e08e40af81fd28ca584cc1c41c582ae52bc1d2839f054a2e241f886952b3e086411581c527c1055e0a5873704a60fc40ab425788b61be20abc07d0e6e0e8491282530c32095c12c824f0d260b1c0fe958702be055c0189439008603a464d85bd0c1e337c6ab8dc504d228da163c3a1058e0ad60b382b522b50b1e1d0807d0e6e4894129861910390ad611a832e829703ac11c949a80fb01f41298619056a41240a5814110390ad603e82530e6e0fc203ec73700fa0fc41cf407d874a01f4152960f27c2071408586d3065e052cacf82cf295e0bac3cf8184838b583c1cf82b5038a454cb36862b03dd0a9615282b386fa4122152c2a50cc200541bd874c854b1ca439281fd002a519491d41f98e4a48ea00ac1f9065e1d240fc832f029e0ccc11a801483f3052415282b3002a052415281f92ffa0ae611e8dcc83f3052415282b308b207e4397854683f30ae41d28ae1073e07e40b38149054a0acc22c83f10e6e375c2a442b98456052415286d304a6583c8e782cf2b3e4c92115c22f04560cb2152c23905490ace3958749065a1d643a2872505665ff41d28b8907e2567c16742b7857e389a159d629073e4b343a48745065a0accbfe423984722602159c0eb29150ac61b8837300850aa69b582b126650a3e13286fe845338bc18b4063899e162c2b5930b1182211c38a97a709aa2874908806309d608a4181830928a10a0e32e93e08207) (ReplayFast.packedGroup 6 0xdba037c1c90e4a004e00f801325ce0a84b6e806f061230545df8179182101be00981c904fe4b9c03795e3082a09b40e993790ed109b613f856300dd074e2cc96dd02e2074c6b987290c4d074e00f84c080df004c0e985a500de1af415092e7078e33e45b782d916cd074e03786db25ce004c00f932b0616300c5de83190b32074c47191c31dee2c64b538a8083a74b9c602932b302a49549df8be280df0a849738013003e072403781d3180626444c68c09180a166447a872716d609b460341d385424b9c00985a52dba307c5e281d32ed62faa150d2e700264cac1508a4b056e4cac5278a47003e4cac526859924b6290a150c01f00264cac526859925ce293c13f8cf92dba28fc52883d70d8a0ab461d88e3105e0a840a992ad0d0a290c52384af0aee4c42150d32b149e007c52696e3148e290c2609065126507ce90388e713922f4a009c01f03920c2c60d82a1181e275c5f880132dba07cc61942a1803e4cac52b8cf916f20eac12283030eaa5b746198c1b04fe158c0a98397100a2f7c4a482a109820b945e58d3f20ad0c2600f967685b3074cbb58b62856f5b74528427f84fe1ca40e442ad8d7a4cac037801f1006481c47391490d8a26545268c1105b20ada13fc01f0b7d07ce00f8c1b1796303c447886d0cb61aecaee41c980de0ab413f932b00de294c00f8c170392302cade8bec83931c842f9806f04fe0c240f981c9003e305c2da8bfd142e2fb2184c1f300de1cc459142d983a61a94390824507560c0c402880324aa1f5c3f5911f24f25eb446d83210886089461e41f383e60b640378b230e6a30a213fc06f04fd0b660378c37039216149958a5307ba449c46f91232e0609fe67c8b7483e701bc61b81c90b0a4cac5298cf916ea1d8c77a97028393007c0378c1704fe30dc2cc81c92ae24cac529830b25ce30840f994aa84ff1cb400f81c904fe55c4995830b05b25b743358f0085b3007c0e493412ae24cac0378a53182e0c2c61081f303a61cbc5fe93470b263fba0e4c06f003e305c0e48bc70aee2fb2156d2e7184107260378bed25ce01bc5e381c919f22dd4af1932b14a6308420a8605080a220c8668faf22720664a3b41c980de007c6058311062e07241848b7517da305c2c6932b178e599c436886f113623941568c3703f625d48fa82d9044d0ab600f8c17239e575c54390b5055a30ba184c1c9003e01bc60b858d2656294c1d590928393007c0378c172656294c1d48309060609140e4846717b50c5e00f806f062e305a188c01f00de305c6058311062f15ac5f64311803e01bc60b858d1f8501be39c801f00de60e213fc01f2f2d071600f914b04fe439a037c1c50e5e4b9c1888317063a15dc5e08bbb00de2eda18ecbcd17c201bc5f34317862207140008739200d0c460e287392dba33e43988bae84135f7460441c599f24cac0e28a5716f20eac181824517e23d1c60781c517e20c444a48208862307140a98b790606295c12283ab072e200c402925525ce30943f4911f09b62732104c01f038a2fc4bd38b792f92295c18b83cb2176159c1888bcb08c21a4c347846b10f61aacb018bdf041232dc6164317803e2fc4bd38a5728ee201c3c28311979615dc88e8bde838b33e499581c5224a290c18884b71489071618e8cf926560c5c1b0831124224b9c5838b6f0c62071218ec59919f20c74460910b224e0f5c18b431d99f24cac00f8e9b06210c5e2cc88c122164d548fa81c5160d0c465b39125148d071639a8b7082b71d4c07f401f803e1cc40ad96dd038a33e45d7430d829256b2139c17502ee0746029803a838b1d9c1df801f02b64b9c9ad94990e5a1cc41868cb9003e056c9ad873107024b9c36d872d0cc607440e2827305d246c4188910321fa22442b8851f18e10c460ad86db25ce3772139c6db0cc641dc839857104e50c361c086db0cc65364660907683a31cbc00f41c5803e1cbc000415b8e4a007a064cc8d18fa2e0c26a8b32812f1c943988b4e803f1d9c1888097061a4cac0e8815b01924d6c00f92e707520efc0bb95cf1b3a0c245618a3f16de2dccb4f81c486231d9c186932b02b64b9c2f8969f1b3a4fb40e8801f07520efc0b895cf1c1a15c45b34097861a4cac0ad80c925ce1abcaeb83171b3a05c49f681770be217b404b93530a163782186c1d1003e0c3435795d70ed60ea4ae78b62861b0c3499581d101924d6c9738bc71592290c5e081c517890c360ad83110bda074474385370a662ee42c2851926564b9c9ad80c90186007c5e38ac914862f04bfd8bb7061a1a942f991b7121a2f1453c862d0d5e14e417686fe8623178400f81d10b4a440406492e717722f1cb4f8bc12d9243445e284e52bae05d4759418fa0ea3d9c2a79072812f1abc0c7962b01c6025c36982f483a34d6c00f92e70025056e67c932b26b6007c9738013093e007c973815b16ce2dbc5b181d116c9056e18e831126b6007c9738bcd17aa2edc0ad8aca863b2914188c01f25ce0c44527849f148e0744521431186220c749ad92e715a90c7612286c9003e119c3a985f30d4a228c47189c88623007c1eb86c90b4212aa029c0532daa3c9c86540c9a5ce007c9ad831101922b245e0932b19f2189c5218b630a6a0f5c4e84311a6b6007c9738013062233e45b397d52b9d0c46973801f26b60c4456a932b0ece33e452783a916de)) (q (ReplayFast.packedGroup 6 0xe1e0098c9c86fb004c8bf437b8026308a1bcc01313690dce0098a5486db004c5e4436b802626e21b4c01316490d8e0098b5286c3004c5a4435f80262a221aec013171d0d6e0098c8e869f004c63b43418026329a19fc01317610cf60098cf48677004c66c4329802630aa190c01316b90c760098d088633004c5bb431780262f72189c01319c10c460098c38861f004c63d4309802630c216cc01307910ab60098adc8557004c63942a180262cb2148c01319a10a060098b4284ff004c5f7427b8026331a0d2c0131905066625185cf033206947ae426d85923b6a134c0131831098e0098c0c8457004c61a4207914a4b2c6ea40efa7ce0c0c1d684cd0e46072411580ef040d08ae33b86831e99081e3a78675072e19c48a041c986061d3c47088df11721e0c90040ef81de603410393e7075a135407781c902a608ac2668f4d0cf2436c2c2856284571a9c5bf91a91651072607793e706060eb43a784cd0e4608ac3388673117223543ae8573039108ae07793e706060eb4266945f1e9a233c341913907220724b66980c81df081c26a851f01de60e49f38303075a1334279826328be3d3411588cf0d06350c89c9351072217849a4815307960dba131c01327ce13cc39184cd01de60e4103851f09aa098c1d683030e9e19c445c88b711aa230c3ae80512c15098e18183ad0b6208ac33983cb047f443c3be422b8e5a0c0c1d6945f1e9a233c34185f51a8644e41c88001079645f45ab420781de60e49f38303075a13343918207045616c4396823f1e9a17d49d5423f8d3619cc97e8c2e84570eb41158b510ae64e5c46791cd2d122cda115cc0b06060eb43a787230ae6284c9cb968b083216142cd88d507961df415586d4840f4f9c18183ad099a1c8c1038b5f198a1c3a103d3e71e4a6032077d3e7075a133439184f30b86146c2bc93f50a822354103822b1a8203ba115c3ad27ea23643c28b2b24ba2cda103d3e70af20eb49fa88d5099a1d3c27985c30a82146c140419d8e6e02041b8832f065a54ac0f4835d0e6a10c4a188261047208ac03c932d07de081c0ce86930d1e59ca103d4310102081c2b380a7082e1002113d29f279617c2100d59f2afe17c20ffc15f041907ae187828683a7004c7ab41c780263ca461c418b8026062a0c6c0131a062d645b8410f80264c3a06cc01317fd01be231847680c71b4c20481fe80bb004c9bf401f831a004e037935b021e01740e98013003e2f945f18cf916ce2f845dc873701b22c5202ec05d26b6004c0378ad080bb017439581c700c6017400f9839077e5a9c037873115be34bc13141c780c60174134801f03d65fdc4ba801f2fee1db403783bf2d4e0f7c11381c714d907ae395805c80c701740f5823f04021cac00f806f1586018c56d4201847e0804156423f83d6080402e801f047e2de41e281c70e562dd211fc1eb040209a4355801f047e11942c691fb10da20bc44d8c67003e08fc2328d2f186612bc92d847f184a100c96f862d27462f7a131d32b003e09fc0e3849a83d7080400f8269047e004c0f5425185ee0a42100c73100bb4d6c02e40c796962e8a02ec06f00ba094413489750402031c56a96dd0d0e213c56040c795b6133c94a886b109221b4901882f0b161db400f823f0e3e496c20280c72cba098c2ff8727128d08062c58975003e5e9c100925104f62afa128c1d300de2b3c39782ac80bb017400f8269047e0f14aeb8c1522962f4c60885a304a109a6037935b15910946447886d105e1014a00976a83a7007c0e998390026007c0e98c0300ba2efc23283c52bae305411f87252eae306a0e9c01300de4d6c5688587159a15ac28d84f31592229c928886b15aa1acc0e9905315b5074e0378ac92dba1c9415041c58096011c282410fa65628ea02ec01f00de2b4a009c01f03a6004c5e596dd18661a741728bdf055a4194128932b19f25bdc52b8b79184a2fc43aa82450aee3392009c26904a2004c99583c500ba2914521905b2ebe238c0878a4680bb074c13495c50d16159c0a98cf92dba017433d8b63178a1cdc12282e511762c4202ec2692dee33e4128801300ba2d945b7975f11c6043c5b3405d84d2571434b96f7003e5b7483281d304a225240e280130e4e09b45ec8bd717aa18bc02e426d848a1d44364975f08c6238cadf90570be63072134c1c500de004c5658ac908c61c9c9958cf915ae28ecadf8ac284a3074c0e2801f0026306c00f8bd30b5a2efc0378ad32dba0f0c8328c151e1a5e24471889b28ea5bdc39394f483a71c940e2c06f003e074cc1c81c50d5e1cbcae292e7159e2b2c5648acd10f22b520e2c01f3072074c037906509824d6c56d8ac9159a2b642bb801f2f4e01bcb4e81c515a9074e037801f26b62b4c5658adb15920ab425b8acc802733e40e987252dba1d9c1e280130b6a33e40378ac315b60f3c55d873504d1074e009801f0b7e1cdca7940138026575c00983cb19f2074ca7990bb042e1da4013820504a21a24b0141d3803e0f2c39298390e5a33e4260932b2bc6158c397854108664014ab8957f2eca37449a3873103a6165c72840138ac20efc347801307961df4a7940138e620efc00983c504d90adec028c0084db09b4156c06f15bd0a8600f8ad315be2b3c7dd8acc84ff0bdc189426d87ae2b0a0e9cb6514f60f3458941c98942303a0bcc81d2596) (q (ReplayFast.packedGroup 6 0xe02096c0bb0e621c9439786d904a6471409282d12afe4acc99790551e0e06447cc41258e5e1cc48e291cf256a05ac40e40cda0aa38840d38f0681771cc439793c5031201de11493cd1bfd00ce019809d0e621cb458d8c1300ee0f94541812d17a501de396803318261cc458d8725182e01dc38893a9149a02ec1d483b7192a333456988d528d2221c608965b05c61ab460a40bb8e5a00cc60987311636027439791cf073e4d740668a8280ef09a4019c0330e6202ec02d809d0e4a01dc3988a3d013a1cc43978593024a0ea48e790fb0ef642a41d0935d1e7e06440d38fc12962394a092c7310e5a1c943978003076e2c8c1b48b1f157644a446b88d524aa221cb74873f163a18b431a8b212aea5c048a9912d203902ee02d8033013a4ea43bd80bb0b2643ea05dc09d0e621c9403bc5231645016e392872f0a8100761db801c806700cc392872f00b615ec2bc8bb880b71504803403382ae1dec398872f00b607640198125238a01dc01293c5017608a202dc1ed02ae1dec04e87310e5a1c9402d9153145e0fec08c8f0683db055c3bd87310e4a0e04b1191552c520edc8e7801d003d055e04e87250e5e07b40ab8523045507b62c9809c82af150487d40cd8426470204ec0cd2d36055c397809d07ca4ea4524409d8e5e29fc397873103da1dec3bc872d02ae292411686b1013a45ac883824104ce1184128824284cf382c80c9021092e2f3a128c25120be11b45fc80b71c92185c72e4251991207dc59942438e621cb439780052e6e2eec3168243053e0a7414a8d151a2609441b081f706250946353879323322c5c8008bf88487348c70590192042348414c82a3092e0d6c64486a7113d0906b78914f2de908b639787250e5a1cc40ab81ed0ef6292411680d9162e2fe45fe8bfb0e221a6c000863925c617ac16b82e9076a0122116c72f14fd07b60ab87310e5e07b40c4822d14724c2452e422d8e621c94397962907020ba482a41ed94fe0f6458b4189821e4b2c1d3415782ae0334398872d0e4a1cbc5fa8b1717f22ff453f824107b21f6c5fd86d103120edc00e8015037a06ec12c84c524161c4c933418997fa2c5c1748acf060214a40c492050c5a0b5ca998bf682af473c1d483e5019a1cbc5fa80d90d524abc2c285b117e62f3c4448be0819b1cc439687250e5e055c58b8bf917fa1c440f68a49045a29fc8e783a9192a23543f58887076e0ba456794692cb61d040668bf729522fea116c1570e5e07b4524872517fa1c443968bf90e622c5c1498251045a0ea464a88d711aa480caea8bf70d5a0b8c1db8ace845b1cbc39281ed02ae0a4c1288a490b861cc4001822d07621a3456783a504b20072116c6d11492000c1d88acf002a0074bb886fc83db055c397872517fa1cb45fc8731162e093c1168a7f03ee07b45fd86b107764c5c3bd916f2042165c5e7422d87ca4ea20f6c6350d365814a6381f72406269c46485d10e7d055e39780d8828b1b4c35882eb291e09b4ac0412d83ee1b1c121410da66e58a41db839d003903463949246802f005c79e8f2f1e81005e00b90f709fa436200bcf2f2675004600881bd227d00460b996a50022059c0ba8145002e1c9400485e10ac617942e1810d156243cc6d68f8708f203443a29525220a1e8422394d2821b00242f085630bca043409683ef266e1d1417b8a971dc104b61d090bb237d04362b180670a7a043411c82e70e564c940c5410d952e1d147704017ad4a178400881670ac605d4033853d0bca05140ab80170e4a44040868ab0802f5a942f280110a7a05d400c85cb045a0594a9580171b563d1487891031fe6407c83980d1025a111c1358e7082af0994147872529760e1411c8409074a0f1c1f790bb20f504363a28f52802305cc0ba81672d4a07b408680110bca05149a9854708ba055c6ce87310fc5055ea29920b266e1cc4346860b02ad07b600896a50bca17840b3952b1b3a2eec5dc8bcb06da16acb668f871e922ef40cd93b71cb504360ba81672d4a17942f08145002e0fcc086801100564d4c2a3845d03da0f1c133839500021cc4a5c80a1175d0e5620394cf1b3a3e1c6db839484cf117401580112976092ca1094b9050d07b622e9353005658041d281ed2976526c20c800104cd10660028a9721e64414370826687e751cc10b43c99e0a0da2157d32d015d099e1438d9d04ce296a087c2532631031e18585b10b0a02340878c790792031c15780ef161e4f0408c88590fea34ea157c3c901de2eca087c5b107e60234157808d0b6231e42c2810f224e238446f88870f06058cb708bbb29da582a157cc79055e10ac08742af8ea2161453a8b0d173e29dc9cc83010232133447084fb055e34e468d936d083110ae39195d2885311740a78042884f155c2134423842e077ca0f833312e6159220fc0270056333a20cc4e109be134c68b88b881c316ac07041898d8e57d2009c0130311014600980508363004c0d841478026051a206c01310a9102e0098610880f004cc0540af802602ba200c01309ed0fee009951687f3004c7a843f7802656c21fac0131bdd0f8e009952c87b7004c65943d58026461a1e9c0130f950f3600984868793004c66943c780264fba1e2c01324790f0e0099114877f004c45a43bd802639e21dcc01319f90eae0098a5e872b004c5be42bf80260afa1c8c01324d1) (ReplayFast.packedGroup 6 0x1bfc1d480830d2e1ad4061971521760fbc859829b1559030e09283cb02b217942f084131b3a1bfc08880c318ea0aac8dd8c6e824b0b349e540f780f2020407b80068237001c1e08735070103de344869102ee020a070c3c10711006600381bf0bca00643a5823d21aa0b5408d84290432319439a825a801b00340df80510e5e004407082350e4a0ccc55740e1837e06f41c180670e626042006c00d0e4a0204397814d0a8d00360df8007037a0e0c1e0806729a9001e0df8007046a0b440038235037e17840a6826d07124cf419183830a661154092800d2c1e3e6c8f8800504ae0384510400d837e001c11a814d07120c8c13681bd001a0494001838308aa14cc6be933d0bc217940e980f7025205a4510819f031e0d4c0f6419f9cd6067c1a98e68831f13947bc8353033e35fa094d1f108aa36745b181291dc20a8c1554129977616ac0e340f7aa4608d41c181bd06460bfc7cd9701052656a48b881831b3a0d4c9598bbb025216ac07b4125800e08d4027c7312679001e0df85e5000e14cc092804f037a0e0c158823d0dfe07e4028818b2cc23aa4129818e83f31cbc0c5966107c2063e12b801f09365afc18a4125837e14cc02785350bca0534046962305aa0e0414c80d70e5e063c1f640d780a20494a798ebf215e2cfc206857319e5001e0fc8007029a0a7a003c1f904fa0a740fc81bf279a053429e81bd1a3217943a5804f0e7209f400885e100464df41f882170e4e0a5c06b80068223402c7ac8ee11ea6124467640d787e20a4c9ff8a9723c204a2003c383042a0a4c9e685e50dfe17840d98005152e035c882823f000e3d247708ff5088e044214ec72507d907e6171801104fa053414e83e103f24d4c1c441f983f206fa14ec1bf037a004413e87310bc217941f7818b2bda455c158821708aa0a9a0fcc33322ae06f40fc427d829a0a94171829d1f3647ac073816508aa06fc02880110bc217948ab827d054f367454b8a2117710a760df8051054a17842f2829d00f208f411783710dfe00140c58ea90d1a1a4412988cd01c20a9c7708a84853b06fc14e91f107050a760df8051054a0b8c008814d07120ccc2f085e503660b9c03d845d08aa05dc0fc95ed042e2a5c14e42e7870606fa171c1bf06ee0b4629e8382854b05343a4829fb022151a14ecee103610386070849a85331bfc14782d484af095c002428d9d9e4aac105828d2b4a009ca9b4111964204443f3421d978a0db43ea8bca83373da4787819b1c4907e6158837103f20f0422c845523e20a7a0dfc14d053206fa094d0211cb63d247599105189643cc871821d0252109214cc299053a1d24b1142a3875e294214fc0051b3a26ba14ec37526810a66b52874929ad0a560048265049a1784849427b9ade567c6a54141828208bcab3426d846a3db2135c69319b9099e0b5800284a30024880416182c2474a121d0db04830ea4996401b8e96006a11fd7a90bbe17847de40c9848a0322116c38f071a263a108c2111e39087e27090a884271dd4b6d91a1177107d61db800283db3d14880819f1f0907660af93848347298453584ed14cd063e12c938482af00540ab418d85e648820c4d6e12ea22f8a0b1c6ff06a21bf209fc40115a104bebb180bc81ff05cc0bb832e81ab3d3c0d1821e819b0fe41ef93b906bd03261e897d3232102ee0b188df224d02a623297ea813b16642ee409787ca014604e80512b0202ec95785b10db21c94398872d0e5e0f3415a8cb927562e841de8cd70939014604e80bb0e624abc2d885850e4a1cb43978051012e000410080a907a602d406483db04f618d414840c9831a032419f90e906b903260aa8f751f020f3c28f8320816b0fdc5f140a9872202d45f186e301522cd426680c9019a2d446778307054903365f190e9169903265b890e9175102d634d80b501922e5c64b8b8c81932dc434d863517224c7464b80c8816b05547ba8f85079e15cc59e8b411662532459d4097872230bc590840d1996025c05a84d501fe32c205acb7117162e749688b94813b1cbc3988051114a4b2c9e5836e80ef1cc459040518e5e01dc8e2923f025a0274392816b02ce5f3c0288381019902762d8823e80673f1cbb490ae80471cbc398803301761dec1f280230bd64d242f68e4f1351008e09f80bb0e621cbc9e6877b00660274396872503fe02d425e85e50862008c06a83b7002903561c0812f01a902d605d87310e5e4f341f2877b006602743968725031252c412c83810bce478482f91b10169062601981bd03fe04fc05d83e50ef61cc439687250e5e4cdc0ab920b0702179c9e591e1030e417c8d8818e82af499c17d94ba802f179c00b84bd086104fe05d83e5027e52c4398872f279a1dec019809d0e4a07fc12c838102ae062483a81a91c41062602891ab0b3e44020abc3811e0e01447a2413f806607fc05d87310e5e4f341f2877b0066027439681890002055c09f859f1f0e008c0cd8e5b2856179a0c4cb210232055e7a4859f266e0c52096d2cf0451049612c9380817702ec019809d0e5a1c94397812d0db2094c8ee85b1024a0b3416881f52b3e4acc10080790002378c6138bd92bfe3022096c12d017600cc39887250e5e4714965881d02ae16c491f825900a1055e39780bb0e624714965881d02d64d12096c0bb0e621c94397812d238a4b2c40e80cd04b2))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc8d8433f8e5e06aa191c1ab0e5e06ac0288ccd07f601d417493470b2646c494c94ea81df53641fd93e701de53b20d5c33f06465364c0691b107f62c8c1ee8075035616b460b857926f61a9ca7541ab95b60fec04682e9099a46a40d588df0f0644a45ba966914a50cfe191980d29b20fec8d8833f2fee023417491a911be1e0cb7094ea867f60348d883fb1d1e15e43ef82af87520aba191d80d29b20fec8d58e43262501deba6807682831b6c0a0416182c201da14ac29500ed094612880768037006c03b415782ae01da0b1c16300ed007600e8076831b063403b410d821a01da0a2c14500ed005e00b8076803f1b6c00f406380c601da190cb5b00ed039607280768013002403b4015802a01da18ad44d00ed00b601680768297052c03b428f851e01da126c24d00ed02860508076810f021c03b4031806201da081c10300ed04ee09d8076862752ec03b4309942201da0a6c6db02990bfeac0807685fb131403b42fba91e01da17bd44900ed0bce7ca807685e3499c03b42eda1ca01da02ac05500ed0bae766807685cf102403b42e3911a01da16ad1f100ed0b4636d8d74859b1b6ca6f42cb8fb201da159d2ff00ed0aae739807685535bd403b42a7a4fe01da132c26500ed0a96a5f807685474e4c03b429f868e01da14ed75300ed0a6eae8807683fb07f403b4299a4de01da14bd20f00ed0a3632e807684fb195c03b42798caa01da138c6f500ed09b6379807684c31bbc03b425f8dda01da12dc6e900ed095e3698076847f1b4403b423d8d6201da117c65f00ed087636d82fc84330bac03b42158db6198a105c4bf00ed08261788076840f0bb403b41f9897a01da0efc6f700ed04a637f8076818f46c4537808d03be60341f8812903f2536406393e683f3077c1f88eec83bf01440ff83e8825304a44bb41c987f60ba40e48adb0e2253acb9683fa83930fec38e972d29d506fe9cf8b10836b3b5486b41b3aa6e493a0d8c3170b1208aa0d5c71d039100b601685f0827f02bc09f40a98ada02a2031c08100c5068e1db82b2833f0f7c0da418f847a10a2035c4650d961dd446f91af0aaa1c2403541659eb60fb20a6c50305fd04de1ff8310826704dc12f407780ee2faa05bc5a510fe5e8203bc309029a063c05b807717f60c24099857902ca30cc9d2873707da42ba0b2c07717f6053409985b50b86419426090f2829b04cc2cb8bd8816f04cc1c580b70b1a082205bcbd9016e2a1418481330af21c6c5e292a709ae235c46788d9181220e4885878502be4c9c0a68c32816f0c2409980b7181216340b240b797b20e2cbee813306121c6c36680b7178a4a4c953418f9812059626b8bc480ef04cc0b2830918661c6c5e292a711aa214c8ae807682cb04cc28d8593099a0c242bc871b0eda21f413888530a0206449bd86a7043905661eb80ba82670564619813306125afc604413382b205940c7838b0266067c61983090e36057c99696690752294435495cd16424ee4542418f96e60564619818f0b56056461983d70612449c46f8783225d067e0ac8c33031e0f7c0da88df0f0644bc184418f82ca2fea0acc165182a0c240ac8023033e063c5d397dd04c216c4017872d08662dc45c5842121be15f45b1418f833e056460a805102ca068c60482610b6200bc396818f08662acc4168a98834730540d18153041a056460441a382b23024149819f182a01441e58165061209842d8802f004e1cb421980c1008a06ac1c9861d0346184c0d880b715d657841e081df069231aa0d8c3090afa38f472a84050b5232820d5cc4309da31ba0cfc16506124bac0b28c1500a2056466a8023173a063c5508c8b016e098401380c11cb1063e1f3872511562c820acc16517f60c2438d8159117a01da0b2c72f1866059460a8309058630242b984cf0b4a446c3958c2e82cb1cbc60a8309011a3024b5f8c3282b3008c5b9414d87ca3b9a0a0d3b9266e007a094d3cb040d0496998803282373a342fd902c822337b473b40f7a7d208aa075d2bf21410386870949f21e1035e68d88b8814b098c18b80a50631033e1318317063202941af40c5862e5d6413140c3903a544c1144083a0de3ab486e8fdf21f9012607595068033033c8ef400da162396c0d38f48800f06fc0de8019001a001c2f085e5029a01240b285330a7a115400891eb0666077c13c8217054d012606181bf0032000c024800d000e17842f2814d0106435406280d70a7a5352062c6ff015e101c85d90b11d7e169413195bb174d020e06181bf037a012400c800d000e17842f2814d010642ec85880e10706346411e94cb2bc23afc062821715610386858853308ba47c42118ebf1561020e0df85e5000e05340de82a90186006400685e10366523ca0d80c50022035c040853d08aa108c19980e10282020c75f8f6103563b82070c28d0595035e0de83831a32082c72240c5800e05340df81bd0552506c2f285350a660b0c15880d681870124006834d07d9020e55881b08093006400381bf0bc2012407381650a7a5354c08834d2c5100663a48007029a00641e091ea8033001c0a680e1000e0f041178079001a00640df85e50dfe001c07b83bb02ee020c346824b119a42ec1f78ebf214a42bc6cb829b08f22a32041c007037e003400c822f07020eec0bb80c50bc2085c0ba85e502d603dc03c80810236) (ReplayFast.packedGroup 6 0x1cb439893cd002e2e8202dc72f28ce3bac094404f80a21dec39780450e6217ac9a4804f00b603e4bb082d280b71cc42f5804f0e5e4d243928051123605241f482bb05aa151a027c72f0e6217ac9a48051009e246c1f482bb00ee0a6cb20404f8e621cbc2f5934926ca17b2022c04f00a21cbc2d887310e4a036c2f5935326de01f410693492bc601142f692b3061a39d46d884271c4e031c272832f177205c402d40db809e1c94398872f279a08340b3816b2f9e07fc2d88051018e02bc5578efb209a06a406d8e1480b711f46b28d570326065c6a4404f809e04540b58167036e1c9439880e6809f1c9402781150b6a016c074959f02821cc409641b782be045602785b502821cc408a93cd1bfe06260558566822b1c94c1c8731009e16d408a92c306dd05063bd804e82631c94c1c411b87fa159a08ac04f0b6a016c9a38ce2809f013c2b140e7af9e0b42027c0e72ae21c9402780e702be05ac0b38107865e0b42073c7253072016c2e240d3a4e209d40c240cb85b234aa055c68b01ba01da051c1bb04ca0932048c359026101de93d82ea80830c5c252836c804327e42dd82dd19bd00662458c58801f07c4770400b804659a412783bb073e4cdcb0080412af6002c0b493ff01a5002e12783bb001e0e7cb0080412af60c2c12e838b00ee000c1d9880f0f3a20343d58021266e3914005982301520964073960f0439002e0018091000a00646b1800b1ad90106007830b04ba0e2c1dd807700060ecc407879d0fca008499b824f073e5804197804102ce05b40f280a30526583cb0b80a9059a0b14768800504f60b7a054d50f0156070a051c00f266e59a41dd832f0216059c127839f07e21cdc0544077801e4cdc1dd8077065e059c00e40778776093c1cf80cb0776003c00a8901049e583c10c82a306426044a8a93ff0c4601da010c00f266e240412783bb073e0c2cb00838b04ba028cb0b83f104b2041c15181eb00060ecc40587c100420454b54969f01d104566ce8325205a558cacf85c32a1e06e2083c00f266e58041dd80a304b2093c1cf961712020c2c1c5825d02da55b419982353022554420b8e5f0006014c1d9880d0f56041c9ff811081a70ef449e40138b82004a051c00f2cd21cdc1dd96a3014602a6a1685c12d29028e1dd800f266e093c1cf81670271027611e80bf00620bea007c023001d02365e38bed27b2302a007c0a92cd2003c1158bed2d7e302a007c00f06da003c05496690776093c1cf93370796054c13184650b4a0ef4991400f81520f0c04e9669077604540c488cf2216028c00780d32df65c3c2d28a92801f0624467910b0d4e003ca908be30aea0232007c6a70afa0234b5f800e811b4decb65808c81470f0c0c488d5110e235c41786a705360a8cb0784610146025c3a087430c5a0c8424f84832cde121426e8be2822b59a45dc80a92d7e2ef2054c31100ea2f2cb348c0f2ea215d446791cd266e054c8fe96690466303a04ed669004602a4607809d00ea008c054933702a62f2c2ba88dd17bd02a604e8075077602a48cf88df0f065ccc99683bc81530eec1a8409dacd202a404e83bb04c6093c0a0839f06460c5a04ec0a92cd2027419e834f022a16841a04115acd20cf435e91ad05210276054966905c21c5c04b81b7012e046c054809d2cd20b840e78115077a0a840fd8bb8839f59a41b18be318ae1ccc19d41158c8a18f438b86bd0b8609742d291d9235a23843f587f1110e1d0c140830107ba4e9c1a183651a7614ac08a886322c61f3c7c5831e836f0cfc9f583dd06c5046e05482e10e2e025c1fc93eb0c6a0ca204ec09d0153008c188409d86da60e41dd966905ae02741d1838702a6476429388df235e02a45f1409dacd20afc35e83bb2cd20b5c1e5919d11c6226caec882f0d3a12bc0e786450902027408d814104c6054c327411b80465d0204ec3cb0d7a0eec12e82932c1e0e0404e81b702360dac7d342d780460c7419e834f182e1af4232856d0d3a12bc3ff84b517fa20bc44d967f28f2576405182d726521ccc1dc42e1855a2b6c0119669068e0ef457382e115c50d1e1dd834706a30f2c98b434780ea008c0c488cf239a442c8cf8af915ee5894577433f8d7a1694a1240d3a7520f2c1dd960f0eda4e6406943238b4a0f2c26381532c4e09fa174c2af00050b7647b9234807b516c46a884900790b6e9ff816d122907ae1e081ea85a302bc0014211857e2ba2046c08d152a16b42d585a515265984548408d953a16a42cb85a3154a2aac0468aa8835b08440d68e55034e3d02164c3ef07da0d5403b419184c20b22078cfc71e8a0644857408f81e213e42e8808e8357157c2d881aa803f007c39883110d7a0b440c593b902a6057c13185a50ede237c8d7827f2c4e0c5a168c2d10e6a0ca2168c01f0e620c4417482d127060fd2168c01f0e620c4430a830b06e61a7c1bc836b05260cd48dc88e311c21cac901889b110e08ac31a9621039e186c8d290b305b60b7421c82150bf21ddc7f182d1215224ec3a0871504fd0ba63988311079646e4471920305d24694395822a85d31cdc30a83be83932de45b58b6523922d9a0d5c29b07dd03be12c801c818f1c9404bc09723560cfc0e4409783560c8c04680c705d2025c077432383560c8c077872f05d10c8e19181ab07ca29bc66694d907f653acb7088d71072)) (q (ReplayFast.packedGroup 6 0x1640318083862230045e58255186d018e00685af002e0a6400482b701c1016600685b117e1012eb70803b8b1e233a00fc93d27623832008c01102be00342d785e30bc200440b4816703a24c0c62f957f0b6205ac00180af003e04e41f6401fa47e007c1b3803b1e76069c726403b88f2358c6d38d9f011e35b200fce971e4642a4850808f2149004600685e10bc616bc008803b04e6000c99680af03b600342f185e1002200ec00f8273265a07449ff8dff001a16c41f68011070600ec00685e10bc609cc001819d015d007e0088383001a16bcaf5803b0bc2178c2d8952b02ea4cb4001804b015e06741f64011801a17842f18011003e09cc174401f80f601fc040801f12c60044007800d0bc2178c2d785b12cca020c39580630e6a08549998059000a02140e88d9d02ea2eec0018ec3110102160bb817300a600aa031d52b0ca203fc0e8404b9bfe4ffc6ce8bbb06ce03aa00fc01100fe01ec00685e10bc616bc22f801f2cca012c0314083b07653cc84f90a5215250fc8574063801a16bc2d885672502441c6ff873507d9012e972804b0245007e008807b001a17842f185af003e528ca95802503a202c40bb966905a1007e00685e30bc20044041845f003e53549198063012d020e03d857e80c700342f185e10022117c2d7856700971cd4883401f801a16bc2b38727220d0046040807b001a17842d8845700221d34328872b0ace0dfc940983b1bfd0046006811b081e115c2d793030102003c2f085e30a9a170c008932d000602bc0ed963303a605347a980051ec254240da84f917762e842be801e802310d4040807b02ea05dc008821d30820a4c12e83c10d6a09dca6a80dd00963ac48788f851b5639648398ff31f1e5432025c04b1b46358c6d3907109d21384640404ba552018ca72804b01061e6a031cf7b1bd2386c7be404ba5520224a72879b0f2e1eac3d193df1b763a94755848f0171004695b900b1ea633b4002944f01e60224a8481b52b2a138409a804b08f2492c3c8400f801a17842f1802d001e0044996800b037a06ec0bb817503a2046c01d84570252568c17e403bac1a159a008c00f002200342f185af0b6206f40dd805505fa04a4176825722860af4abe8dfe8023003c00685e30b5e16c408d801100764ffc0bb8003005602bc17d81db07de37fa008c01102e600342d7800f023617842f1802d0b8636745dd80630a3e2f1a031d0cb1f02369c16390ea8023003c08d800d0bc2014a007c15f001a05a40b385e10bc60744006800f02d6059c2f185af260600440318383082e0a34094926d0315018e0178081081e07bc8ad818a8057074c0014011801a16bc62f81672afe17842f185b105f606ac85d8e97002203ac5f04011843e48fa007c00d02d2178c007841108ae105403d807f062604a417e80a702d6568c0f080a0801f00340b481670bc2178c0e8400d8586475c0078085016a085c0139537005606eca5180110bce07f403183ef001900468eb800f016a519c003801101ca15940b58106801f021405a8217004e54dc015800f2cc2057ca518d791c21003e05a80bd010a085c0139537037a031c264800701aa0fb41f795ed040a036c16195f103ba078c04880110e6a610410a832f02d6003a06ac0b5042e009ca9b802b03760352063c0b5042e009ca9b802b0376031c06ad1790019031e05a8085042e009ca9b83ed07de57b410280db2be2077406a810502ce031a06dc0af0316000c13b816b018d035610b80b5010a0fb41f782052bda179c01395372be207740f181052d5209ac029856503a6099a042c0b5042e005c0ff872f041a000404293fb0bce059c0b48003015e456c38c81e303a65aa402940bd8e4a02d410b802b017a1ca4a5140bd817a4cb405a8217004e54dc39583ed001902f605a816b0ac500360068ec11c6a06a479140b58586085c01380b5017a037c2f640b5816a0b4a063c26b0ac902d610b802b2a6217aa042c20d0b6205ac2f5405b87363832027c59f02aa1344183815b02320f3c9ce87ef10a20d1201cc0390e62008c65c403980721c4434d80230722016c0278051079605549808bcd02aa1a6c19b85731166133c4d088d5119e22b48e6833912a24e2a02dc0390e5e1c4434d87310b46325c137815b1629013ec1c804f03620692027c58d02aa1a6c388929b2dda2f3201cc72f18162ff4115859f0d362fb44338bda802f008c028804f0376005c0ba81670072016ca1e8045053e2f8c5dc81d32d5e08c201cc045077a013c0de872f002e0044051816702ea05cca9581bb00a2170c11f873107d20a7c06381ed0bc60bf406a8039016654dcc0d80b5010a04ec9158f768073250c01c819a816b1cbc02883e9053e031c2e1823f0bc60bf406a82c7016a04eca3e981b208e395c4a1819b1c3a1cf407b40d5a1ce00e484540c79b2200e46d240b5a102432401ccba10a3e03da00bc0510ef6005c02781bd03761cbc0288045047e1c94398803907d2411c15282bb040e0b9c0fe85e701ca0bf4a5b845524ea02d40b597cf018e0f1c0c3904b1d06554c82640b58bce06eca5b805107d20aec9e6904701aa036c0bb80e71b42072c09e85710169039e5b18bb90816135482f8b2881b75f3c1e380c70241005e00b805b808a0ef200bc04f037a06ec02d80a300a21dec00b407d84fa09e402140178e5e) (q (ReplayFast.packedGroup 6 0xafc2568bbc803f007c00893b90e4e054c0af801b06da2efc15f8bbd178616648e8401f8022094c00d8013003e5b1473d8063119e442c5df834b1785007e00d8013009a00441b6801f008e01a4467910b00ce06fa034ccd70141007e077920a8037006c1b6801f0ae62ee200fc01b06da004c66b91b3176d006e026801106da007c5de4013809a00443b683bb0016093cb34818d00d21ca400d809d266e034462c801280d30134008876d00d201be10c83bb0536507cb07824f031a002c17f809d0eb20c52034c0112cd20db499b8153177e2ef415f80b714f1018e1b6807506da011c64a8a42809b0db4008804d07960f74aa6938315922c4438e960f27720ea40af8bbd0b4a0a12026cbb906da1af403185850b3201342d58bbb177a003439497f680c70db438d80112a7e28b41d4932d177901362d296da802301a453c836d16c63fc452186cb0eda0fbc031804d05822b241e0806f177a05ec008817880df0db40348a790d9627ccb6588df235e448c0378bbb0b56084a037c06914f2018c5b182c3177a0ef42d2910c80d3018c0348585001a079a034cb6306da01a40aa939b2d0e2ee2034cb6306da0564031804d16c60db45de8ac90e6e00145dd86bd0d365d9c5db808b11c6290c901889b0782092ca318bc12f0e4f52031cb6307ae018c5dd87370099019e2cc8bbe80c7018c0338591187d019e031836d224e2384472884910a61e145dc871b099a0714033983918a21f542bc91310bb65ddc0e08bc680cf1cac0264063977e0db45b185a701765cfc472878511be1e0c470885310922ee438d85792f3a1514898913b2f224f3c08981170952107493e404d96222d8c1b6804d1e4a2b22026cb1100c6019c5b183d1060e0db43a88bb90e361f8c39480091776243c2668a430e4e0b8c0268bc3116e1b0c46f87750b0a16740068bbc80c7019c5b183d1060e018c1b6876d0ea2467c34d88e111be2ee43c1871b28b60ef41618bbb07da5684266811901ad019e5b181d707a20c1c1b6876d178e2ee49b9871b148601745df95c705c62f04350894926f5018e1e08a4316c62c441e8836d07521aa412287070d922eda02dc24b047a086414481e5262a1c9c10783ed05390166086800a808f2b247af836c80670b542a1402f805e107a018d227008900b617b824c803706ec0de800b0146019c13285e5041204a2002c00f005a016400685af0b0a00cc02383a9000a02148e2872b00c6023c0414005801a16bc01680332a56006c1658031002e001411480cb01220fba002c033001a16bc301855f2a56006c16585f1005a016400b85c30196097414d81ab13e6001439d4047aa56000c0bf91c502f602ba019c01b0be200c4016800d002e36cc40e81ab07da062c019816f021606740fe403380620034016881d002e006c2f885af127a0b2c0fc8db300660fb40d5818b05625f0c1ab8dc104361cd4a4f8cfb0616543cb5b862902220cc448b84e1252207f408e81e92d5100ce02d800c803700c40168059001a16bc2c2854d0b8614642ef801b26de030c02383cb1b6624f4733912711c2214c019805b83564f6a019cdb302a6543c0e1847917722eec5b1918d087212ec41f922910e602a44548582800b4154099800504be034a018c00f001a16bc01985df00364dbc018804725663b12019c00f015600b41008227053602240c54031801e00349ff85af00364d4c9b782d525665cec021402d801a16bc008802d0bbe006c9b78033008e00c499640478286151c972845d05d900ce05592b30acd00b6008801f001a01642d785850be200cc023959f23ce00b40314047801a16bc02c801f002217c4038805b008e097c7e7826d049a058400589052c5e0be202dc00d0b5e54ac02c801f002217c401991c523ce159c016800b0135011e24f82a7062e0db4037835e8067082c0fc858507be0fe4066806306be01a41008087054d00c60a880c2805b0044004801b215e17c4126819100b5007e0068011014e002400d824d005a098412d803100664d0c706401b802200247e3800d0b5e170c2ef853f003e02ac97280f11e8a606c09582b302525a7c00d8046814f016400685af0b0a023c1208082814301d43ad409184ae08640b28296811f233c88591f5273e5bec5eb87351625020e0418bc72dc22fb2041d11117722edc5dd8c570a3e46a458888e10e6a214cae1406384fe036418b822b18ae46a41b488e110a61cd41be84fe80b3003400b805900c659a415282ab07de42ec05f90af1c6a002411b80830bc2030a041c017001a018c02c82a52cd242ec1f782ab017e16bc01b800f02f2180c1144063801a018c007808f002e0164b328083186e16bc0488c590c06520c10092c9006e0654979409180c6003c047801700b259940418c370122080440e96b7234e0fb439e834d2f85024602c8063001e023c0a996650106005c52b800d0b5e177c9b7812925664f6c07d8a1f1cce070c23c8bb9061e22a45b1408f80c6022604281891b650216b32800d0b5e005ca95817d27fe520c1144083801a16bc00b824d00121cac2f0822107da03c2031c18b02be159c0c5815f00b200342d7846b05520bb4055962b0bc60bbc6d94059802e2fc400685af0c5a005c02c8082808f00147e390f120e63d148678225008e4b4a02cc7450c5a004400685af002e17c424f827104c2) (ReplayFast.packedGroup 6 0xef406280d88007000c00d872900cd028603a8057215d0276000874d275a099204dc03f17360c5a037c5a500de231c267911b01ed01be2d2806111a50176000801d076e09640374033877a01740008004802f005c0194097802e0722048c01703b1023e00b8144811b005c607408b802e071a044c01729e5021e00b867e810b005c09b4083802e35e203bc01718f101d600b90ba80e3005cc06406f802e4c92034c017152d019e00b85be80cb005c5934063802e0faa02dc01707d9015e00b83ee80a7005c61b4051802e1702024c01716f1011600b8c00807f005c188403b802e2b7a017c01714ad00ae00b8bf08037005c00d894900ba4402001c017007600ac2df80032cca1cdc1f6802f2ae24cf401f804502d606ba022c0170b7e144c6ff403f800255fc0c4402f802e00ac2df803b0006599439b94f30b0a006c29d980d0d92521c4718839005e02cc8fb8010805f005c01585bf0076000cb32873729e60fb4017801a8007005c01585bf0002000c01f80450156144c6d940458076159c01fc017000600ac01d80010036057c0ae855f03160a6c1f790bb018200be0618124800700ec001815f02d60b42001c03b0002040400181770ace011c234963105d9000e00191e7015d00ae01d803f0ac600040af816b02ce000c10b80af005e456c19793410056078c9f9813b00a500fe00b803b008a2534169803f02be520a01fc04505a6006c01f950b0286401201fc03b00360144024804505a6253400085690d161a3c02b90050986020401f832706b2005cc1d809680af56d46a281de80a3005c01d804505a62534000856902961a4c03c82c9007e00741938359012d011601d800100a2606c03b8569008a006a028c01b03320116959959f2a0d00ee00b8c9b0b7a051a011c01717bd006ec1c8023002e306c00d83d7060a057c5b6401b802e09a400d8ad30e3a306cc1c803b2cd2335c02e8727237a304a01dc01700362b4c5b68303078a09a438e95b71835006e00b803b2d2e2db460d8269000260e402287371636006c5269361240e239c9ba8bd2808b60e4395801717ca2fd42668c1b024e09a438d983900765a5c5b68b1b060e4ddc028403bb0724fe45418057002e0cd41f88a83183601145fa819f11c21fc41ef803b23de4a741808b6d2d722b4a022c0171506306c01d80452cca1cdc5b68b1b048e016c4628bd280b7005c01d80452cca1cdc9178c1716362a0c02bc1f700a31c9c6094045802e306c541826915a601145b681f30dc9011600b8ad30076306c54182692cd2572c526403b802e09a46018c1b150616941ef939911c616f45e990b11a8e119c89b803b07dd008e39c8022807700e45264023982e011401d802318062db45fa839927f101163948c168047005c60d402184c60084add800b16d5005e3988023002e1c941e640178002005c098872500460144000804517a201445e6858d00b5014602b805080b7135c00840578e220004022856f00ae119c02d8011254e4d5c118405b8022165c26b883314f9015e00080450e22005c5f197a72bbe0042028c001008a302c000804516ea0554046404f80224fb408f8de0800f00040a780070e921504ad68017000a493a026d32d0031012e9e18262808f3674008403b803200ec00080410e4a0afc97a4041837a028a01dc019000200ec00b80d0807700640208725002248ec1d483b7007501062dc80190b89008696e82628033000400c87250b82010489f934b004231640a1812f065501063928a970b820024855803318b20e9c7c1810f03423952019ca970b8206b46f5959f013206ca00cc0010032005c00485c100ad00660008c85227e010400c9349028656ac01940418b724d2c89f8c4d042100866ea92b3004100ee60d826917ea2b4c5018c02805b00b42f8403980161c9401c800100de5d0201cc72b0015007e117853d0499004e15792dc8003007c009800100761c9401c403b803e008c009801105062d9c5b58ed316c9007e00f801307a9007e0088001003e08cc26b401f80021a6c008857d28b6004c60797b30075004e009805d2ac63e22009c0110002004c006858500822f34b59801e808300040088041001a161400982e505861a6c23184a5008e2f84a3d8be90e4e1cd45f682430cfd011e0088001008200342c2804a808300342c2801305862f7c5f8804107520abc99681c700025e040ea963f184901060008bdf0ec2235c41c8065056e1cd4393980c803f47645ef4001862e0004188804701b200440208463003e51ec194401f8e4e007a023c729003f007c000c76d0046000200fc27f0456007c1348311062e12dc008401f8622007c8ec8585001a098c45f8316803f007c06c88df235e0b0c131831100630ef41f1401f84fe0c44115801f0c6a0ca462b873506d1007e13f822b2242230488591a9062d00061888731003e09a400f9563003e011c018872f000243ac06c851b04fd011e131872f01b20da40268318803f1cbc00f80110d3a011c1b4828300260364131804d809e1c94115404780a2004c1f380ce803f004c008869d0149006e1e0805a802716c4006401180222f2c39880130e4a1f8a009c01100462f2a008c36d0026006c0088bbf19ae29e4bd088df0f0651745dc40118036004c008836d04a6007c5df8a43162216649aa88df0f0644a456496972416)))) (q (q (ReplayFast.packedGroup 5 0x1ec03c81bd003a001c02b825704461cac17940078006561c05881bd0be2004c9f68017000e04240b693c90bd9001e009800b07520cbc39b8006802f0004001801300361ca400b8091003a0064020401780361ca400583a90026016cad080010006002439493ff1aee003c00b401b802601741e6801b012e004c02e801b197201c41e68011010e002c11693d88057000402e83b72d8a055c905402185620cba005c01303ea004401086a70036002c015805318162fb437d8bda8057008400d801100562dac02491b516c900ae010871100221a9c00d81cb0ebe233c885802b011a272401b402b80421c4400886a70036072c3af88cf239a573c2ec802a804309fc00d83bd0136098a005c0110026002c01f802b0ec2233c89c80312cca0124010802f26c21cac0324031801600ac39480690109002e01880030002004c3948011001601a401d800906320c6c131403b8002000c1db81a3003a06f414a40318022002c01880379b962f32018c0010006002c01880090e5200dc5f18e0717c100de4638761210a2fca018c01300c20f7439588c71631002e00987292cca002c5b48b6706322d943b088cf22165cfc395808880170004001801300421ca404183d70062040c01b800b179a2f3c97d872b1625002e0018001001600242448f110e525e3c124824511de2924523809f149d00de788875101b20c5c1b9837b2e7e118c3648245105100c6000800300265994004872900ae1cac69c803106d2036418b80c906e500c6000800300121ca4353803116262f349ac8bce8063017cb08978e8043000c000966500120f04047802080270004001800b002600e409f8ac300760014ae78ad08027000400580030022004c156803b000a2b442ba8c931595004e0058a3b00760ab41d4813f002600440188a6d2c1e56341e4403180160ab42ba803b0b4a0f7c035402380ea015c01b402180ea015c83d401b80020014001400b8006006c005803f008a008c161808d00221a9c64b802a8017000c000801b00ce000c161800b04c60c5c45f88df235e00c2005c0030586006c02880a317a21b2400582c116d5002e00186c906160b0c39c80210e2e002c52586a90b5a1c02051c01b00a2028cb5f8bcc81471d4438b87390d9222fc8e485a111c2237c8918783014602943ef87010cee19c45b38303051615441cb40a5875a2d9a051d1292392002c5234051800601440518bfd04562f6c1618c0b236a0042051c00100061ca4033c0d9179e004400291b517e50146022872900a5006e001800109e60014034805100220c2c00d871d0d4e4a840468bd104a21b240108700803700040018005007e) (ReplayFast.packedGroup 4 0x3400d94cf111e21ac424801d030a1794020401d800600040fc801304161ca424f801101fa042c4df804304ca1c9c184824d0a3220da006c001000607e4105841b0e52003c00681850bbe54ac04e40198002000c002800100160ea40098017002a03dc0458011003600641e691b50569006600180010022002c1d48013002e005400d8465011607e410596a300420ac402180fd00e6074c19681e9077a1c540e680350a3243fc07a85a10755005e000800300160ea4178812905d6004c15c8017003e0e0c3a2802c802f000400181290026002c1d482b9000e005c16a8383003a0064076818101321b9c161936e8037012c00540198572010c0c79048802f000c00081290026002c1d482b90be206ec0de806d008e001e000800300160ea400980172d46001c02c80330d6e07f417d80a0800f0004001801300160ea400b96a3000e58ac07182390052009c012809318b607f400f95a305fa07bc20a915701d214cc0274007800600040098007012a024c90580ad004a009c9f6800b0752005cb518019003607e4010817322f20b6a00dc0010006001c05680270026002c1d480172d460a3c094805500fa0ae40f794d122ae17c200cc0030002004c00583a92d46015c12b82cf04060d240fe8162800f000c00093ed002e004cac380b105e2)) (q (ReplayFast.packedGroup 3 0x143948009009a1cac03b8063215d001600080030a32004c00583a9001a00540078017021603f400380110a8e00146ce83bd080643c46d5873708f601741e6803d010d005e001926d0706357a007c0070022005c000800300f601fc00a800d2b460bf404082f5003e002c00985f1001e00640b383bd00563e14045801b02aa01bc18c401980060004009800f002a0034003800b0752060c19790472d8a0ccc7799800802f11546ce40158002002c1d48007054600cc01c80a0801b0004001800700160ea4009801703f2003414381e503fa0e0cbdd400d8002000c00583a90026005c00a80070022022c00c872903a6) (q (ReplayFast.packedGroup 1 0x54006800b0752004c007801702160b9c00285f105963e6c1c18167008208ec015802301ed00160008003001a003c009800b0752005400b810b05ce) (ReplayFast.packedGroup 0 0xc0008015001a002c1d48013000a07e400b810b047207f2002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32942 : (runProg 6 (evenMask 217) (s32942,get4 s32942 0) p32942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s32942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7579,(R u1 Z4 1)⟩,⟨Z945,Z4600,Z945,Z945⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5624 u32 32) u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2582,(R (R Z6958 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z173 68),Z3763,(R Z7744 u110 110),(R u68 Z173 68)⟩,⟨Z1118,(R (R Z5239 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1946,(R (R Z5714 u103 103) u106 106),Z1946,Z1946⟩,⟨(R u53 Z2731 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4157,(R (R (R Z7850 u64 64) u110 110) u128 128),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u59 59),Z5862,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z2911 u128 128),Z7243,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1442 u96 96),(R (R Z5532 u103 103) u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2371 u14 14),Z6809,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3323,(R (R Z7391 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7631 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4683,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R (R Z5640 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2646,(R (R Z6991 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3805,(R (R Z7781 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1137,Z5281,Z1137,Z1137⟩,⟨Z2031,(R Z5739 u103 103),Z2031,Z2031⟩,⟨(R u53 Z2758 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z543,(R Z4208 u102 102),Z543,Z543⟩,⟨Z1313,(R (R Z5439 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2246,(R (R Z6445 u64 64) u128 128),Z2246,Z2246⟩,⟨(R u57 Z2955 57),Z7263,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4450 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5557,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2415,Z6871,Z2415,Z2415⟩,⟨Z3380,Z7455,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5107,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R (R Z5658 u102 102) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,(R (R Z7015 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3858,(R Z7804 u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨Z1167,Z5323,Z1167,Z1167⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5774 u106 106),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2810 53),Z7181,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4264 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R Z5470 u106 106),Z1358,Z1358⟩,⟨(R Z2289 u106 106),(R Z6673 u110 110),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z7287 u110 110),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4467 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6905,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3470,(R (R Z7482 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,Z7715,(R u4 Z157 4)⟩,⟨Z1081,(R Z5144 u103 103),Z1081,Z1081⟩,⟨Z1871,(R Z5686 u102 102),Z1871,Z1871⟩,⟨Z2710,Z7044,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u68 Z371 68)⟩,⟨Z1205,(R (R Z5352 u102 102) u103 103),Z1205,Z1205⟩,⟨Z2149,Z5809,Z2149,Z2149⟩,⟨Z2878,(R (R Z7201 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨Z1398,Z5508,Z1398,Z1398⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6745,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨(R Z3184 u64 64),(R Z7339 u110 110),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z897,(R Z4524 u103 103),Z897,Z897⟩,⟨Z1590,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1590,Z1590⟩,⟨Z2487,Z6926,Z2487,Z2487⟩,⟨Z3546,(R (R Z7530 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R (R Z7596 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z961,Z4612,Z961,Z961⟩,⟨Z1735,(R (R Z5628 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2602,Z6968,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z180 1),Z3780,(R (R Z7753 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1124,(R (R Z5245 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1950,(R Z5720 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2737 117),(R Z7124 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4171,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1254 57),(R Z5420 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u123 Z2221 123),Z5872,(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨(R u57 Z2926 57),Z7248,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4434 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1446 u96 96),(R Z5536 u103 103),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2403,(R (R Z6828 u64 64) u128 128),Z2403,Z2403⟩,⟨Z3341,(R (R Z7397 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7642 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R (R Z5644 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u123 Z2659 123),(R (R Z7000 u64 64) u128 128),(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R Z253 u14 14),Z3823,(R (R Z7790 u64 64) u128 128),(R Z253 u14 14)⟩,⟨Z1151,Z5291,Z1151,Z1151⟩,⟨Z2035,(R Z5751 u103 103),Z2035,Z2035⟩,⟨(R u53 Z2762 53),Z7160,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4232,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,(R (R Z5443 u102 102) u103 103),Z1331,Z1331⟩,⟨Z2256,(R (R Z6491 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u123 (R u121 Z3028 121) 123),(R Z7268 u110 110),(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4455 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1500,Z5563,Z1500,Z1500⟩,⟨(R u15 Z2419 15),(R Z6878 u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3413,(R (R Z7460 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3710,Z7692,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R (R Z5662 u102 102) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,(R (R Z7021 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R Z7808 u110 110),(R u4 Z340 4)⟩,⟨Z1175,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1175,Z1175⟩,⟨(R Z2081 u103 103),(R Z5782 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2820 53),Z7185,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4302,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨Z2293,Z6714,Z2293,Z2293⟩,⟨(R u123 Z3088 123),(R (R Z7291 u64 64) u128 128),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4482 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),(R (R (R Z5596 u32 32) u96 96) u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2458,Z6909,Z2458,Z2458⟩,⟨Z3489,(R (R Z7487 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,(R (R Z7722 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1090,Z5177,Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z5693 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2716,(R (R Z7052 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z378 68),Z3914,Z7834,(R u68 Z378 68)⟩,⟨Z1211,(R Z5365 u103 103),Z1211,Z1211⟩,⟨Z2158,Z5816,Z2158,Z2158⟩,⟨Z2891,Z7218,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z680 78),Z4364,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6756,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z7358 u110 110),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z905,(R Z4544 u103 103),Z905,Z905⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2502 u110 110),(R (R Z6931 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3563,(R (R Z7545 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,Z7600,(R u1 Z15 1)⟩,⟨Z968,Z4634,Z968,Z968⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5632 u32 32) u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z6978 u110 110),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R (R Z7762 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1128,(R Z5259 u103 103),Z1128,Z1128⟩,⟨Z1985,(R Z5724 u103 103),Z1985,Z1985⟩,⟨(R u117 Z2745 117),Z7135,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4175,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1296,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1296,Z1296⟩,⟨Z2233,(R Z6085 u110 110),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z7254,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4439 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1469,(R Z5542 u106 106),Z1469,Z1469⟩,⟨Z2407,(R Z6844 u110 110),Z2407,Z2407⟩,⟨Z3355,(R Z7430 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7659 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4719,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1816 u103 103),(R (R Z5648 u32 32) u96 96),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2668,(R Z7005 u110 110),Z2668,Z2668⟩⟩,⟨⟨(R Z277 u102 102),Z3829,(R (R Z7795 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1157,Z5300,Z1157,Z1157⟩,⟨Z2046,(R Z5757 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2783 117),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4248,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5454 u103 103) u106 106),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2268,(R (R Z6529 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7275,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4459 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1518,Z5584,Z1518,Z1518⟩,⟨Z2430,Z6884,Z2430,Z2430⟩,⟨Z3420,Z7465,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z5669 u102 102) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z7028,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R (R Z7816 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5344 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z5786 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),Z7191,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z595,(R (R Z4317 u32 32) u96 96),Z595,Z595⟩,⟨(R u123 Z1376 123),Z5485,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2302,Z6724,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7298,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,(R Z4499 u102 102),Z879,Z879⟩,⟨Z1566,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1566,Z1566⟩,⟨Z2465,Z6914,Z2465,Z2465⟩,⟨Z3498,(R (R Z7500 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,(R Z7727 u110 110),(R u68 Z165 68)⟩,⟨Z1103,(R Z5210 u102 102),Z1103,Z1103⟩,⟨Z1933,(R Z5699 u102 102),Z1933,Z1933⟩,⟨(R u53 Z2722 53),Z7077,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4140 u32 32) u96 96),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u1 Z389 1)⟩,⟨Z1221,(R Z5376 u106 106),Z1221,Z1221⟩,⟨Z2162,Z5830,Z2162,Z2162⟩,⟨Z2898,Z7227,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z686 78),Z4388,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1422,(R (R Z5516 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2353,Z6784,Z2353,Z2353⟩,⟨(R (R Z3233 u59 59) u64 64),Z7367,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z914,(R Z4556 u106 106),Z914,Z914⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6937,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3575,(R Z7561 u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4671,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R (R Z5636 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2634 u59 59),Z6985,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u65 Z212 65),Z3797,(R (R Z7768 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1132,(R Z5264 u103 103),Z1132,Z1132⟩,⟨Z1998,(R Z5730 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2754 53),Z7145,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4186,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1305,(R (R Z5435 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2242,Z6145,Z2242,Z2242⟩,⟨(R u57 Z2951 57),Z7259,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4445 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1473,(R Z5550 u106 106),Z1473,Z1473⟩,⟨(R u15 Z2411 15),Z6858,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3373,(R (R Z7443 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5064,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,Z7010,Z2674,Z2674⟩⟩,⟨⟨Z304,Z3837,Z7800,Z304⟩,⟨Z1162,Z5312,Z1162,Z1162⟩,⟨Z2055,(R Z5764 u106 106),Z2055,Z2055⟩,⟨Z2806,Z7176,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1343,(R Z5462 u103 103),Z1343,Z1343⟩,⟨Z2276,(R Z6585 u110 110),Z2276,Z2276⟩,⟨Z3052,Z7280,Z3052,Z3052⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4463 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1533,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1533,Z1533⟩,⟨(R (R Z2449 u79 79) u103 103),Z6898,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3427,(R (R Z7473 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3724,(R Z7708 u110 110),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5130 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5680 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R Z7823 u110 110),(R u68 Z361 68)⟩,⟨Z1186,(R (R Z5348 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2141,Z5794,Z2141,Z2141⟩,⟨(R u117 Z2847 117),Z7196,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4324 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u123 Z1386 123),Z5501,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2319,(R (R Z6730 u64 64) u128 128),Z2319,Z2319⟩,⟨(R Z3179 u64 64),(R Z7303 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z888,(R Z4512 u102 102),Z888,Z888⟩,⟨(R u15 Z1570 15),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2475 u64 64),Z6921,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R (R Z7511 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,Z7736,(R u68 Z169 68)⟩,⟨Z1114,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1114,Z1114⟩,⟨Z1939,(R Z5706 u102 102),Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z7093,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u102 102),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u65 Z418 65)⟩,⟨Z1231,Z5396,Z1231,Z1231⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R Z2907 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1430,(R (R Z5520 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2360,Z6790,Z2360,Z2360⟩,⟨(R u123 Z3255 123),(R (R Z7376 u64 64) u128 128),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z938,(R Z4586 u106 106),Z938,Z938⟩,⟨Z1680,(R (R Z5620 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2560,(R Z6942 u110 110),Z2560,Z2560⟩,⟨Z3583,Z7567,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7580,(R u1 Z7 1)⟩,⟨Z948,Z4602,Z948,Z948⟩,⟨Z1712,(R (R Z5625 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2585,Z6962,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R (R Z7747 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z5240 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1947,(R (R Z5715 u103 103) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2732 53),Z7118,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4160,(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),Z5414,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u59 59),Z5866,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u57 Z2916 57),Z7245,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1443 u96 96),(R Z5533 u103 103),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2372 u14 14),Z6821,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3331,(R Z7392 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7632 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4684,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R (R Z5641 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u123 Z2648 123),Z6992,(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨Z228,Z3806,(R Z7783 u110 110),Z228⟩,⟨Z1139,Z5283,Z1139,Z1139⟩,⟨Z2032,(R Z5741 u103 103),Z2032,Z2032⟩,⟨(R u53 Z2759 53),Z7155,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4212 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1325,(R (R Z5440 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2248,(R (R Z6447 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z2956 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4452 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1497 u125 125),Z5558,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u15 Z2416 15),(R (R Z6873 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R (R Z7686 u64 64) u128 128),Z88⟩,⟨(R u53 Z1030 53),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),(R (R Z5659 u102 102) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R Z7018 u110 110),Z2681,Z2681⟩⟩,⟨⟨Z334,Z3859,Z7805,Z334⟩,⟨Z1169,(R (R Z5327 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5776 u106 106),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 Z2817 53),Z7182,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4290,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1363 u59 59),(R Z5471 u106 106),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z2290 u106 106),(R (R Z6685 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3075 u59 59) u64 64),(R Z7288 u110 110),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4468 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1544,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1544,Z1544⟩,⟨Z2454,Z6906,Z2454,Z2454⟩,⟨Z3471,(R Z7483 u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3730,(R (R Z7717 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1082,(R Z5147 u103 103),Z1082,Z1082⟩,⟨(R u53 Z1874 53),(R Z5687 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2713,Z7045,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R (R Z7831 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z5355 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,Z5813,Z2151,Z2151⟩,⟨(R Z2880 u64 64),Z7202,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z645,Z4346,Z645,Z645⟩,⟨Z1403,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1403,Z1403⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z6747 u64 64) u128 128),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R (R Z7342 u64 64) u128 128),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z899,(R Z4532 u103 103),Z899,Z899⟩,⟨Z1592,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1592,Z1592⟩,⟨Z2489,Z6927,Z2489,Z2489⟩,⟨Z3547,(R (R Z7538 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3599,Z7597,(R u1 Z11 1)⟩,⟨Z964,Z4616,Z964,Z964⟩,⟨Z1736,(R (R Z5629 u32 32) u96 96),Z1736,Z1736⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z6970 u64 64) u128 128),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨(R u1 Z181 1),Z3782,(R Z7755 u110 110),(R u1 Z181 1)⟩,⟨Z1125,(R (R Z5246 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1981,(R Z5721 u103 103),Z1981,Z1981⟩,⟨(R u117 Z2740 117),Z7126,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4172,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,Z5423,Z1288,Z1288⟩,⟨Z2222,Z6033,Z2222,Z2222⟩,⟨(R u57 Z2927 57),Z7250,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4436 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1447,(R Z5538 u103 103),Z1447,Z1447⟩,⟨Z2404,Z6831,Z2404,Z2404⟩,⟨Z3351,(R (R Z7422 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R (R Z7651 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4713,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1813 u103 103),(R (R Z5645 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2662 u113 113),Z7001,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R Z254 u14 14),Z3826,(R Z7791 u110 110),(R Z254 u14 14)⟩,⟨Z1153,Z5297,Z1153,Z1153⟩,⟨Z2038,(R Z5752 u103 103),Z2038,Z2038⟩,⟨(R u53 Z2763 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4236,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u89 89),(R Z5451 u102 102),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2264,Z6501,Z2264,Z2264⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7269,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4456 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1505,Z5564,Z1505,Z1505⟩,⟨(R u15 Z2420 15),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3415,Z7462,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3712,(R Z7693 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R (R Z5664 u102 102) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,(R Z7023 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R (R Z7811 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1176,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1176,Z1176⟩,⟨(R Z2082 u102 102),(R Z5783 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2821 53),Z7186,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4309,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1373,Z5480,Z1373,Z1373⟩,⟨(R Z2294 u106 106),Z6716,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3098,(R (R Z7292 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4484 u102 102),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1553,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1553,Z1553⟩,⟨Z2459,Z6910,Z2459,Z2459⟩,⟨Z3491,(R (R Z7488 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,(R Z7723 u110 110),(R u68 Z162 68)⟩,⟨Z1093,Z5183,Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R Z5695 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2717,(R (R Z7067 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4137 u32 32) u96 96),(R (R Z7836 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1212,(R Z5369 u103 103),Z1212,Z1212⟩,⟨Z2159,Z5821,Z2159,Z2159⟩,⟨Z2892,Z7220,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4369 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1418,(R (R Z5513 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2349,Z6761,Z2349,Z2349⟩,⟨(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z7361 u64 64) u128 128),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨Z908,(R Z4548 u103 103),Z908,Z908⟩,⟨(R Z1601 u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6934,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3566,(R (R Z7551 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7601 u110 110),(R u1 Z18 1)⟩,⟨Z969,Z4638,Z969,Z969⟩,⟨(R Z1762 u106 106),(R (R Z5633 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z6981 u64 64) u128 128),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7763 u110 110),(R u65 Z206 65)⟩,⟨Z1129,(R Z5260 u103 103),Z1129,Z1129⟩,⟨Z1986,(R Z5725 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2751 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4178,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1299,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨(R u123 Z2234 123),(R (R Z6097 u64 64) u128 128),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u57 Z2948 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4440 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1470,(R Z5543 u106 106),Z1470,Z1470⟩,⟨(R u15 Z2408 15),(R (R Z6847 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3357,(R (R Z7433 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,Z7661,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4731,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1817 u103 103),(R (R Z5649 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3830,(R (R Z7796 u64 64) u128 128),Z281⟩,⟨Z1158,Z5303,Z1158,Z1158⟩,⟨Z2047,(R Z5759 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5455 u103 103),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2273,Z6549,Z2273,Z2273⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7276,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z758,(R (R Z4460 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1521 u14 14) u32 32),Z5585,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2433,Z6886,Z2433,Z2433⟩,⟨Z3422,(R (R Z7467 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R Z7701 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R (R Z5670 u102 102) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2697,(R (R Z7030 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R (R Z7817 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1180,(R (R Z5345 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2137,(R Z5788 u106 106),Z2137,Z2137⟩,⟨(R u117 Z2836 117),Z7192,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,(R (R Z4318 u32 32) u96 96),Z599,Z599⟩,⟨(R u123 Z1377 123),Z5486,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2308,Z6725,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7299,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z882,(R Z4504 u102 102),Z882,Z882⟩,⟨(R u15 Z1567 15),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2467,(R (R Z6916 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3743,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u68 Z166 68)⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨Z1935,(R Z5703 u102 102),Z1935,Z1935⟩,⟨(R u53 Z2723 53),(R Z7078 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4141 u102 102),(R (R Z7841 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1224,(R Z5379 u106 106),Z1224,Z1224⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨Z2901,Z7229,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z689 78),Z4406,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1423,(R (R Z5517 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2354,Z6785,Z2354,Z2354⟩,⟨(R (R Z3234 u59 59) u64 64),Z7368,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z916,(R Z4566 u106 106),Z916,Z916⟩,⟨(R Z1605 u79 79),(R (R Z5617 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6938,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7622 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,(R (R Z5637 u32 32) u96 96),Z1771,Z1771⟩,⟨(R Z2635 u59 59),Z6986,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u65 Z213 65),Z3799,Z7769,(R u65 Z213 65)⟩,⟨Z1134,(R Z5266 u103 103),Z1134,Z1134⟩,⟨Z2001,(R Z5731 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2755 53),Z7146,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z4187,Z517,Z517⟩,⟨Z1310,(R (R Z5436 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2243,Z6197,Z2243,Z2243⟩,⟨(R u57 Z2952 57),Z7260,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4446 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1476,Z5551,Z1476,Z1476⟩,⟨Z2412,Z6860,Z2412,Z2412⟩,⟨Z3375,Z7450,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7674 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5653 u102 102) u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z7011,Z2675,Z2675⟩⟩,⟨⟨(R Z328 u79 79),Z3840,Z7801,(R Z328 u79 79)⟩,⟨Z1163,(R (R Z5314 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2056,(R Z5765 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z7177,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4261 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R Z5464 u106 106),Z1346,Z1346⟩,⟨Z2278,(R (R Z6597 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3068,(R (R Z7282 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4464 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2450 u79 79),(R (R Z6900 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3428,(R Z7475 u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3725,(R (R Z7711 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1070,(R Z5134 u102 102),Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R Z5683 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,(R (R Z7035 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z365 68),Z3880,Z7824,(R u68 Z365 68)⟩,⟨Z1195,(R (R Z5349 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2145,Z5795,Z2145,Z2145⟩,⟨Z2859,Z7197,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),(R Z4328 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u123 Z1387 123),Z5504,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2320,Z6734,Z2320,Z2320⟩,⟨(R Z3180 u64 64),Z7304,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z891,(R (R Z4516 u103 103) u106 106),Z891,Z891⟩,⟨Z1571,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1571,Z1571⟩,⟨(R Z2477 u64 64),Z6923,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3536,Z7514,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R Z7737 u110 110),(R u68 Z170 68)⟩,⟨Z1115,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1115,Z1115⟩,⟨Z1940,(R Z5707 u102 102),Z1940,Z1940⟩,⟨(R u53 Z2727 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u103 103),(R (R Z7847 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),Z5402,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2200,Z5849,Z2200,Z2200⟩,⟨Z2908,Z7238,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1435,(R Z5529 u102 102),Z1435,Z1435⟩,⟨Z2362,(R (R Z6792 u64 64) u128 128),Z2362,Z2362⟩,⟨(R u123 Z3256 123),(R (R Z7382 u64 64) u128 128),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z940,Z4592,Z940,Z940⟩,⟨(R u65 Z1689 65),(R (R Z5621 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6943,Z2573,Z2573⟩,⟨Z3585,(R Z7574 u110 110),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z7586,(R u1 Z8 1)⟩,⟨Z954,Z4604,Z954,Z954⟩,⟨Z1729,(R (R Z5626 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2598,Z6964,Z2598,Z2598⟩⟩,⟨⟨Z175,Z3776,Z7749,Z175⟩,⟨Z1122,(R (R Z5243 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1948,(R Z5717 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z7120,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z4165,(R (R Z7852 u64 64) u128 128),Z464⟩,⟨(R u57 Z1244 57),Z5417,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2215 u59 59),Z5868,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u57 Z2917 57),Z7246,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1444,(R Z5534 u103 103),Z1444,Z1444⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3337,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7635,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4688,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R (R Z5642 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2649,(R Z6997 u110 110),Z2649,Z2649⟩⟩,⟨⟨(R Z249 u14 14),Z3808,(R (R Z7786 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1141,Z5284,Z1141,Z1141⟩,⟨Z2033,(R Z5749 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2760 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4220,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1326,(R (R Z5441 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2250,Z6463,Z2250,Z2250⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7266,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4453 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5560,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u15 Z2417 15),(R Z6874 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3385,(R Z7457 u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z5660 u102 102) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,Z7019,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z335 4),Z3860,Z7806,(R u4 Z335 4)⟩,⟨Z1172,Z5332,Z1172,Z1172⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5780 u106 106),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2818 53),Z7183,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1364 u59 59),(R Z5472 u106 106),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R Z2291 u106 106),(R (R (R Z6697 u64 64) u110 110) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u123 Z3086 123),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4472 u102 102) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1545 78),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2455,Z6907,Z2455,Z2455⟩,⟨Z3472,(R Z7484 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3732,(R Z7719 u110 110),(R u68 Z159 68)⟩,⟨Z1087,(R Z5156 u106 106),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R Z5691 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2714,Z7048,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z373 68),Z3885,(R (R Z7832 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R Z5361 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2154,Z5814,Z2154,Z2154⟩,⟨(R Z2881 u64 64),Z7208,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4348,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1404,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1404,Z1404⟩,⟨(R (R Z2345 u110 110) u125 125),Z6749,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7343,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z901,(R Z4534 u103 103),Z901,Z901⟩,⟨Z1594,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1594,Z1594⟩,⟨Z2498,(R Z6928 u110 110),Z2498,Z2498⟩,⟨Z3548,Z7540,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,Z7598,(R u1 Z12 1)⟩,⟨Z966,Z4620,Z966,Z966⟩,⟨Z1738,(R (R Z5630 u32 32) u96 96),Z1738,Z1738⟩,⟨(R (R Z2608 u113 113) u122 122),Z6973,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨(R u1 Z182 1),Z3783,(R (R Z7758 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1126,(R Z5254 u102 102),Z1126,Z1126⟩,⟨Z1982,(R Z5722 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2741 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4173,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1290,Z5428,Z1290,Z1290⟩,⟨Z2224,Z6065,Z2224,Z2224⟩,⟨(R u57 Z2928 57),Z7252,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4437 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1450,(R Z5539 u103 103),Z1450,Z1450⟩,⟨(R u15 Z2405 15),Z6836,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3352,Z7425,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7655,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1814 u103 103),(R (R Z5646 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z7003,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z256 78),Z3827,(R Z7792 u110 110),(R u78 Z256 78)⟩,⟨Z1155,Z5298,Z1155,Z1155⟩,⟨Z2039,(R Z5753 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2780 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4240,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5452 u102 102),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2266,Z6509,Z2266,Z2266⟩,⟨(R u123 (R u121 Z3036 121) 123),(R (R Z7271 u64 64) u128 128),(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4457 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1507,Z5573,Z1507,Z1507⟩,⟨(R u15 Z2421 15),(R (R Z6882 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3713,Z7694,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R (R Z5665 u102 102) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,(R (R Z7026 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R Z7812 u110 110),(R u4 Z345 4)⟩,⟨Z1177,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5784 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4310,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u123 Z1374 123),Z5483,(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨(R (R Z3104 u122 122) u128 128),Z7295,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z864,(R Z4491 u102 102),Z864,Z864⟩,⟨Z1564,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1564,Z1564⟩,⟨Z2461,Z6911,Z2461,Z2461⟩,⟨Z3493,Z7490,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,Z7724,(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5195 u32 32) u96 96),Z1098,Z1098⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5697 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2718,Z7073,Z2718,Z2718⟩⟩,⟨⟨Z384,(R (R Z4138 u32 32) u96 96),(R Z7837 u110 110),Z384⟩,⟨Z1215,(R Z5371 u103 103),Z1215,Z1215⟩,⟨Z2160,Z5822,Z2160,Z2160⟩,⟨Z2895,Z7224,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4370 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1419 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2350,(R (R Z6763 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3211,Z7365,Z3211,Z3211⟩⟩,⟨⟨Z911,(R Z4551 u103 103),Z911,Z911⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5614 u32 32) u96 96) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6935,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3568,(R (R Z7556 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7604 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,Z4644,Z970,Z970⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5634 u32 32) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2613,Z6982,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R (R (R Z7765 u64 64) u110 110) u128 128),(R u65 Z207 65)⟩,⟨Z1130,(R Z5261 u103 103),Z1130,Z1130⟩,⟨Z1990,(R Z5728 u103 103),Z1990,Z1990⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7141 u110 110),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u15 Z505 15),Z4179,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1300,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨(R u123 Z2235 123),(R (R Z6099 u64 64) u128 128),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u57 Z2949 57),Z7257,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4443 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1471,(R Z5547 u106 106),Z1471,Z1471⟩,⟨Z2409,(R Z6852 u110 110),Z2409,Z2409⟩,⟨Z3359,Z7439,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R Z7663 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5650 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2671,(R (R Z7008 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z290 15),Z3833,Z7797,(R u15 Z290 15)⟩,⟨Z1160,Z5304,Z1160,Z1160⟩,⟨Z2052,(R Z5761 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2786 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4252,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,(R Z5456 u103 103),Z1341,Z1341⟩,⟨Z2274,Z6577,Z2274,Z2274⟩,⟨(R u123 (R u121 Z3040 121) 123),(R (R Z7277 u64 64) u128 128),(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4461 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1531,Z5586,Z1531,Z1531⟩,⟨Z2439,Z6892,Z2439,Z2439⟩,⟨Z3424,Z7469,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3721,(R (R Z7704 u64 64) u128 128),(R u4 Z143 4)⟩,⟨(R u117 Z1065 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R (R Z5671 u102 102) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,(R Z7031 u110 110),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R Z7819 u110 110),(R u4 Z352 4)⟩,⟨Z1181,(R (R Z5346 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2138,Z5792,Z2138,Z2138⟩,⟨(R u117 Z2843 117),Z7193,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4320 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2316,Z6726,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7301,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z885,(R Z4508 u102 102),Z885,Z885⟩,⟨Z1568,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1568,Z1568⟩,⟨Z2469,Z6917,Z2469,Z2469⟩,⟨Z3527,(R Z7508 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3746,(R (R Z7731 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5222 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1937,(R Z5704 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7079,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4142 u102 102),(R (R Z7842 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5380 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,Z5835,Z2194,Z2194⟩,⟨Z2904,(R Z7234 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1424,(R (R Z5518 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2356,Z6787,Z2356,Z2356⟩,⟨(R Z3235 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z917,(R Z4567 u106 106),Z917,Z917⟩,⟨Z1659,(R (R Z5618 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R (R Z7565 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7626 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4679,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1776,(R (R Z5638 u32 32) u96 96),Z1776,Z1776⟩,⟨(R Z2639 u59 59),(R Z6988 u110 110),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,Z7771,(R u65 Z214 65)⟩,⟨Z1135,(R Z5267 u103 103),Z1135,Z1135⟩,⟨Z2003,(R Z5736 u103 103),Z2003,Z2003⟩,⟨(R u53 Z2756 53),Z7147,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4202 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1311,(R (R Z5437 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2244,Z6377,Z2244,Z2244⟩,⟨(R u57 Z2953 57),(R Z7261 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4448 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,Z5555,Z1487,Z1487⟩,⟨Z2413,(R (R Z6862 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3376,(R (R Z7452 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3688,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5089 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R (R Z5655 u102 102) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R Z7012 u110 110),Z2677,Z2677⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3841,(R (R Z7802 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1164,Z5319,Z1164,Z1164⟩,⟨Z2073,(R Z5766 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2808 53),Z7179,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4262 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,(R Z5468 u106 106),Z1347,Z1347⟩,⟨Z2285,(R (R Z6649 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3072,(R Z7283 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4465 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1535,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1535,Z1535⟩,⟨(R (R Z2451 u79 79) u103 103),Z6901,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3465,(R (R Z7478 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3726,Z7712,(R u4 Z147 4)⟩,⟨Z1076,(R Z5139 u103 103),Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z5684 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,(R (R Z7036 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z366 68),Z3881,(R (R Z7826 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1198,(R (R Z5350 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2147,Z5796,Z2147,Z2147⟩,⟨Z2865,(R Z7198 u110 110),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z634 78),Z4336,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1388 u89 89),Z5506,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2321,Z6742,Z2321,Z2321⟩,⟨(R Z3181 u64 64),(R (R Z7306 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z892,(R Z4518 u103 103),Z892,Z892⟩,⟨(R u15 Z1572 15),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2478 u64 64),Z6924,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3540,Z7520,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,Z7738,(R u68 Z171 68)⟩,⟨Z1116,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1116,Z1116⟩,⟨Z1942,(R (R Z5708 u103 103) u106 106),Z1942,Z1942⟩,⟨(R u53 Z2728 53),Z7098,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z440,Z4153,(R (R Z7848 u64 64) u128 128),Z440⟩,⟨(R Z1233 u96 96),Z5405,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R Z2909 u128 128),Z7241,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1436,(R Z5530 u102 102),Z1436,Z1436⟩,⟨Z2365,Z6800,Z2365,Z2365⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z942,Z4598,Z942,Z942⟩,⟨(R u65 Z1692 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R (R Z6945 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3586,Z7576,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7587 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z958,Z4606,Z958,Z958⟩,⟨Z1734,(R (R Z5627 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2599,Z6965,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z176 1),Z3778,Z7751,(R u1 Z176 1)⟩,⟨Z1123,(R (R Z5244 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1949,(R Z5718 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z7123,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4167,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z5871,Z2220,Z2220⟩,⟨(R u57 Z2918 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4433 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1445 u96 96),(R Z5535 u103 103),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2402,(R Z6825 u110 110),Z2402,Z2402⟩,⟨Z3339,(R (R Z7396 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7641,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4700,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R (R Z5643 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2658,Z6998,Z2658,Z2658⟩⟩,⟨⟨(R Z250 u14 14),Z3809,(R Z7787 u110 110),(R Z250 u14 14)⟩,⟨Z1146,Z5290,Z1146,Z1146⟩,⟨Z2034,(R Z5750 u103 103),Z2034,Z2034⟩,⟨(R u53 Z2761 53),(R Z7159 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z4224,Z546,Z546⟩,⟨Z1328,(R (R Z5442 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2254,(R (R Z6489 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7267,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4454 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5562,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2418,(R (R Z6877 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3412,Z7458,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,Z7689,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R (R Z5661 u102 102) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z7020,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z339 4),Z3861,(R (R Z7807 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1174,Z5336,Z1174,Z1174⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5781 u106 106),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2819 53),(R Z7184 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4295,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1367 u59 59),Z5473,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R Z2292 u106 106),(R (R Z6705 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u123 Z3087 123),Z7290,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4476 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1546 78),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2456,Z6908,Z2456,Z2456⟩,⟨Z3488,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,Z7720,(R u68 Z160 68)⟩,⟨Z1088,Z5161,Z1088,Z1088⟩,⟨(R u53 Z1885 53),(R Z5692 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,Z7050,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R Z7833 u110 110),(R u68 Z377 68)⟩,⟨Z1209,(R Z5362 u102 102),Z1209,Z1209⟩,⟨Z2157,Z5815,Z2157,Z2157⟩,⟨(R Z2883 u64 64),Z7212,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4352,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1409,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1409,Z1409⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6755,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R (R Z7352 u64 64) u128 128),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z903,(R Z4536 u103 103),Z903,Z903⟩,⟨Z1597,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1597,Z1597⟩,⟨(R (R Z2501 u110 110) u128 128),Z6929,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3550,(R Z7542 u110 110),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3602,Z7599,(R u1 Z14 1)⟩,⟨Z967,Z4632,Z967,Z967⟩,⟨Z1741,(R (R Z5631 u32 32) u96 96),Z1741,Z1741⟩,⟨(R Z2609 u113 113),Z6976,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u1 Z186 1),Z3784,Z7760,(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5258 u103 103) u106 106),Z1127,Z1127⟩,⟨Z1984,(R Z5723 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z7132,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z4174,Z493,Z493⟩,⟨Z1291,Z5430,Z1291,Z1291⟩,⟨(R u123 Z2225 123),Z6077,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7253 u110 110),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4438 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1453,(R Z5540 u103 103),Z1453,Z1453⟩,⟨Z2406,(R (R Z6838 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7656 u110 110),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4718,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5647 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2667,Z7004,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z268 78),Z3828,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u78 Z268 78)⟩,⟨Z1156,Z5299,Z1156,Z1156⟩,⟨Z2044,(R Z5756 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2781 117),(R Z7167 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4244,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5453 u102 102),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2267,(R Z6517 u110 110),Z2267,Z2267⟩,⟨(R u123 (R u121 Z3037 121) 123),(R Z7274 u110 110),(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4458 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1509,Z5582,Z1509,Z1509⟩,⟨Z2428,(R (R Z6883 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3418,(R Z7464 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,Z7695,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R (R Z5668 u102 102) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,(R Z7027 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z5343 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R Z5785 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2833 117),Z7190,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4311,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,Z5484,Z1375,Z1375⟩,⟨Z2299,Z6722,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7296,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z877,(R Z4496 u102 102),Z877,Z877⟩,⟨(R u15 Z1565 15),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2463,(R Z6913 u110 110),Z2463,Z2463⟩,⟨Z3495,Z7492,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,(R (R Z7726 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5209 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1931,(R Z5698 u102 102),Z1931,Z1931⟩,⟨(R u53 Z2721 53),Z7074,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z387,(R (R Z4139 u32 32) u96 96),(R Z7838 u110 110),Z387⟩,⟨Z1218,(R Z5372 u103 103),Z1218,Z1218⟩,⟨Z2161,Z5829,Z2161,Z2161⟩,⟨Z2897,(R (R Z7226 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4372 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1420 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2351,Z6781,Z2351,Z2351⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7366 u110 110),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z913,(R Z4552 u103 103),Z913,Z913⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2505 u128 128),Z6936,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3574,Z7558,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3629,(R (R Z7611 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4658,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5635 u32 32) u96 96),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2623,Z6983,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R (R Z7767 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1131,(R Z5263 u103 103),Z1131,Z1131⟩,⟨Z1995,(R Z5729 u103 103),Z1995,Z1995⟩,⟨Z2753,(R (R Z7144 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z506 15),Z4185,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1302,(R (R Z5434 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2237 u105 105),Z6133,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 Z2950 57),Z7258,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4444 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1472,(R Z5548 u106 106),Z1472,Z1472⟩,⟨(R u15 Z2410 15),(R (R Z6855 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3372,Z7441,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z7009,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z301 15),Z3835,(R Z7799 u110 110),(R u15 Z301 15)⟩,⟨Z1161,Z5311,Z1161,Z1161⟩,⟨Z2053,(R Z5763 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z7173,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4254,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1342,(R Z5461 u103 103),Z1342,Z1342⟩,⟨Z2275,Z6581,Z2275,Z2275⟩,⟨(R u123 (R u121 Z3041 121) 123),(R Z7279 u110 110),(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4462 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u78 Z1532 78),(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2448 u103 103),Z6895,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3425,(R Z7470 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3722,Z7707,(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5673 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,(R Z7032 u110 110),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R (R Z7822 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z5347 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2140,Z5793,Z2140,Z2140⟩,⟨(R u117 Z2845 117),Z7194,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4322 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u123 Z1385 123),Z5499,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2318,Z6728,Z2318,Z2318⟩,⟨Z3158,Z7302,Z3158,Z3158⟩⟩,⟨⟨Z887,(R Z4510 u102 102),Z887,Z887⟩,⟨(R u15 Z1569 15),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,Z6920,Z2472,Z2472⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3749,(R (R Z7732 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1113,(R Z5224 u103 103),Z1113,Z1113⟩,⟨Z1938,(R Z5705 u102 102),Z1938,Z1938⟩,⟨(R u53 Z2725 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4143 u102 102),(R Z7843 u110 110),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5381 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2196,Z5837,Z2196,Z2196⟩,⟨(R Z2906 u128 128),Z7235,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1429,(R (R Z5519 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2359,(R Z6789 u110 110),Z2359,Z2359⟩,⟨(R Z3237 u59 59),(R Z7373 u110 110),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z935,(R Z4572 u106 106),Z935,Z935⟩,⟨(R u1 Z1663 1),(R (R Z5619 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6941,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3582,(R (R Z7566 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1777,(R (R Z5639 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2645,Z6989,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R (R Z7775 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1136,(R Z5276 u106 106),Z1136,Z1136⟩,⟨Z2030,(R Z5737 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z7149,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4204 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1312,(R (R Z5438 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2245,Z6425,Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z7262,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4449 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5556,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u15 Z2414 15),(R (R Z6868 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3378,Z7453,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z5102 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R (R Z5656 u102 102) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z7013,Z2678,Z2678⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3854,Z7803,(R (R Z332 u79 79) u103 103)⟩,⟨Z1165,Z5321,Z1165,Z1165⟩,⟨Z2076,(R Z5772 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2809 53),Z7180,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4263 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R Z5469 u106 106),Z1349,Z1349⟩,⟨Z2287,Z6661,Z2287,Z2287⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4466 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1536 78),(R (R (R Z5591 u32 32) u96 96) u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6902,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3467,(R Z7479 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,Z7713,(R u4 Z154 4)⟩,⟨Z1079,(R Z5142 u103 103),Z1079,Z1079⟩,⟨Z1865,(R Z5685 u102 102),Z1865,Z1865⟩,⟨Z2709,Z7038,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z367 68),Z3882,(R Z7827 u110 110),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2148,Z5801,Z2148,Z2148⟩,⟨Z2866,Z7199,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z635 78),Z4340,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨Z2336,Z6743,Z2336,Z2336⟩,⟨Z3183,Z7334,Z3183,Z3183⟩⟩,⟨⟨Z895,(R Z4520 u103 103),Z895,Z895⟩,⟨(R u15 Z1573 15),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2485,Z6925,Z2485,Z2485⟩,⟨Z3543,(R (R Z7521 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3762,(R (R Z7740 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1117,(R (R Z5238 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1945,(R (R Z5712 u103 103) u106 106),Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z7109,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z450,Z4156,(R Z7849 u110 110),Z450⟩,⟨(R Z1234 u96 96),Z5406,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2210 u59 59),Z5860,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z2910 u128 128),Z7242,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1441 u96 96),(R Z5531 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2370 u14 14),(R (R Z6805 u64 64) u128 128),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3317,(R Z7388 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z944,Z4599,Z944,Z944⟩,⟨(R u65 Z1698 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,⟨Z3589,(R (R Z7577 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32942 ok32942)
