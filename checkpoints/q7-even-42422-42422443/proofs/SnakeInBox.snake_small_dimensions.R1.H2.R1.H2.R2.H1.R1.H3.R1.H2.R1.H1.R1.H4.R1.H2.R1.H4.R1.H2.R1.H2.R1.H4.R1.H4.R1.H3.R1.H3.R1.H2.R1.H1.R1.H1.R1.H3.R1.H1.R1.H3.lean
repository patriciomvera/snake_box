import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1153035863883120662) (lf 90117)) (node (lf 158336117121040) (lf 100064618463286) (lf 158336117121040) (lf 158336117121040)) (node (lf 1135011022429913260) (lf 139650057355316) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332689952801) (lf 15234875406) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646761) (lf 3522869) (lf 7231952430489609371686) (lf 1646761)) (node (lf 11879653541) (lf 16912539772) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 12483231802) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909411) (lf 1022439172210409508) (lf 909411) (lf 909411))) (node (node (lf 5570207763) (lf 3318163) (lf 1153035866970128452) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 119855828107354) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 138553766936676) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886961) (lf 140750776721478) (lf 17248886961) (lf 17248886961))) (node (node (lf 50031738707979) (lf 837764097616855084) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091763) (lf 963864886311043116) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 1026937271326900308) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 6936804512115580141582) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3326223) (lf 1153012774809681952) (lf 1597575)) (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325175) (lf 1026919677798645812) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 140754333892628) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3309885) (lf 1153043561538371622) (lf 13624270987)) (node (lf 12550774955) (lf 1135019265209892940) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 9298185936127558189114) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022418282294476848) (lf 1958059) (lf 1958059))) (node (node (lf 10182981044251920580612) (lf 3260777) (lf 8191327260602071187536) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 125353386246244) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 954875277631717452) (lf 14698586323) (lf 14698586323)) (node (lf 1007667) (lf 15235530846) (lf 1007667) (lf 1007667))) (node (node (lf 12550627467) (lf 810743599364210734) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 837765193437495342) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 1135024762164019286) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 122055320911886) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3277083) (lf 118757993938976) (lf 1613957)) (node (lf 56628540153895) (lf 1089614) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042054213) (lf 12214796342) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022408385213284378) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 3375437) (lf 7969876246530466807864) (lf 43433863553039)) (node (lf 90673421238057828838834188) (lf 139646903238734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981896882577490058) (lf 15435874382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941709) (lf 972878682836893752) (lf 1941709) (lf 1941709))) (node (node (lf 10256777044238822162438) (lf 3375481) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538930286629) (lf 1144052852877934716) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308434414017740820) (lf 9372081008709192351820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 82472767504396) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690892) (lf 837768495663366196) (lf 103364831690892) (lf 103364831690892)) (node (lf 33539064487963) (lf 963865983540903982) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909840411) (lf 9372081021903331885156) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606975724) (lf 1153025968144105492) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 598041) (lf 3375405) (lf 7969840206738331500580) (lf 598041)) (node (lf 8486322024707295297670) (lf 786439) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 981884782378696758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 1022431475360464928) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088337) (lf 3539285) (lf 8191237177614407335996) (lf 5436088337)) (node (lf 34637770743823) (lf 117656670437462) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062962225558880396) (lf 14362280022) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 972881979761164350) (lf 2089199) (lf 2089199))) (node (node (lf 5972893717) (lf 3359103) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 126455380754476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317923927) (lf 126451891093582) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980549845) (lf 104463000387596) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966546575) (lf 963869285364187188) (lf 14966546575) (lf 14966546575)) (node (lf 1548349) (lf 8412535051706494795828) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 1022435872064864268) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310257855) (lf 1153012774138593302) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 127553416003606) (lf 286731)) (node (lf 2617548835) (lf 981884783251111990) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 8412634130898297126964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315872) (lf 1022405086275698708) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812045835) (lf 3178809) (lf 8560118003799113007142) (lf 1812045835)) (node (lf 15637815465) (lf 17046757502) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 981886979388588090) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1022418281623388198) (lf 811083) (lf 811083))) (node (node (lf 10403094675) (lf 3490145) (lf 17181474884) (lf 10403094675)) (node (lf 26941189365801) (lf 125351037239303) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502259728) (lf 139653412798566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153052362330144944) (lf 1022439175163199568) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1270064576834265098) (lf 918828890909671468) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717107859607) (lf 9371927868729675431980) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9371981933915436531796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1153022669206519822) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3277077) (lf 7674674284960909033504) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 102263507501114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 1035926878395613236) (lf 5570601027) (lf 5570601027)) (node (lf 64328477483077) (lf 1022408384944848918) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 1155085) (lf 3547567) (lf 8191291214212866113584) (lf 1155085)) (node (lf 11745452171) (lf 117656670355534) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 119860458373196) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022435874480783408) (lf 2056363) (lf 2056363))) (node (node (lf 12147925139) (lf 3391851) (lf 17181573200) (lf 12147925139)) (node (lf 12550840499) (lf 1144039658738401380) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 9298113888429124780108) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 2097403) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 11678031918) (lf 10805797005) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 11677581358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 1144034160576036954) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 1153006176934510612) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3277089) (lf 17181179936) (lf 319495)) (node (lf 88859811084653856798556166) (lf 14228168788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 918834387595395126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745239183) (lf 3440975) (lf 1153030368606601272) (lf 11745239183)) (node (lf 103915728511117) (lf 981901276059746388) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 117661971955796) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1022439173552586808) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 3473785) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593337380) (lf 810742496161595436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1026938369496236110) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 1153009474932572172) (lf 2007157) (lf 2007157))) (node (node (lf 10805797007) (lf 12080021511) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124558541550600218) (lf 7896161322331974303790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1022395190134030348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548161054703804) (lf 118757188632596) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1253511) (lf 3408175) (lf 104464611000356) (lf 1253511)) (node (lf 3825541159) (lf 15301640199) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 8486529194683838267446) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196222757233557544) (lf 1044959918857977888) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11879456911) (lf 3473751) (lf 17181409340) (lf 11879456911)) (node (lf 97318524510351) (lf 1035945570965700694) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806791) (lf 125358956118106) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718383) (lf 140750239850558) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 8043699245025388494892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 8412679184486756958292) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 118756651761676) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966841495) (lf 1035926879268028468) (lf 14966841495) (lf 14966841495)) (node (lf 68723570810925) (lf 837768493180338228) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 1022398488803180558) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099197104318) (lf 101165136543766) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 8191102050933888303130) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1026920779659116598) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 1135006070466002996) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 1022420479438716948) (lf 1859683) (lf 1859683))) (node (node (lf 2885804043) (lf 3326265) (lf 1153025969352065062) (lf 2885804043)) (node (lf 3154485291) (lf 963882479369502796) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 954865382027067450) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022431475763118118) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 3424613) (lf 118760544075846) (lf 12013723795)) (node (lf 11879702701) (lf 138547391594592) (lf 11879702701) (lf 11879702701)) (node (lf 114912656949392) (lf 963882476215320652) (lf 114912656949392) (lf 114912656949392)) (node (lf 1153051262549885104) (lf 14496325720) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1794203) (lf 963864887183458348) (lf 1794203) (lf 1794203)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9298140915524447191126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 7969885230639977381902) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1089541) (lf 3211543) (lf 7674701306558673305632) (lf 1089541)) (node (lf 125906229469349) (lf 963872583764852794) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 112162400469046) (lf 14161584323) (lf 14161584323)) (node (lf 107598678058756990325784612) (lf 1022431474689376278) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 11610988683) (lf 3195205) (lf 17181311024) (lf 11610988683)) (node (lf 1417261) (lf 8926265422) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 13691191372) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295441557) (lf 3482023) (lf 127557845188696) (lf 14295441557)) (node (lf 12282388643) (lf 1135033558995271782) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 981896877006602316) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 140753059471464) (lf 2007251) (lf 2007251))) (node (node (lf 12684845197) (lf 963865986829303854) (lf 12684845197) (lf 12684845197)) (node (lf 101717040857256) (lf 11677728814) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311374647496) (lf 9298194960918998990938) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072701) (lf 1153011674492731412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3195173) (lf 7231916400593078714404) (lf 1368199)) (node (lf 127005875314855) (lf 14362386518) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 954863183003811894) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140973581) (lf 3244369) (lf 1153035866164822072) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 1035944471588290644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 126458065109076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1022425979681292348) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 837764093925867564) (lf 103916265447603) (lf 103916265447603)) (node (lf 972894631594852500) (lf 1144031961552699470) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131061) (lf 1153012773467504652) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819112087) (lf 918833285130780679) (lf 12819112087) (lf 12819112087)) (node (lf 105016045559963) (lf 963865985822670894) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126021967331868874) (lf 1022405085738827788) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902398014) (lf 1153043560330412052) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1253509) (lf 3244337) (lf 1153030367264423972) (lf 1253509)) (node (lf 7046766629) (lf 15436144742) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1022418281489170468) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940557) (lf 3277145) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 131404458762415) (lf 1135024762768031830) (lf 131404458762415) (lf 131404458762415)) (node (lf 43435743043599) (lf 139652607492186) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248936145) (lf 999906876060319812) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805780629) (lf 100064618266629) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 94564443078700) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 9371909876321398472788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 1153049057351761932) (lf 8121147479) (lf 8121147479))) (node (node (lf 999903581619568790) (lf 1144013270325116980) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 139100906021045) (lf 116560312827956) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932668993614) (lf 1022407284896333838) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162371) (lf 104463671476246) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 118757591285786) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1135007170581987382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 9371900851529957670964) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 15234924564) (lf 811043) (lf 811043))) (node (node (lf 11476770955) (lf 3473723) (lf 8191327237512327004198) (lf 11476770955)) (node (lf 3154468899) (lf 1035940073407561804) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 9298122885732774887482) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1022439172344627238) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 3359079) (lf 17181491270) (lf 1220629)) (node (lf 11879686289) (lf 139647037456480) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 112158239735884) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 14698111115) (lf 1035922481221517356) (lf 14698111115) (lf 14698111115)) (node (lf 1515577) (lf 819750794927980590) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1144031961552781398) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466033208) (lf 1153035863346249742) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 565253) (lf 3326231) (lf 107762877497376) (lf 565253)) (node (lf 8412526037914533249156) (lf 1144016568994218042) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 119858981978166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1044959918186889238) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13758505101) (lf 3162439) (lf 1153024871048380472) (lf 13758505101)) (node (lf 33538393350157) (lf 126452763508814) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 14362001486) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 1022425979412856888) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256632912558071889926) (lf 3473779) (lf 127558247841886) (lf 10256632912558071889926)) (node (lf 6863008549520194945170) (lf 139646433427463) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 1026932873280389196) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1152999579327774732) (lf 2023635) (lf 2023635))) (node (node (lf 12684796045) (lf 95666438078510) (lf 12684796045) (lf 12684796045)) (node (lf 101716906541208) (lf 138550143057966) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 1144040757645852768) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690684) (lf 101165002326036) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 204817) (lf 3211559) (lf 7969822192339821985828) (lf 204817)) (node (lf 6715398561535624495238) (lf 14630469639) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377215173) (lf 8486466144289054965814) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 1022420480244023328) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3391829) (lf 127555697705016) (lf 2214731789)) (node (lf 34637904994343) (lf 1144030862511161428) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697860) (lf 119861129461846) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735119) (lf 1022439173821022268) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 3441021) (lf 3825410071) (lf 3825410071)) (node (lf 134702859493557) (lf 117659287601196) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098997070629994644) (lf 1144034160575987790) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7852564565) (lf 8191183108030599725068) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966841505) (lf 98965106835508) (lf 14966841505) (lf 14966841505)) (node (lf 9224227824150620029082) (lf 1135002771931267118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1022420478901846028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953183) (lf 90170020102166) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1384593) (lf 3391797) (lf 127554355527716) (lf 1384593)) (node (lf 11342766245) (lf 1106040) (lf 11342766245) (lf 11342766245)) (node (lf 963880284776317062) (lf 119859250413626) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3473755) (lf 1153040264614051902) (lf 1204243)) (node (lf 131403384938639) (lf 119855693693018) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 16912449632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919761) (lf 1022435875957178438) (lf 17248919761) (lf 17248919761))) (node (node (lf 14563942553) (lf 783720902088310828) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 7896161321232462676012) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 1035944469373648980) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 1153006176531857422) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 12214902838) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 125356405981236) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1022421578547707918) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 7969885235038023893014) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 118757322850326) (lf 90119)) (node (lf 1297089471455625232) (lf 954863182198259717) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 918833285265195060) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1044959917650018318) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7379454317793767374980) (lf 3408183) (lf 7674674288259443916838) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 17046683653) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 1044959919126413348) (lf 1007727) (lf 1007727))) (node (node (lf 1812127763) (lf 3375457) (lf 118760409858116) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1135026961925505114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412305) (lf 139653278580836) (lf 53331750412305) (lf 53331750412305)) (node (lf 15638077617) (lf 140754334302278) (lf 15638077617) (lf 15638077617))) (node (node (lf 1270046982567772170) (lf 11543085061) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015777091751) (lf 9298122878036193493036) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 9298185950421209350228) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 7305739393590442262542) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204363) (lf 3178773) (lf 7674638256163890004000) (lf 1204363)) (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1135006070466150452) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3162431) (lf 8191201142220318539824) (lf 11476885643)) (node (lf 11611234443) (lf 1144026464464650316) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 13690847308) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022421580829409328) (lf 1859787) (lf 1859787))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 1153040265822011472) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 1135032459349426276) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 8412670172889455689804) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 15571116136) (lf 811091) (lf 811091))) (node (node (lf 14698111115) (lf 810743599498428462) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 8043618181331607306286) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 1144031961552978006) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 17181032462) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3178785) (lf 1153040262600785952) (lf 1105927)) (node (lf 30239724199971) (lf 638983) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042086981) (lf 138550679928886) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427989127239) (lf 1022418280818081818) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 107764488110136) (lf 9961448974183116652550)) (node (lf 90673421238059478307602444) (lf 139647037456462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 983118) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 12348842040) (lf 1941677) (lf 1941677))) (node (node (lf 12282175639) (lf 3408249) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286613) (lf 95669054717996) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486509076) (lf 963886874261880910) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 1153003977374351372) (lf 1859763) (lf 1859763))) (node (node (lf 103364428988556) (lf 837768495797583924) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638576115739) (lf 981880382318821422) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002698) (lf 1135033558257041510) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345131196) (lf 107762072190996) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 103365099356196) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1106016) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9371927874227233570870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 1022435873407041568) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 3359063) (lf 114361826410556) (lf 5436219409)) (node (lf 34637770711055) (lf 117656804655190) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027648652) (lf 138552827412566) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958063) (lf 1022435875420307518) (lf 1958063) (lf 1958063))) (node (node (lf 3825475609) (lf 3383707) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 11543707692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1144040757645852750) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 7969885229540465754124) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966841499) (lf 981883683739484212) (lf 14966841499) (lf 14966841499)) (node (lf 33539064504365) (lf 9371765743541136310324) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001999) (lf 15234859020) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099734106334) (lf 96767089967126) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 17181098006) (lf 548875)) (node (lf 2886000675) (lf 981884783385329718) (lf 2886000675) (lf 2886000675)) (node (lf 69823216672815) (lf 9371864822732938641460) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 1022407285298987028) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 2885787659) (lf 3227961) (lf 1153022670817132582) (lf 2885787659)) (node (lf 15637881001) (lf 112159112151116) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 1026922976333381690) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3514795) (lf 1153049061109858372) (lf 12013707411)) (node (lf 1369121227842846736) (lf 125353386082400) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396644407632368042000) (lf 16912449656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469257216176) (lf 1044959922079203408) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1269907) (lf 94566926106668) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 1135001672419639340) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1135023662652391508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 7969849201842958352398) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 3293461) (lf 7969822190140798730272) (lf 1597587)) (node (lf 99517413499043) (lf 102259816349703) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 9371981916323250487348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139018789) (lf 1022413882503069718) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 3359043) (lf 1153035865627951152) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 117656804573262) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 13690994764) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 15235153968) (lf 1663147) (lf 1663147))) (node (node (lf 14295408787) (lf 3457387) (lf 1153043564356943952) (lf 14295408787)) (node (lf 12148170915) (lf 126452897874022) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 963882478497087564) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1044959923018727518) (lf 2023669) (lf 2023669))) (node (node (lf 12684894363) (lf 11678048302) (lf 12684894363) (lf 12684894363)) (node (lf 101717107974313) (lf 116559910174766) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297449857048) (lf 8486529214475047567450) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089211) (lf 6493992585651732906004) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3293473) (lf 6789149506826970382372) (lf 581639)) (node (lf 88859811120682653817520134) (lf 14227767303) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342723) (lf 981884780365332534) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563297027211302) (lf 1022435873004388378) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11745222795) (lf 3457359) (lf 7969930289725995352120) (lf 11745222795)) (node (lf 6936768500368374268044) (lf 116557158809684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 119860995244116) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 1044959920468590648) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 810742497369554988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 1035945568885194830) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389599349) (lf 6493992581253686394892) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819112091) (lf 12080701492) (lf 12819112091) (lf 12819112091)) (node (lf 94905178115550791936065562) (lf 954858786567913518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1022398488668962828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 1153040261795479572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3457327) (lf 1153025969217847332) (lf 1384583)) (node (lf 7046766631) (lf 15301927012) (lf 7046766631) (lf 7046766631)) (node (lf 56630151012419) (lf 1035927977907241014) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257893) (lf 140752723378208) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940559) (lf 3490135) (lf 8560289152679581302844) (lf 14026940559)) (node (lf 105015240155303) (lf 1035945571099918422) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 126458467762266) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936169) (lf 140754334236734) (lf 17248936169) (lf 17248936169))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 918828888426643500) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8486466160781729382484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1153040261258608652) (lf 2023543) (lf 2023543))) (node (node (lf 14966841487) (lf 1035926879402246196) (lf 14966841487) (lf 14966841487)) (node (lf 1423171021246464044) (lf 9371783757939645825076) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825364451415) (lf 1022399588314824718) (lf 69825364451415) (lf 69825364451415)) (node (lf 9408965512754617893054) (lf 1153022669743390742) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 8191183115727181119514) (lf 1138821)) (node (lf 11476983971) (lf 1035927978779656246) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 1144013269854961716) (lf 12819325111) (lf 12819325111)) (node (lf 827491) (lf 1022425976996937748) (lf 827491) (lf 827491))) (node (node (lf 5033385995) (lf 3359035) (lf 8191246172719034187814) (lf 5033385995)) (node (lf 3020251171) (lf 981896878013235276) (lf 3020251171) (lf 3020251171)) (node (lf 5973352521) (lf 954865383637680186) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1022435873809694758) (lf 1941731) (lf 1941731))) (node (node (lf 14161207443) (lf 3457381) (lf 8191327255104513048646) (lf 14161207443)) (node (lf 11879702697) (lf 138547525812320) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 981896874993238092) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 15235481688) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 963864887317676076) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 810743596881182766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 9371927891819419615318) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 108861181181966) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 106501) (lf 3227927) (lf 7969849211738563002400) (lf 106501)) (node (lf 125906229502117) (lf 981886982274367546) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 12214452278) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758472331) (lf 3227973) (lf 7305757431078695960632) (lf 13758472331)) (node (lf 33538124898341) (lf 9060483150) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 855785090914435128) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295670933) (lf 3359091) (lf 17181638744) (lf 14295670933)) (node (lf 12282388627) (lf 1144040758115811430) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 1026932871938179148) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 140754334580840) (lf 2007219) (lf 2007219))) (node (node (lf 10805747853) (lf 981880385204600878) (lf 10805747853) (lf 10805747853)) (node (lf 101717040857240) (lf 125356003328046) (lf 101717040857240) (lf 101717040857240)) (node (lf 977398781112287384) (lf 1135026961187274842) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065756268) (lf 6789149498030877360148) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1630343) (lf 3260709) (lf 8191147092427720228900) (lf 1630343)) (node (lf 100617059360931) (lf 14362001415) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377182403) (lf 8486457137089800208438) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 1022408385615937568) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731791) (lf 3260753) (lf 118759604551736) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 116557159006292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 14228062292) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1022431477239513148) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 112161729380396) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070630109332) (lf 1026940568519524430) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566565) (lf 8191147079233580695564) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966595735) (lf 918833289090400308) (lf 14966595735) (lf 14966595735)) (node (lf 105015911276715) (lf 9298122879135705120814) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868826) (lf 1022407284762116108) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544365527102) (lf 1153006177068728342) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1384581) (lf 3260721) (lf 1153035864822644772) (lf 1384581)) (node (lf 3825606697) (lf 983045) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 12482887738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 1022420480512458788) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879587985) (lf 3359067) (lf 8191291221909447508030) (lf 11879587985)) (node (lf 105015105904807) (lf 1135024762902249558) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104501263) (lf 15301640288) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040730801) (lf 1044959921273897028) (lf 16040730801) (lf 16040730801))) (node (node (lf 12416393365) (lf 1105925) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 1026915279751987244) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 981901273442500692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 81373390077966) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581619568782) (lf 1144013270459334708) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12685107373) (lf 117659824472116) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612375) (lf 1022408384407977998) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 1153025968278323222) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1153040262198132762) (lf 1138823)) (node (lf 1351717) (lf 1135007170716205110) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 963869284357554228) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1022439171136667668) (lf 1876195) (lf 1876195))) (node (node (lf 13624254603) (lf 3506491) (lf 1153040263003439142) (lf 13624254603)) (node (lf 3959808043) (lf 1035940073541779532) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9298140900131284402234) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1044959919260631078) (lf 1958115) (lf 1958115))) (node (node (lf 46732801122323) (lf 3408231) (lf 1153043563685855302) (lf 46732801122323)) (node (lf 797232803100295312) (lf 1035953267547095140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 1135019264605536332) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 140751984681048) (lf 974947) (lf 974947))) (node (node (lf 14698373275) (lf 1035922481355735084) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 8043600166933097791534) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 8486529212276024311894) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 118756785979406) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1155205) (lf 3162395) (lf 1153030366995988512) (lf 1155205)) (node (lf 8412526040113556504708) (lf 13691297868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 12214599734) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 140752723296278) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758734477) (lf 3227975) (lf 7674701319752812838968) (lf 13758734477)) (node (lf 33538124849165) (lf 8926462030) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 14630469710) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 17181687902) (lf 10256777027746147745798)) (node (lf 1482805) (lf 1144052852273938437) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 1035940072535146572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 846764701211852940) (lf 1135002772669693998) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1531963) (lf 139649654702126) (lf 1531963) (lf 1531963)) (node (lf 119311240331416) (lf 139646433427552) (lf 119311240331416) (lf 119311240331416)) (node (lf 14020088513050675347516) (lf 1153022669609173012) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335889) (lf 3227943) (lf 101166076067876) (lf 335889)) (node (lf 8486285992611741450374) (lf 14630838362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 963870383869182006) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1022421579755667488) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3424597) (lf 17181376568) (lf 3288473613)) (node (lf 26941189316623) (lf 1144030862645379156) (lf 26941189316623) (lf 26941189316623)) (node (lf 936861435992506508) (lf 14362083414) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735087) (lf 1044959920737026108) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 3473789) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 119858310889516) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 138546787385422) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 1153022669072302092) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819062935) (lf 954862085975212084) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150619963546) (lf 100067638165556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1022421578413490188) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 1153011674626949142) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1646737) (lf 3424565) (lf 17181212708) (lf 1646737)) (node (lf 11879653543) (lf 16912449541) (lf 11879653543) (lf 11879653543)) (node (lf 1035937878814244998) (lf 12483035194) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007725) (lf 1022431475628900388) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 3490139) (lf 122058542137406) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 119855827910746) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 17046683744) (lf 1712209) (lf 1712209)) (node (lf 17248919729) (lf 15235334214) (lf 17248919729) (lf 17248919729))) (node (node (lf 14564139161) (lf 783720902222528556) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 8412670155297269645356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 1135023662652194900) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 1153009475066789902) (lf 7986798679) (lf 7986798679))) (node (node (lf 158331889188880) (lf 12214919222) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100905971885) (lf 126455917625396) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943790294) (lf 1022425976594284558) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 108861718052886) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 1153040261929697302) (lf 548871)) (node (lf 1319065) (lf 954863185486839862) (lf 1319065) (lf 1319065)) (node (lf 34638576148527) (lf 8043699249423435006004) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 140752723230734) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3424567) (lf 101166210285606) (lf 1138699)) (node (lf 15637749925) (lf 17046741118) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 140752723410980) (lf 909387) (lf 909387))) (node (node (lf 5570256915) (lf 3408225) (lf 8560262135479863541828) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 1144034161046044762) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 15436021862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248690353) (lf 1022435876628267088) (lf 17248690353) (lf 17248690353))) (node (node (lf 1270064574753816586) (lf 11543814188) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015777091735) (lf 981879283209945132) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1035944470581657684) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 7674674275065304383502) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335435) (lf 3195157) (lf 7969786161343779700768) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 1144013269855109172) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 59930430971973) (lf 1022405086409916438) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13624369291) (lf 3309887) (lf 104465416306736) (lf 13624369291)) (node (lf 11745452195) (lf 116557158711374) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 116561923440716) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1022425978875985968) (lf 1859755) (lf 1859755))) (node (node (lf 10182981059645284720644) (lf 3342697) (lf 122059750096976) (lf 10182981059645284720644)) (node (lf 3959840787) (lf 1135032459483644004) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 8486457149184428113996) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 2097251) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 819750798753185838) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 837765196256067630) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 1026940568519573594) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 1153043559927758862) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3211553) (lf 122056528871456) (lf 122887)) (node (lf 56628540203047) (lf 1105998) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 139650191573046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1022420479841370138) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961593089371192508422) (lf 3490125) (lf 7674737348549831868472) (lf 9961593089371192508422)) (node (lf 103915728511141) (lf 963886877416013908) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 16912449614) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 15235219512) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 116556286296142) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 1153006176397639692) (lf 1728691) (lf 1728691))) (node (node (lf 103364831641740) (lf 12080021509) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178124558541550665770) (lf 95665565319214) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 9372081023002843512934) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153060609606975676) (lf 7969885233938512265236) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1106053) (lf 3457325) (lf 8191201135623248773156) (lf 1106053)) (node (lf 2751782949) (lf 15301640197) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1135007169977778230) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 15235022880) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731956877) (lf 3408215) (lf 118759872987196) (lf 9731956877)) (node (lf 91277957943850287122169894) (lf 1026938371710943318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 139652339056726) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 15235268670) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 3408255) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1144052852273938510) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 1153030365653811212) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819030159) (lf 981883683873701940) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860085) (lf 102266661453876) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1022439170599796748) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 6936804516513626652694) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 1153043560464629782) (lf 286739)) (node (lf 11208532131) (lf 100064618610742) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 98962489589812) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12986944728738332016672) (lf 1022408384810631188) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5033271307) (lf 3277113) (lf 7674701309857208188966) (lf 5033271307)) (node (lf 8560118009301034123428) (lf 112159246368844) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416069) (lf 102262635085882) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3375461) (lf 114362497499206) (lf 14161191059)) (node (lf 1369121227708629008) (lf 126452763508832) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432137) (lf 17046683768) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362329948336) (lf 140751447810128) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1269899) (lf 954857687928700972) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 1144008871808598060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1144030862041350228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 104463134605326) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1597603) (lf 3326229) (lf 8191183119025716002848) (lf 1597603)) (node (lf 125905692565667) (lf 954865384510095418) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 1144013269855305780) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797105876965343236) (lf 3490115) (lf 8191327243009885143088) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 119855693643854) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 1022439173015715888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117110136283283) (lf 3506539) (lf 1153049061915164752) (lf 117110136283283)) (node (lf 12148170899) (lf 1135033558861054054) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 981896875395989580) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 140752387334238) (lf 2056437) (lf 2056437))) (node (node (lf 10403094669) (lf 95666437734446) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974297) (lf 117659421818926) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764553) (lf 1026940569861783642) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056411) (lf 7969732111551181389844) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3326241) (lf 1153012775078117412) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 14228185172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907571876035) (lf 1026920777310126134) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 15234973722) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 783705509597364358) (lf 3178833) (lf 114361557975096) (lf 783705509597364358)) (node (lf 8707709976289488486564) (lf 1026937272199315540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 14227865684) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 140749837197368) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568007182266614972436) (lf 100067101294636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 117655797940302) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 6789140486433576091660) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966595739) (lf 918833285130780677) (lf 14966595739) (lf 14966595739)) (node (lf 94905178124557991190806554) (lf 9371900848231422787630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 1022399588180606988) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 122055723565076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1646727) (lf 3178801) (lf 107763145932836) (lf 1646727)) (node (lf 3288670245) (lf 15435874309) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 9371981917422762115126) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 1022408385884373028) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 3178841) (lf 108864402407486) (lf 10805715085)) (node (lf 97318524477583) (lf 117656670634070) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271347279) (lf 14630715482) (lf 61029271347279) (lf 61029271347279)) (node (lf 16040927441) (lf 1022425980218163268) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930803) (lf 8412634126500250615852) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038939215151126) (lf 963886876543598676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 122055186694156) (lf 8523817079) (lf 8523817079))) (node (node (lf 855771900466610318) (lf 98964972961844) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916399665325) (lf 112162266251316) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451407) (lf 1022401787338113038) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067261) (lf 103364159832086) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1153022670011826202) (lf 1204357)) (node (lf 12013854883) (lf 1035927978913873974) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866551) (lf 8412670159695316156468) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 1022431474555158548) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3391803) (lf 1153030367398641702) (lf 9597722763)) (node (lf 3959791659) (lf 112159112298572) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 8043744288718243676218) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 15235072038) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 3506533) (lf 1153040265150922822) (lf 14161240211)) (node (lf 11879702673) (lf 139646903238752) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 112156629123148) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 999917871176597592) (lf 958563) (lf 958563))) (node (node (lf 14698111123) (lf 981879285692973100) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 9371756733043346669614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1026938369496318038) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 1153030365788028942) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 172037) (lf 3277079) (lf 104464342564896) (lf 172037)) (node (lf 6641602578041397330052) (lf 1026922978548154426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 116560447045686) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835723) (lf 3293509) (lf 103366441533496) (lf 112711552835723)) (node (lf 33538393350181) (lf 125353251864654) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 139651667968076) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 1022421581366280248) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 1153043564893814872) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 138547391594616) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1135019264605683788) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 7969633027961332547596) (lf 2056439) (lf 2056439))) (node (node (lf 12684894357) (lf 1026916381478387758) (lf 12684894357) (lf 12684894357)) (node (lf 833265998702641304) (lf 126455514972206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311374647448) (lf 1135032458745249888) (lf 119311374647448) (lf 119311374647448)) (node (lf 14020088513050675347516) (lf 8191102047635353419796) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 139271) (lf 3309861) (lf 7231952429390097743908) (lf 139271)) (node (lf 127005875298467) (lf 14362402902) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747322053) (lf 9371900852629469298742) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076843046387410583718) (lf 1022413883174158368) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473615) (lf 3342673) (lf 8191327247407931654200) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 116556286296071) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 138552693194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1022435875286089788) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910037) (lf 3391869) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 11543363628) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 119854821228622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 6936804511016068513804) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819112079) (lf 98964972617780) (lf 12819112079) (lf 12819112079)) (node (lf 105015911211163) (lf 981880382721572910) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331803290) (lf 1022408384273760268) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457101795695841518534718) (lf 1153009475603660822) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646725) (lf 3309873) (lf 1153040262869221412) (lf 1646725)) (node (lf 7046832169) (lf 1089656) (lf 7046832169) (lf 7046832169)) (node (lf 127008023060679) (lf 116560715481146) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 1022421580024102948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027071633) (lf 3391835) (lf 1153035866567475262) (lf 14027071633)) (node (lf 96218744414351) (lf 1144031962022789206) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 15435874400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919785) (lf 140752723673156) (lf 17248919785) (lf 17248919785))) (node (node (lf 14563877013) (lf 125353386082309) (lf 14563877013) (lf 14563877013)) (node (lf 65425170178103) (lf 1135001672419491884) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110882003) (lf 981901275053113428) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 82472901722126) (lf 8523800679) (lf 8523800679))) (node (node (lf 999903581619536014) (lf 837769595174993974) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 139100906021037) (lf 119858847760436) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967070935) (lf 1022413881966198798) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 17181130778) (lf 1204359)) (node (lf 29140078338083) (lf 1144014369970962486) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 1892579) (lf 1044959918052671508) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3522875) (lf 122056931524646) (lf 10403045515)) (node (lf 11745468587) (lf 112159112495180) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1135009369001033786) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 140752723427366) (lf 2056431) (lf 2056431))) (node (node (lf 46732801155093) (lf 3424615) (lf 1153049061244076102) (lf 46732801155093)) (node (lf 1466419) (lf 1035953267681312868) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 7896161338824648720460) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 140752723837016) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 94566926450732) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 8486322024702932336686) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348761) (lf 1026938370838528086) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543862660726840) (lf 8191327224318187470862) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1220741) (lf 3195163) (lf 114359947362336) (lf 1220741)) (node (lf 8412526040113757855876) (lf 13691314252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505150531) (lf 125356540198966) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 140754333909014) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 104465953177656) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 9060679758) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 786510) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 972878681226281016) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 17181769832) (lf 84023517546404981246148614)) (node (lf 33538930286643) (lf 1144052852743716988) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544308436063486623764) (lf 9371981929517390020684) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 81373255860236) (lf 2056419) (lf 2056419))) (node (node (lf 87971266199692) (lf 1144009971790233646) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638710399027) (lf 918829986730311726) (lf 34638710399027) (lf 34638710399027)) (node (lf 1794139) (lf 1144052852273938528) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1153024868632461332) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 598033) (lf 3260711) (lf 8191183121224739258404) (lf 598033)) (node (lf 8486322021408760414342) (lf 786437) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 9298122883533751631926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 1022424878290599968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3473749) (lf 1153043562746331192) (lf 5435957261)) (node (lf 34637904994319) (lf 981902375437156438) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 125358687682646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1022425979815510078) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797333) (lf 3506557) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 11543511084) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 139646433230926) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852433461) (lf 103363488743436) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966546583) (lf 954862086109429812) (lf 14966546583) (lf 14966546583)) (node (lf 9224218816401005428890) (lf 7896026217641687826484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1022425976460066828) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887615) (lf 7674593214670058078230) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1384601) (lf 3473717) (lf 1153049058962374692) (lf 1384601)) (node (lf 12416524455) (lf 16912523388) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 125356808634426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1022435873675477028) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3539291) (lf 17181425726) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 1035947770123173978) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 126459138850916) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 1022439174492110918) (lf 15906513073) (lf 15906513073))) (node (node (lf 1269787) (lf 810742499852582956) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 8486457131592242069548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1144030862041153620) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 91268994875406) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455625232) (lf 918834388467810358) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 12080578612) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 1022431474152505358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3260681) (lf 122055857782806) (lf 155659)) (node (lf 1319057) (lf 963870384875814966) (lf 1319057) (lf 1319057)) (node (lf 69823216705591) (lf 918833286473154612) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 1022401787740766228) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1006739467) (lf 3473719) (lf 8191183122324250886182) (lf 1006739467)) (node (lf 12416589993) (lf 17046683655) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 954865381221711930) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1022413883576811558) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3440993) (lf 1153040265016705092) (lf 10134659219)) (node (lf 1450033) (lf 125353251864672) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 138553901154406) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362330144976) (lf 15235416144) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1270064576834265106) (lf 11543830572) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 135802505339063) (lf 981879284820557868) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 9298194957620464107604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 8191183109130111352846) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3227925) (lf 8191147090228696973344) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 1022407285433204758) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7969930285327948841008) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 116557292929102) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 117661435084876) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 1022431476434206768) (lf 2056395) (lf 2056395))) (node (node (lf 10268876947) (lf 3359083) (lf 127557308317776) (lf 10268876947)) (node (lf 12282405043) (lf 1144039658604183652) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 954875279242330188) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 2097379) (lf 679987) (lf 679987))) (node (node (lf 10805797013) (lf 837765197128482862) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 112161863598126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 1135026961187078234) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 1153003977911222292) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3244321) (lf 127554087092256) (lf 188423)) (node (lf 88858040197222780681601030) (lf 14227767301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 8486421108292781178934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022425977399590938) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593105863934074886) (lf 3408207) (lf 8191246182614638837816) (lf 9961593105863934074886)) (node (lf 97318390243469) (lf 963886877550231636) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 17046683726) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 12349038648) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661720085) (lf 7527082324569524437036) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 981902372551442510) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056518695862450) (lf 87970325725196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797015) (lf 12080685108) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124558541550665754) (lf 1135002771931119662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 1144052852273938552) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153060609606910140) (lf 114359142055956) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1187975) (lf 3522861) (lf 1153024869706203172) (lf 1187975)) (node (lf 3288670247) (lf 15301910628) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 1144014369366736950) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 1022439171941974048) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715087) (lf 3424599) (lf 122058407919676) (lf 10805715087)) (node (lf 105015240155307) (lf 1026938371845161046) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 14630518874) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 1022439173955239998) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 3441023) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317907527) (lf 8043744303011894837332) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547829) (lf 1153035863212032012) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966513807) (lf 1026919680013271092) (lf 14966513807) (lf 14966513807)) (node (lf 68723570860077) (lf 837768491972378676) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701903) (lf 1044959917515800588) (lf 69825498701903) (lf 69825498701903)) (node (lf 9445881521099733975230) (lf 7674674279463350894614) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 1153049058022850582) (lf 548883)) (node (lf 11476967587) (lf 1026920779524898870) (lf 11476967587) (lf 11476967587)) (node (lf 1432213954964668462) (lf 1035926877187457076) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1585320401054597152) (lf 1022418280415428628) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1812062219) (lf 3309881) (lf 104464745218086) (lf 1812062219)) (node (lf 1400875) (lf 954875280248963148) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 7896161328929044070458) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1022425978204897318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403111059) (lf 3391845) (lf 1153035867104346182) (lf 10403111059)) (node (lf 97318524526737) (lf 126452897726560) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432081) (lf 139654889193596) (lf 14027432081) (lf 14027432081)) (node (lf 1153052362061512880) (lf 140754334384208) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1532059) (lf 954857688062918700) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 6715425586424339398702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 981902374564741206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295513) (lf 1153025967741452302) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 1153022670414479392) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 954865384644313146) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 102266795671606) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270329483268) (lf 3178821) (lf 122057602613296) (lf 9887797121270329483268)) (node (lf 6862972516324592599178) (lf 119855827861582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 126457528238156) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1044959919931719728) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3285391) (lf 122060286967896) (lf 12147957909)) (node (lf 12550856883) (lf 1135033558256893959) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8412697194487219961932) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 140752723886174) (lf 2007267) (lf 2007267))) (node (node (lf 12684845205) (lf 954858787440328750) (lf 12684845205) (lf 12684845205)) (node (lf 833265998702641304) (lf 119858445107246) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764505) (lf 9298185953719744233562) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056379) (lf 90169885884436) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3178789) (lf 6789194542823244169252) (lf 1237127)) (node (lf 100617059377319) (lf 14362001413) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289283) (lf 100063611830326) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 1044959918455324698) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3211601) (lf 8191291218610912624696) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1035944471454072916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 125358553464916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 140752723574840) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905047) (lf 3187075) (lf 14429905047) (lf 14429905047)) (node (lf 93091568025196665124454420) (lf 102266124582956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109380) (lf 1135024762163740750) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131093) (lf 8191093036038052151308) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805764239) (lf 918833288956182580) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559979) (lf 8043744282121173909550) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 1022401787203895308) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 17181081620) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3211569) (lf 7969885242734605287460) (lf 1187973)) (node (lf 3825541157) (lf 15436128358) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 1144014369366933558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 1022413883442593828) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 3211609) (lf 1153030369009254462) (lf 11879456909)) (node (lf 105015240155279) (lf 117656804851798) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 138553095848026) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040927409) (lf 15235317828) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 95666437472263) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796951) (lf 918828890037256236) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511405016791359471638) (lf 9298122900026426048596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 17181016076) (lf 8121147495) (lf 8121147495))) (node (node (lf 999887088542466190) (lf 1135006071070359604) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12685107381) (lf 12080234548) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 1022405085873045518) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059068) (lf 7674701301061115166742) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1153025968546758682) (lf 1335429)) (node (lf 12013887651) (lf 100064618807350) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 954862085102796852) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 1022435872601735188) (lf 811075) (lf 811075))) (node (node (lf 10403029131) (lf 3440955) (lf 1153035864956862502) (lf 10403029131)) (node (lf 3020251147) (lf 112159246516300) (lf 3020251147) (lf 3020251147)) (node (lf 7047159881) (lf 963872582892437562) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 999890383385903142) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 122059079008326) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 139646433230855) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 1026932871938031692) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 1022439175700070488) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 1026915281966759980) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1035945568885276758) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 114358739402766) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 303109) (lf 3293463) (lf 8191210140623480274976) (lf 303109)) (node (lf 8412490009117514285188) (lf 1144016568860000314) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 117659958689846) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 1022439171270885398) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11611021453) (lf 3342661) (lf 8191201146618365050936) (lf 11611021453)) (node (lf 26941055082509) (lf 125351037091847) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 14227767374) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 882806688678707256) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 3424627) (lf 1153049062452035672) (lf 1237015)) (node (lf 12550824083) (lf 138547525812344) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 1144026463994642508) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 12684894349) (lf 1035923580867362862) (lf 12684894349) (lf 12684894349)) (node (lf 101717040758936) (lf 11677925422) (lf 101717040758936) (lf 101717040758936)) (node (lf 977398781112287384) (lf 1135033558256894048) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065756220) (lf 96766955749396) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 335877) (lf 3162407) (lf 7674674287159932289060) (lf 335877)) (node (lf 127005875364007) (lf 14630821978) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 8043744286519220420662) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1022418281220735008) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3375445) (lf 122058139484216) (lf 5435957263)) (node (lf 1433647) (lf 1135023663390621780) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 139652204838996) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 15235252284) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797335) (lf 3416479) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 116559775957036) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 1135026961187029070) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966595727) (lf 98961281417223) (lf 14966595727) (lf 14966595727)) (node (lf 9224227824150620029098) (lf 9298140893534214635566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 1022413881831981068) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953199) (lf 6789140491931134230550) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1253521) (lf 3375413) (lf 122056797306916) (lf 1253521)) (node (lf 7046897705) (lf 983047) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 117660227125306) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 1022424878559035428) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3440987) (lf 8191327250706466537534) (lf 14027202705)) (node (lf 105015105872015) (lf 1144031962157006934) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 983136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906709713) (lf 1022431477910601798) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416458905) (lf 9060679685) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 1144008871808450604) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1026937269984690260) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 1153003977508569102) (lf 8523800663) (lf 8523800663))) (node (node (lf 999903581216882830) (lf 12214255621) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 16980091067) (lf 12080382004) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1022418280012775438) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 1153029266813255702) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 8191102054232423186464) (lf 1335431)) (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551833775) (lf 981883681256456244) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 140752723279892) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 3195197) (lf 17181229094) (lf 11476787339)) (node (lf 11611234467) (lf 112159246712908) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1144016568389992506) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 140754334040102) (lf 1958091) (lf 1958091))) (node (node (lf 10182836929063844724740) (lf 3457383) (lf 118761215164496) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 125353252028516) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 8043735291414593568844) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 14898978910) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 1135001673023848492) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 102266258800686) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 9298194958719975735382) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 1153040261392826382) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1351813) (lf 3244315) (lf 1153035864554209312) (lf 1351813)) (node (lf 1368103) (lf 638981) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 126456051843126) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171471) (lf 3342663) (lf 1153025970560024632) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 138547391594574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 15301640270) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 1022435875017654328) (lf 2072813) (lf 2072813))) (node (node (lf 10256777044238889312262) (lf 3252619) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339638579221) (lf 1144052852273938439) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974708232082422267924) (lf 1135019264605880396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 1153002877862707212) (lf 2056371) (lf 2056371))) (node (node (lf 103364831690900) (lf 819754097153851444) (lf 103364831690900) (lf 103364831690900)) (node (lf 34638710399003) (lf 8412634127599762243630) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905947) (lf 1135032458745413732) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304224653501) (lf 104463537258516) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 335897) (lf 3309863) (lf 1153022670682914852) (lf 335897)) (node (lf 8486322024707362447494) (lf 1089632) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8412634141899923931268) (lf 981884780768084022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1022425977802244128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288604689) (lf 3490133) (lf 107764756545596) (lf 3288604689)) (node (lf 25841409253391) (lf 981902375571374166) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697804) (lf 126458199326806) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958119) (lf 1022431477373730878) (lf 1958119) (lf 1958119))) (node (node (lf 3825410069) (lf 3539325) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 125355869110316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1135032458745249870) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 8191201122429109239820) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819062927) (lf 963869285229969460) (lf 12819062927) (lf 12819062927)) (node (lf 9224227823600260169882) (lf 819754094670823476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 1022431474018287628) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304358756543) (lf 91269531746326) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1646745) (lf 3506485) (lf 96768163708966) (lf 1646745)) (node (lf 15637749927) (lf 16912449543) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575462789254) (lf 126456320278586) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 15235055652) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3162463) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 8781442908838841073806) (lf 119855693889626) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 15301804132) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248886993) (lf 1044959921408114758) (lf 17248886993) (lf 17248886993))) (node (node (lf 50031738707987) (lf 810742499986800684) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 954857687056285740) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 8486529211176512684116) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 96766553096206) (lf 7986667575) (lf 7986667575))) (node (node (lf 158336117121048) (lf 100064484245558) (lf 158336117121048) (lf 158336117121048)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018337) (lf 1022435872199081998) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9621a842d0a9d4a8e0c7915f87e6457a950c337066a4852915c7ab0dd248aa94fc89d115223f294ec7ab0f021b943f2529b8f4e101c4845191a32223ca8efc7ad23bd4a663d491dea4cf499c3f248e7928e239a94bc0f701054a56454889ca527221c48fc931123d47b634791ed1131479e3d3840723cd25864b088930f9f1e8c3e7871f07894a464828608a51f46544a9528d8e721faa945c5190bba170a944d20f0d594a1e4ab8904a3e718548f952858eea1b4c3e652838d461d042eb528188da191a908c8f5242149fe227802ea4fb0a1c1dc527b894a020a93cc4fb0cb21c1a93bc4b90a42175a93ac7af228e0f748a48335066e4862939c1d9038149c61fb87af0d7e452a41dc94f107549be42491cfa39e018a8a3c7af0d560aac1569146911724fc44549299252255c463488f9202223a936c5190ad949ae3268674a4d3050c04152678e760f5a843c245210d24ae495868ea4cb1b843f152638dc60bf2930c7830fc5485e3d78745066a0cdc90b85d8a4bb1ebc92e85d2a4bf1ebc0cd85d50ba61aac92ec74507bd305e3aa8c168ff71fec4aa525b865e47ea901c7a509621adc90147ff8ffe49664a987b4a4af0a9c3565255a42a1ab2929c18f0b6948ce2b587cd2466239a928c7af054e106437483d70e761faa925c6cf2495493e2c98552a49b0a841f9924b81760b42924c96311e548463d285c70b8a1a1490847d38f461f4a923c9050c1549163b087c4a4871b643e951838f5e460a8e8c6e10fd124263bc87d091eb1e844b089650ffe1fec4a988f524851ff63fe89088753018c8e883a8a487171c2e2867d0e2e1eca920c7610aa547ae3d7832f23d548fe2ca856c8b6b1ebc197841307b116c62d8807f0b6948f62918525005d48ee3d7841b0fd548e6144831aa46f1ebc0d2920c8b1f1e2c0a783968b13163c39c8588a46b1b6c3d1877908161f3a919c94712cd48c63d187b323f248be3d187750da61f3a325c6150c9548b63f687e4a45710643f25229883e1f92913c27f04f218e2912c61d0c42096a8eec4cf23ba230439189278ffe249c34748698d1e0b94494895710d1488e347895312c6249a47dc7fd11f5488635b921f8bda1e8c90e87b312a61ffc479896122ed48762f684b30db21e8c38987170f9a10dc2e1521b92ae23d290cc4bf242f12f40175215897612dc017518f8f9a10de8c788f4822b029421b8115005d484e8fa8966a4231c743e6520f8c3e1884017520d8a4e17d42ec520b8eee17bc3e6520992b6230e49888c2a40f176c2c852058d9e46ba901c9650ff623d44b087ff12a61ecc38b85c2a4031e8c3e751ff8c361d7c3628638a3fb186c36491aea3f71e2c0a78390a3f347544b051f78e8a16428fac94712390ece1d9868ea3e711b432551f1923e24c447451ef8d1e23e48f6c931125547ae20983d6a3d302ec16951e786460f128f2c29b06460f328f1c5150ad54786293878b0bea053c2c847cd8f461f328efc7610f8147762e184cf23b723cc4b188c0a3b305ec1dc51d791e647564b1895290d724c443551d3820e04d21d3c3a700c6474644691cf925e201a8e6c3330e8e044c1c851cb885a11ea26ac0410136135405e4369807e09e4106823886bf0d7c3998368a393057407e811f03fe471e41291c592a221120c4c5270ba5061e0c48007030d470e06c81fa82170434085874680af016c02b80890155470619483d6a37f0c9c1c851438f12450a8dec5750af21d1a8ddc03d02e6020a8dcc20d046d46ce02991b2a36f186c30f845ea36b09ec13c82cca36710cc23c51b18932126c26c51af8f5e0a8435651ad80a209f404151ab84e60e928d4c29d0d9e469e25c86aca34b254443745818b0616043a351a38c3a1eac3c08746a34306cc0db83668e431c94390871f0d1e19244948957123521464a88850a33f09e4028820d04b922e64a788b8a33b1ea4362875f0f851eee8cd87bb12a61ffc4498933078a1a2c394519b8cf219fc39483c5126e251c44b519980ee16ca0d1c8c50d1e1ff4496419f833e068c01751978a4e1eb42ec84bd08f546564b18892a3271e8c1918779079a45bc3e7519192c6240a8c7c7fb12c9463627e84af099d45168a285d8a31713f430543c98f46102436d829b0fa645bc1e451678c261d6c35a9166a3130ca41b351878c261acc2218543068a18ca8c2c5950c0918de30d8636a3070f641ed87330d321f228c0c833127e20728bfc78b0e8d45f610d8307057d45ee3d684b90bad45e609981bea2ef1e8c36c84b30f9a1c742e151758f521b2c25c87c90e62175a8b9d14d120545c630d845b0c7d45ae3ab86b907d21ed28b1c4b909c122563d19162878f1e8c8b587ff12a60f1c44a87fb12ca458e3e887d30e2619dc3da43c7878e1c648b1516f92ca45b64ab8894a2d71e8c4498961078e1c7c3e8516986420f128b3c2230c65459627e8604a2c70f2433f87b4a2c31e8c47988f50ffe1fec4a989650f6619dc3e6515f85420f6a8aec59f22b70e6c3cc51598f461f444b287fb11ea12c435d91570e46170a8abc7a30db60a443e791558d1e25941d9c95712510ec61d9807d0761454e3a586b70f69454619183caa29f1e9428b85c2a29b258c4b0514b8ec21f228a4c5d70e8a0f728a3c5d7228b14b4297802ea287187437382570cad45063c287eaa27f178c257846d09e9) (ReplayFast.packedGroup 6 0x24bc439481f925e207a45dc92f11a51fd649f87f4916724fc459485b927e216a419c93f1065209e49f8826915324fc45d488191522202433c8a910cd10ae485842a91d7242c47548df9216237a462c90b11892496498892a9223251c4a2487b928e21ea46dc94711b522de4a38910914f229c45b4923914e249246ac8a711a922fe45388be9203240449148a592022292450c901114121d6480887490bf240442f4855920221523f9c9510fe522c64a888b0913f254444f483d92a220f23f8c94f0fe123fe4a788fe9147253c4514857929e215a394c93d0e5122b649d8728915724e4394480b92661ca2347c92d0d1d10ae456842a901322ac21540639016018a401c80900c5200640180628fef200403140118fee00423fcc7f900211fd63fa80108fe71fcc008534f88861acc3ac84d101520b4c10d8632913b2274454934d92da1f52921c7a324850f163d383c4879b1e9c1e643cb8f4e0f2a3d9c7a10f651ee63d087b8a2a71e848a947d58f461f522e3c7a50b8d172e3d285ca8b871e942e145c58f4a17122e4c7a50b9118be309862e8c63184c31846338c2618ca219c053086542263d59088a5e31874978524d8d9e49322acc0530ab1457e3d7915ea5471ebc95152b1853a4ac28e8c7ab23a149963d59264a4c31eac93052458f524912913c61b244d474e01e91d2a397014c8e5520b8db2482a906c7ad241906263d68188a3831ebc8e051b984f246e212cc05104b1096e028825a84bb014412e426180a2098223ec05308f91206029848088f7014c23d447980a611e223fc05308fd1f9e3d587e68fcb1eac3f247e98f561fa23f1c7ab0fc51fae3d587eaa2831eac8a0425f80a2097a11bc03f046d17563d685d48ba71eb42e943df8f5e0f7a2ecc7ad0bb117463d685d08baf1eb42eb47c58f521f1210cc621043110e630f8438819b013406646578c3a195a0a8c04f02a102f601d80bc826b00f409a46398c3618e231ec61b0c79195630e86548ca7187432946518c3a1942327c61d0c9d08d601f8234847b00fc11e4239807e08e211dc03f0475117e020845e88bb010422e44638082118a230c04108c10f5e3d783d687b31ebc1ec43db8f5e0f6a1eec7af07b945ae3d0916a8c77186c31d463f8c3618fa3e4c7a90f911f1e3d487c68f871ea43e147c18f521f0293bc7ad24ed4cb601f932ca6071b0c98152838f5a4a0a912c051244946de02091b6925324a434747f18fe200429a5c0a10d594d26031811f104a200a449c89312c625043ca53478e8e045c9a153458d4a0ab415587470a5714a4295802ea6871a9435180a7241d4d061c781e907254cfe3698648a33f0a7407580f105fe467c1674433886611ea99ec04d00a20bfa99dc6b504460afa99cc32f0826163a99bc0530b114cd631086a504720b3a998c4af09fa13da6add3311ab54cce28f8554a663179c2f08d569ab7356c2f68da6a65f341c2368ce2a65b01ac00f8238a657013c02883968fff1e843ff53258c2a1b5c3be9324a6531d4c991c29b250f10249914955a50e2552993c6590e114c961228648a6471b6c4b0c7a112c14c860af83a6a4b31d4c35887a124b14c7e3a986b10f6b1e843da531d85420b3a98dc87d10cb24c443253198966453a98bc39906bd4c5641d81828f6f1e843db5169853645a2989c23f060e0b928eac415211125863da91d512c1232e49888caa62317ac3e647ff8ffe224a987c4e114754c3619c8746a6171e9c14d840507894b9e01d803f25cd4c2601e803f260f0ca41f78366a60b0d24489c913126221f2981c03b007e0c4414e82cea60324444a38862a5ff1a8438652fd90d6226249bc9470a2624da97dc2231ce54be61328e9a9b33366403152f785d20bbc1ef52f580c6366405752e785424b9a979c06f00e60c6a844c6e10fc9412e01f8041209642243159080a5e31b7c32852ef8bf24992976c03d0082155a975c5210aad23ce47989631206181248ec91d128e2322974c32f071d4b9e1f982d2a5cb24c448952e38da6191a402c93f100a018a426c8d503fa229c42652bba576018a428c06310a20892970c7530d62184c1b2836304360f8431787b525bf24444a38958a5bb0bac12d52db91da20be4a7882ea5b3247c47c493592ae24d439452d7a5ae2d3c1f28b44a5af0f9c1f48be4900f201c03152d183fa4b0e9618832a34b23bc412c9511049203e40791a50619366695f88029b27211c1014d5d81f604ea6a8cd5d0bba177c2f08d509abb4b446ae85e91b3135666c985e31ab1351e2f285e71a8d4b5667d92d399ce4b462f58cda9117222c43851c5a38a203a967cd0f08122ee2966d2c11a1d22164a38884a5971d6c964c947126f24dc39452c7869221e64ab8878a58b210c40cc94f10314b0e49f8846a583320c2038c42a3e31dec2b591f10c8d233e46792bf92a2203a799c14f07253c0e0bc80f3010525f61f383e512f93a7e7998e9f0c8a3c0a6a4c5eb0bda352295ec8d70a792c1e5838b0b010521464288802900f201c090892f10514aee402893f11a14ae6026830496532c9c5948082a56f05ec04152b59a024ace35c8b5ea5630c44957c6e306014ab60ac81670ad94aae8a787550cfa1eca8a5c7a922951566293843508f115462a887310ab14a363d685d50ba61a7c94652a9a506175c356852f0a5a0a8c953c29f005d)) (q (ReplayFast.packedGroup 6 0xfcc1eb54a192d625743e987d10cee1c4c3d9549f8d420f7aa4ec32f0e8d526e3b6946ca9331da43a3549784461d6c3175495863e4b22a49c6132591524638f87d4a91f0f9449f548d8eaa1edaa1cc5930c094546a1c91510f85251e3c286e9128d522e3b792c8a9130cc412d5487853a0b42a42c29d0601520e14e86aca9030364057547f84460d22a3ec5170b8951ee37484190fd551e62218632a8ef08cc1b3547587de4702a28c3ef28a151ce1949345238150be099942ea8e312cc36e84f8a8df10dc2e353898ece4e22a36c7b323f21f42a35d34507b951a63c38746a8cf1d9c31b54658d12170aa31c095005d518635c87b2a8bf08cc1af545d8b2e15b2a2dc5970a75484635b9384a2c345849085459846618e2a2bc7870ca151563be8245264a4a4e949837aa8a718543be92c8a8a30ca41ec544f91ea1f42916c6dd245951363b481330aa9512e15683daa89324443cc54478cf21ecaa22c80b12a5510e070926fa4de07eaa20c08100fa16eaa1fc773273148fe28a923ea87b1d2c9b4543b8d560b428a8c6910d324542a1cc72b0e661f9435083d6a86f1ba41539150a86b1da40998552a867154c2a8876508bd50c68eb85c6a85f1da41b1542d82ee0edaa15c565222d222e445830ca8530ca41b1539f87e64e7a9dac5152769509e11986c90c7d509603b85baa8471d549b491d723c950861f887c8a83f066c93a541d89724f9aa0dc19b22f55066366941787fe1f22a0ac19b2305504e3bb85950fa250468b98608a81f155c0bc84a30b71503615083d6a8170ca43a354098eaa16543db895592aa1822a03c8db12224b2429e833f0f31501624a827725774aec283540391f625ac3e854018eda1d2c9f253ff8ff61eca9fec6b10ea61eca8c1c3f723054fee15091c0a7f30aac9fbc2ad24794fd611582cca7e7145c9ed53f1897217429f7c7550eee16549f6d3e10c114fae218845ca7d31e0437287e2a7cf1b3c05d84dea7cb45842e1867d0d0a1ecc8fc87cca7c71d7496453db8eaa4dfc8b085c312ca4f6a9f0c90512061fec8a693df8f6619dc3e653dda29a170c9edc6850f994f66232856aa7af110c35987590a2a14ec46e88d725ca238c316856b27ab1964232864ea7a723ec2e253c98c9e195434886e7244e4f2412c53d18cb24f3e2c98794a79b47e43da53cb842208d29e4c20d0c714f1e2168478a78b14849c0936508b612ac2dc81750aad4d5e9b484fd26ae257293fc133065649fc2ab53c38d6616543ac85152783110c29d84cd118623729d6c8eb11594e563a58771272a165c8a7846511ee4eb432753bf8dca1e0424e84ab0c9d40fe28f854ea07740fc81d84eb1ef522c64588446a77b09fc12c53bba436170a9dcc445276f229c03153b58b2e15aa9d9c6c50ebe1f029d8c74d0c594ebe4858940a75b244432c879488af1b1c22b8636a75724d44b253a991f622b29bac6c526e94bde22192f6a74f1fec4a153a582f616e29d1c17b0b754e863a6865b0f2d4e7e15083dca73b1654948d37f25214e6e1f783dca7331d2c2cf937f12861e629cbc30106060a9412e53958a32165c8a793938ad6239c47b535da6ba259a9c8c2a707ad4e3e9c285c6a6cb1b1c9b2538d900621d4185538b8cb64aa635992a8a5ef4bdc8f2538984660d829c3c965243647929c2d1d70f694e0e13b826912a14e06290845b0a9d4dfe90d87fb22ed4df622185950a2a1d6429d537b827a4de641787f6a6ef1d9431b53758ebe18da9b9c4b112614dc619083cca3234644304536f8c5a4db629d936b91be24529b4c6b70f654d9e363876526cb116c31b495789fa255a9b1c74b26c31adc9a9935fa3ae1eca9aec32125914d6e46588f8a26b166c89a53598b3e18129abc7fd0c094d5636587c0a6a714649a8c4b10b854cfe140823ca66b12cc2e152f78a764bd646d88f6a5df1d3c2cf8794a5c712c42e352e1900621d418652dd8d6e48c2955c5270ba14aa6221862ca517166c3ca528185360f32464c8c924cf239c2b5522d8522249284dd09b0c8a4452914c42d08f947c61d9891aa3d3165c3ca51e58962453a8eec7a523b9475601992f4a33f1e84970519b8f5a4aa23ddc7a10f75461e3ad9186861f0c3c8cf51978c364cd28c9c61523e145de3d092aaa28b1eb48a2467b8cf6466a8b4c77b250145463d59266a293014c8cb513f8f5e45226aec5ed22ed258e203919292af1b5489f49518c2a4cfa4a7c7ab23a9251e3d59228928b1ebc97b493f8f4e45a249ec0471ab924ee30a92e292731eac977493380a24b72498c7a5251524be36791e8925b1eac916492b880a4792484c7a31211248625385108c5b184c316411f806a047a323c6150c8d089e01b8226845300dc1144225806e0892223c039088d111601c8444889300e422440ab806602aa056c033015902be01980ae827b011c09e413b808e04ea0a0c047028104fe023813e8273011c09c4123806a048a061c0450185031602280c4818f0114063424980920922125c0490495091e0248246824b00d4092424d80920932090c035024124663d3915088e3012c238446f809611ba239c04b08e51f463d187d08c93185432448d992ae2362487c957121d202e4b1880a9013258c404490b92c62462471c96311c50046497801090bb24bc42e4853925e214a409c92f1025234e497892090e7) (q (ReplayFast.packedGroup 6 0x17fc7844f178c06180478b564b82f612742dd564980f201dc1dc564780fe02041dc4d259a4e349432d8d22a5b704ec96d85a4ac8b03448e7564397e22fe42218becac832064061563faab6210ab1ec61b0c3a0a2c33a807f0771584e30d86212c2558ee76287931e2558e68ca8876ac6f390c71f83451c0d39763158e5cac6b055c09d56338096011c71756318c3618746b5865b1ad158be39b87410c3a187c23d858c9e3b3cc478e87931d9d58b6732962b9e0e180c78956298d1a1722b13c61b0c420a1411c536f8d66110c9b756258bba588e28c85c4ac43187430f857708f9587e18b828b0e1158761bb8e24ac1700f4b05561b89421182b0cc1cf0721585e0788510ac2b215c3fb5613850608e2aacc15d04d65562b08c75b0c560d22b07cefd1e2e159471b560d86221c22b05c109012e483ab04c7ed24c9581e2368efeac0b0ffcb01c75f0f9151663b39458a4d7127c93556018d221a6418055ff8d9218da935c27f24d557f62168460abf705bc2be849d0b6d57e6412811eabef09f412e51d382d2474aafac20d0469540628c9500abe708e41b482850ca157c619a82ab07ad4ef632b93bd0c9d57be31f82850c6d57b636384510c7d428e36782d29ebf3d7c83282b7214557ae37e86f30d5957a6027804d03ed578e0d292172bc5579e480882aabcb12e42ea55e3834a57841ef52178e8a485aaf0c6ab05560ab48a245cb8a32172aaefc4152281568e22195a2a7b7145c2f693daabbb55e44a055db8fda56aaaecc61d0f0e5262aebc81f108157562cf9290a933147ca4c55d392821e62ae8c7770a324f92908d21126a5573e9e687cc8e231464ae5470f8e221a4438751698c2a45a22e6c7450b9a57368a383deab971ecc8eb9334ab9323cc99a55c78ee2166c3d993a70f295716323879508ca164c2c355c38be61faa485c90b12a5485e2ec84bf242d4c463bb93109b2720146c955c1895e13d2adfd237034a1aac1ef549d8f5e5272a91c29f0546548aaded29512da48028b8c76522e156ee3f687c2ab73561431755b785020c6aadad5850f2956ce3ca93af0c8d56c69008687078914d643d891125920d2c29a8798ab5f1e1c32755ad8cd61b7c38355ab8dc24982ad4c9251155569ea6d9200ab4b4b9447c44d1ab421342ad1c62d099a56864628914ab3f0a1411e559d863e202aacdc46d241617bc4b488cb09e9566699a88fb12ba1ee2acbc46d232556563d587852b270c9c3a35591852a0f12ac7c65926cd56361068258a7ef1d14ab393f707b9562e25c84bd08bd562611986c905994d9622d93650aa2155c25595878a3e16e2ac2c90f1285560e0998556ab034534900557f865a04a41b1557d85aa0b4411582a3005d55ee2909434aaf345343e655778eae55d61f287b4aae7066c93b55718c8a44f2ab7c45b0aad55b6293917aa8b31b24a2c54738f5e51caab5c7550f650896210815082270d14112411182a2044c0888746aad322fc41044e38dce0bf2091c0fb0245136e271869709b52136070884d0a09559e19a82ab07b9559608f83a5111e20aa416c485084e04844168444aac7191412455618d9218e2aafc4d70a2155760708d92aab720bc09c555981b200cc02380fb100d555e25586750c7e555635e8674aaa71d9c31f4839917e20e2aa8c6e50fd5553e22288a7102d553603e85b8a9bb0204a6e554b80ee16e284dd09b226d552609c9547801a091aaa2c521179f06442e94b818e561ce42a94b799702167c2cd8b7897032dfc2ca8b80905b229c4164bc382f216e25e0cbc10bba178c5e14bc1979e177c5e05543891620128fbc78b029e47dc2c755418f121b9c12b8650aa7f1a5c35582ccaa7b1b341cac7630f910e361ca873b071954ee027804d03e954e648f88aaaa0f0394a83553781f60482a9ac211047154ce07e8120aa6320c4a97c825024154b607d8121104620bc49e552b90ae213aa94c8551055547e043951eaa4f4afc40d5525823e532c09d5523865a00baa8fc0c52a3e206aa90c103030a04ec419883eaa3f4afc056551d811202ac0c2883b1019546e3a1873707251f3e3d39519124a22644b487ceaa331c6c3929517a40254568b783c4aa270a849cf83f306520cd416882d32a230a0411c550f8ed204cca86c36306ce0a0c11b544f8bc2513aa85c81d106604ea93dc04124f5542696b8bff16ca0f8c6415507812a02f2a82c8eb1295540e5b183e7190154063b8859b0bba15aaa7fc677240153f64058940a9f70c8c3dd54f98e3e0f12a7bc38707064bc2a7ac103027153ce0b98357077153c604780c4a9df124c78554ed82e60d9aa75cef91d26191478c54e99006240433454e78d721d543da54e5a74e1edaa71c52b0b1553863ba922f242624eaa6fc117005d537603f83b6a453126491454db9222259aa6cc2090449535e1638236a9ab0bbc074831aa9a7010401d84dca9a31ccc1ee54b5865e52d2a67c5150a79533608f94cb904a20c2a64c6db0fa9531e43d834aa98b1d8c1f883290f861a641ee54c3865e0e42a53c595294e48faa60c2a728e952fe13891cea97b1d2c3db54bb865e10541ec54b98d6651e2a5bc813105152d620894b3854e0f7aa58c4b109a152b68e794aca95f1db43e85437883250daa56c8f10b4d52ae12b8396a9531adc3dc54a78c12238c48154a58e3a1a142e154a38542) (ReplayFast.packedGroup 6 0x5d1e371829d06221b0c17e836905995d1614e86c30d5954468a196c52a81428e36790a32a220b429c7c4b1271d4f369e69200ae8755dc947948eab230c841f19590ae830e6c3b98796ad331854b4c546b8f5e51aa8eec4b123b95cd63d197348b4f05842d35697890a5a5ab44c26b2d1146d634991b4acf70574b3d55998bbe5662ab2c15f2ac94d963b29364a8271794a0953458f5e4d12adec7792b7957b61fc95ecae27125cb8952d182064b42b74c76d2dd15a362cb968cab371b64acd55578516555aa8cc6812a314f163b293c4a73b17749ce52f78eb24bda8cbc693232d472601a91c8ae730c8cb9c57378dca5cdab98c6bf2e6116ae24b85aa8c9b057c326569181ae5a42b29c15b2ca5536613294d8ac3f1b0cb0f573f82ba0482a8fc0d12a3d558e1359562822709bc08953a18ede4e82404c617101110ae30b842aac0b1b1cb0257238f025c8a2a6c2850a990e561fe8394adcf05e4b5256ad89765b9a072c0e52d5959ae3629604ac831a4cb3551698daa45a2ad6c6bd2b59535e14094d6a7071dd49c153818eca4e024a8c77512a124f60aa893c92771dd449d49398f0624e2499c27b126524b6370892c92571e9c495486d81aa0c2cb20886c929f1e144a7558d84f25632174c0e905d15cf60228fa2abfb1264afe564d81ca5932aa8c7812aa1509e3b39426ae771b2c8a551cb8932472a8dcc03f237156f620395bd23cd5ce614a840707895cde3c093bcae6b18548aa922eae0f0cb4b834193a42a4a840c983dcae671dc496451a582c24692953c0bb0c3612e48cd84e10d5a06540cc8451254d521e1889486ae630ffc3f687c6ae5f4a544af87b6ae5b081c102808288af19c422b55ed8ece08cc49795ed05460a7c017832d02520d9ab95d6c30c9d5ca62f685c6a53f4a7c1e557278cee19fca8b57258f12195ab91c5f92aa15c8625585baa56f0a1c95b571f926a220c1bd56d588ba5b54230571d894e16da31ac6cb0f91153625286348a8f151c2a68746ae37020403d82c729ae009405e5719808e056c4025467846a519c11b57178412089ab8ac0e9019a0ba49a542f985520be49a5571384ee5c460b38804ae1f1b0c38545ab82ce1e4c2d54005807222cc402800508895c368e291c2ae171a4435082ccae13008422f487390e62122052c0eb0199028e05280a30d595c1e195802eae0b1adc25884ccae071e0c844540b8f5e502ab80c6e908461f928d7d39f235e5bfe0cb96fd8326483ab7dc4af09995be630f861d0e821cdc2c396f7893611eaaa5c6bf25310c0e03d954a85f70c0c35082faadeb104ca2856038d8a580ab79c6990f915bc64b687d2addf0cbc9c856ed8c3e186c23056eb8a4e17cc2e856e98e96573ab73c0b50546029a890c29b12c53e767ce912109d6444ab72c6df0c9d5b8e236865b23254aae2fa92aaadc3061441d8822aa6303eca9856df839607642ea553782aa54dab6ed1cf11e216a2b6dc0e11b255b6635e8638adaf021cb6b51718d8e45c2b6bc0d101595b563638638ada7082412356d1893a020ab48c08f2d210b561c483b685970b2c34c82d4ad9f04f4a97c83908e1169e2d3952f11dd18d631a8674ad9b05ec1db56cb82f65a9ab64c4a508c15b1e11a95ff04715b1624f8478ac7f58fc0fd56b5ad6a047ab61c42d09321172b60c4a30b655afe06e84c901595af604480acad770574b5752d182ae4b4409d56b98516020ab33c5210bad54c60aa95312ccd5ade04380d101895ad641296b3908a07eab58c0d324dd080e4228202ad5f03ecb3d4387870e0e043a356ad882e5932b55c7850fcd5aa629085d2ad4f0a2c1dc56a5894e16e2aa1c04b2a855a8e00a801d01055a861088338ad3f004c00d8082ad3b01dc03d85b90a3e16eab4dc42f08bd5a6649a891b0c955a5e025842727715a561458674aa670574a99409b8132026c356569385c6030aafac2792be95a4627580c4900f00d4403568f8a3e1642076c03b01da020ab46c7710a2a1d3c3cc894111c615baa9ec74b0f690fee1fd953caca7159409d44d381e2134c04d80bc8c9b03f41a2811e858709a4b2942bd857a19fc1614433893e1934219568b9006223c1d256898092122c32288032d0f217c125568582ae040c9688138a34b04848d285a488ff11fc240807b004e03328ccc07b23315a0e132820904515a0614582830c7154b60aa952cacff1444b3ec6c109c10ba604f82e9019959ee0fe91c702414f1e24c93c6acf3023c06156778aca38e2487c90f123559d604e920eacd71a94b355673809e0144a8d55c98a2e5722b38cc7b080e30eab37c04f021e59560c6920e9d6359547388eb1068e383ab36c0d31bf959ae169965d05a1505e366872f282d303e3228c0eacd30554b33c0fb0271599639b874303aa073c1cb565386e20e9297cd65325f23a0aa6cc34729b1385e0b2815d1c2d46d635296630e821d0c30d861d0c421cbc02891b504ba0da490783630712045ab31c03f00760b4ab30c0d92cbf0224055565d8c361884a88565b81c603546fe565983ae0c12b2bc34718295956b2a8e110682382ab2ac343068a39caa76c3b129da0edab29c27104d639b2428c20910a1377e06c80e11bbd58c6b188d6caca30d6cb09564f809201146f9564d812a0332743ce871d5e099c74d4e8784ea09ac7435621893a588278bcf171e0a)))) (q (q (ReplayFast.packedGroup 6 0x1b4c0a7876d0f461e2c8fd838d063a1d1411f948b2d32259c2329207250956c644b95b0b14b1a2c39492c9252a56c64b395b0aa3348bcbe389648d171a2ca8c53af8cb64e849d78950b147143c8d641f583ea07c404e80ccae5f5cbc49f58a18dc6495ab7ac18f2de95d163719744b13f128c2dd45298b161624294847ab13b02ec0e0589b84f60c6ac4cc61509665f72c4bc19b28a162562fb9874b12714d44ac58918d960fdc3e3588f8336451ac46c5f324c1622e21098898f0a1f92c43c78508424222bcfc5f708360694bcf582bb05624d2c42c7830bf248ea944d2152511620e1fc987ab10317dcbe7587f897245ec94197f38a5a14bcbf986aca9a701d4020803b00de59fca6958799222239c2cb877130f161f619483ef30d561ee188829d249561e6936978f30e304dcc38587787f20ca415091af125e08ac0c9587588424502c39c4210bf24502c38c399237d46462ef919130b1533607d815529994de69bc813ab09b165cc26586faf0e4ef2c36c42123f561ae20c9390ab3b1dccace5869864e04bc1d68362b0cf1b9432754fd8ee253f48f454838d9a505ca4141a383465beabf3d7e7027561563c186e930a961963af86c50c7d618e2fc87eab0ab17e4c2a586189fa177c47991e4af67010401f863eaf235e44bd9584988766122c2fc41b306d61763c18586b0b7106c95158598bbe4c62c2bc6e930ab108c3f552f78a2e4bdac29c46d2d3161462d891fb2747591c9d157c38a2a5f0ac27c21b06bd6136236856ab0971454a2e584991b614eac23d2df28f1611630a86d509662492c21c29d062210742715841847e4bc2c1fc66b2a81522e30a948aa2fb1af4385917d0c7160f62cb9821a3d25bf6c10853a9e671e2c79941a18e6e0cbc209976d03424cacb7e583b8f164d12468c11f104e2342c1cd4590e025a02c1bc18f28a160d690c98338d461d1a90cc32b243160c61fc9388b05f1d543d0982d8a2a5f2ac15c68b0e4a0f12c14c7f11019609e01d803d03794e6e194939ab04b12544025823834a5db2c10c659087618dac0fc2a7303b105c1ed581b86525daac0cc5e92631605e2578924b02b216c12558138dba2492946c1912519604632c954090bb01440298656848f091c42e8834a9f71dcca7d580fb00e25643db580d906220f40c157bf8a2e5efac03c773300d602e35b98098962133ac03c31f0a6960161f9941eb00708341c95801841a096abffc3ef283d4fee20a93faa58b4b140fe54cda99a04e2bfec0fd023d5fee01a80390a815fe646888b3088d23362f888ff11995fde4089660af971854be557f58ef656a210cc33104314c36015802d26195fce15482a5005d4dae9b58632afe31074a5557ef823214f2bf6d5fd09b55fae48f9168afd31ad431657e7802220d2934c1f303e2032493457e5ab4252c2bf1c53b11be22b2bf0c6150daa2492befc5270e8d5f7636a8926ad030fe43b3942728b208cca3b93892d02129416580b723755f6e01684512ee15f66199802ea3d31d3c8f457d7abea0cc42c746558f121952bc7c74f2f1d516e28a945aaf8f1d3cbe357d584ae0e3abe9c17d0ba95f463658394a3d31dc48f452d181c24b42b42c0e12d0922964528836af9f0644af2529fa53e5e72be6cec72ba55f2e3bd92c8af33509cbcc95ed053e5b0c9de57c9847e0e641c757c78c2a1dbcbbc575386565d4abe2c6e50f021942be1c5970a795f0608481348a6b1d3c29a445d89461172aaec8052ab95e66af69798af7f12cc2e457ab89625eaaba9c29f2ea55ef634b86ab05a55eee21897b4af33186c36494272f325ed2bdcc6e9083e4502bdbc23f0ca15eceaa997b30c7151763b8945caf6b509ca2c97b3894a1172a3bc76728ed5ec620b94c09eaf43342648f56a34f1b048d354958ee65252bd7c78725e15eb607780bcaf5747bcbce57a98d762492bd3c28706355e9611582d2885f10bc26057a3817607129fdc3ed27f55e8603c8077076d578620c82a707b5485eaf0921707b95e7e1ef86a10d561fac39c85d8a9671064a59579b8eb2110cbcd979d8a2e5e729a7d2e511864d3abcec4b10b915e6ead28632af3310bc3565797885e118abcac287076d5e4e21d84d8ade75bcc1ee5791845e00bab77c4112ddd470620b91c0af1f1dc42cb8798af1b1964bc5c21b0c715e260ba8134af0f014c23b802eaf0b09f412d57838d3e1762889c46d22255e0627d84da89c7095c27154ab8f1252aa763cec71d86202a7dcd0d31f7214e4861577f8a2e172292ed25d0d561752913d22704b95df60c783daaef7136c26f804124295de63d2851712695dde1db8364aeeb063cbb65773843618f2bb8c63f2bde08d2bb7c18f29695db6197841307bd5dae153841707bd4eee98885190bd64eec4b257698d861c32989c6df0e164c4c97853f5853e4fd2bb3c2570f1255041c7865907321e5a8e0c2a723815d9637183110d861c24166865904365d8210cc2a504a6086224fd5412286127c2ac91b30bad5d8e3439200aec31ac43a9862ea4331d1419692190bb15d7ebae819f0ba6175429784bf005d5d7629684bd0ba15d6e25c80bb0d9e1382bacc4b924095d5e01f8073007a01c41db835ea86312c4a1893fcaeab53b41b0575384560862ba8c4252e9f063cba6c329273d5d2e1af953f059606b42eb5293848a4a4cba4c65b2649) (q (ReplayFast.packedGroup 6 0xdcc3cc58cf8f0663cac57c52b2f0e1634b90864ea283053c3c587310e664502bebc75f0c7e5f5cbb854738ec60fc4a3958518f4a1f344b398af12c953f63a7851529f94c06980933ab07b1454c1e58219016235c4a09820afeb088ca4b8913069d58e6190829504460f2cb1c834eaf571b7c3c493d4ac971fb44a7551788121b6c14d9516a57b1d3c28a859710164af28a0d64b23f50bd617a9141315a31eab40cce718f659ae1fb98d28a7f22ec44642f585ea450435f839517ee0c843a799170eda59ac67986130f465a0465584430d6663b466d85150b2e202c48688d7128251e429f83452f1d5a0635f839517ee0c84bb983e107fe5a0414a8b5caee706448ba566b8d7e298c52f87a30f5259acb018b5d07c20ff414a8bf706425a0465586bb2ee610245d886e3307e0644c768cf52fe6336c30a86d3095a1454bfa5773b19e32f2b40ca6314be5a042048bb103226432b40c3c5314a4a54289896d27e2176c3e852f5a59223dc2e1464b8a7a4bd42e143c38d560c0217acce705ea100c28b99170eda1e8c3a783c317ee0c843258cf30c2624d44b2876d0da21f42325c3210a2e645c3b6874f0c964fae1f098a48c97580c8a043c3a282100cc8b876d0f465f4465584b1270e17ac20e8cdb17621e2c36d829b240225941e18cf30c261acc1d943c3a2825f4465584b10d7e1d8c28b99170eda1d3c29883c30c95481e9d98cf28da317b465e42f585ea339a325ccab0f465a04b958b5d19ea0a5435d86150da656a21e1c725195612c43d185312d025cac5ae8cf5052a1aec369973507865eaa17ad1410a2e298452e99170eda1e8c3a786d107c20ffc1fe8b5d17ee0c843258cf305ea336cc5285eb08122ec4c1f8cf52916259c942464b86420a543b687a30c261ad411188ab0e524b944328881252a525c99d82c106920f14332866301b60e8c204938c85eb1d3c8a099170eda145c0a7878b0da20ff45fb832107c2298c52f87a30a621d7cc52840917621b8cc1f8cf50c2a481ca4597c70e520e649d196492c8e259c4a188810f2e192c17a991d069219649f597728da3145c3b687a322821d3c29898bd2c061cac39887330ec633ccc288bf70c260c8449a88e512862594c8e8cdb0b2e17ac8f493110ad64a1432c86d108ca193c67a591d829e162c2ed87cd0db232f29aec7a3317a580c3b18cf317ee184c9ae87d0b23702fc1825919a32a2432c8bccfb228264563c2842112591f0e3b183fd0f85644e28a874f27aa5f2c67a59118cd61c22c87c6dd095e249ac86c6e30f5a1b04c3f58138966604a8a0d14119f14b0e961813ea4cf499c4b3590b81c2642613b926eb20f1a8416859058d7a18dac81c6c3059d63c6129838ea28314c4c7885b12282336c2cb87ef226553fea7f87b2b20314c42d887ef19b6165c87c58ff88a210e2c78d8ed31e106660cc84bf0bb163f632d8950b1f709dcab258f98d860b42beec6152fb963d632d9496a50f0f9c14a86b9250d63c68a08ce719f61db4ae6d3db1979450667c914131e21e1420a8a5f065e4cac0cd95ccb1e3450420a832f0f0a528cc65c74f31b6339c65e8b5d0bb61ae4c3cd35f2631592e2c5964b0b2145062109140a7ab1dc42cb851511ce24442b593d523d14506c659140b05f0f9ca73514188424502b97c3e52e5d4506c3c98f50f0a1d3c370914118f633e46738bf719b6176c28b937f07ca0c842cb877111ca250c3db856b0f2a25642328659305e619c67a5879b1e263d4c3c58f7a3ae51f2c3cc785064e4cac37086c32112450467c8ce719b660e42ed987919e625649fe58f58f0a63ce2fc98dab1e31b8463d8b5d19f2339c1f394e712a64924c398cdb303232f275ec9651d7a24d2c29c19b273d5f6612286d730a55d1e3c58527029e17d42c5548386625f6299ec6cd0f5a0a74371831129064cf41669747282e1b343d6875f045a1d1c19998e8b1df1b2414e86e306221c3438482d10ce2585ac76c19131b95a061fc83272712509c36497b50ece5ecc1d583ad089a008404183192d0163ae14e9764add75bac34f988cb1d31aac25e84bf2cc600bac73c75f0c7163963c185f32c11638e3c18746b1c31afc3f687c0b1bf086c1a458dd8bea0622bc8d7b32f21636e37087eab1a7634cc6cc7333179635e2ed946cb1ab149c2f985d8b1a7634c39898bcb1a7066c1ee86ab0bad634601f803d06cd633e36c84af0f9d633637495c38f06570ac65c5f731931b848a058c78732110c3a788b711b651e4954821b0f260d7c08c85429a67184c69958c58da65cd29c3d3870fa1630e1ef873b0fd563064ae9368ae571b7cb9558bf8f0e51aa434c6150dae091443458bd8d7e1f228c7d18f23c95cae335972b0c6d62ee35984430d7e1ea4371831129060a74256953f05a2086c05484d128f15d1e20e9746b17319643cd58b791f64792c5acfcf226614e488458b3834a5daac58c5ed263162be964921b28c962963d198a4b15b0fdc929582b8f4e45b4c1558ab8db64802bf9d2832fe6175ac54c41d2ecd629e3c492f0ab0356044a954e38ff61eda8dfc41d237d4a263d686e3235146ee21b93348c971e8c18e87452916162c4b385db25090bd6369814f0f16163c11f827d04a646b48dd817705ea063429594e30b1a176c23292852426192a17ac6cb0f5206f40f680b305ea14ac08b9288a40f) (ReplayFast.packedGroup 6 0x1b645e355cdaec60f32329c6df0ca553ee9e38652a98b1854a9c9324a8e719b43c386df08ea193a9c3c61308865f8a890c6db22414d760c680cb03e5481e059818d0381467605984bb09bd1146363921508a200ba770c16902a1114622884d885eb0bd43688c3a8e431d3cc1e46d19dc21c8420d92070e420fdc9ae8ce70a2e33ec3d192070da21c843b98ee10e9e46746798613082e2ec4c888967292a2fdc0c794c4a6bb481ca398720a40f1c847709207083633ea903d20707c233e439087731dc21d3c3db8953229a105cc888bb0a42f0a8418d5207a42e481c67d521799f21c845318a5f0ee65734a0f8ce68da31c8436883f7242d1b463908ee10836485c8608ce719f61dcc7708721082e2ec4c8889670a2e1e94201874f26ba32ac3689386a6bb5f4431a8bf70ebe52543098cf2a42f1fbc903c72108363b82860c72128e61c845318a5f1dc21fbc3ef819b242d1f7635e87672f211c8686083e10fba1c8463d83231dc2100c3a783ff07fa2d745fb839b2b22225c43d83490446481a860c7dd26ba1c823eec7210fda4302390c7dd19f2430463d87a714c6297c3b98ee108061d3c2118bb105365bac673851729f60f941f38bf716ba5e5c67995ed28b232ac35b84b10dc21b0c335872119e95e5e67c851718f60c8c3d387730e9e5112b75cc7b06461e9cb7585f719b64fa428a8cf52fb232f23eeccf918f60c8c77084031dd22d7486087db0fba1eac3d38a6314be1dcc17a874f0a62108c5d8829b2f2e339c28b94452e5e33cc5fb97992bda33d465586150d6e32f4c0988aaaf2f108c5d8829b08063ba45ae86c30fbe1e9c5318a5f31020644655972f0d6e4da45fb8953243260e46798613321e32f2860cc7b1dc20bd467d8425324243041f0868b07fa2fda9aec6bf0f8d4306c90935d19ce580c37186bf19e61ea45318a5f05ea14c40c8987f072a6374bf98cab17ee0ec42d88cdb2f2e110c1cd85972181648667d83230ee63b84201874f19f21fbc7748b5d324233cc65e86d932760f84c9b593bae4e4f32c9cc51728a564dec3d98eeb2430c8c2018ee916ba1ac4c9083e1263e4f34c9ac9530d0e46548f35921853a4ff4ad7c95b25ca5d929aac6e72b5d4c9e9aa84b90e624c9c0f185d6a64f64843e048698dbe1e1c335864e8e431b5c122861510d256a418393270e4164ce36187088fff1ffc1e258f3b09a25a2ac0c6df31e5514ea2986790d0256043d94f1b92ce3c6c96457b78dca1e04bdb593190f60d22c97c6c129a564b636f93d4b25705142dd592987b61a84c4257c38e9e5f0a225c50d08961362a22c613288a4ff2c93c04f009a07b2a63d4c712b164962dd858cb223102cc5558218b2e1d3cc1054698dce51a4c88832b243211dc0cf54698a4e51a2c91c4b90c6a648639885d08d170e6c20383230eda1e9cad8868b300d4fae20383230ba2175c2ed817d27d61f42c8fc72b1259647632d86b52fe9645e14a95bcac3f0a0cb85961eb227091444b888506f54e5e03c80c9272d519635f875f2e5508064ac895325924924a3241ff83fe016410059118f0e17d429385910b0e193cc80c1452e4163ce35e9910b1a712a428858cb8536643ac0cc29d2b1158a6b1483cca3a34a6cc2889670d024b22774c29507ce60bc94783c49dc33ba48e894731dc15a0619b83d8a8e716f4a2ec3bb2d013b86770981923a145461fb91509dc3339c28b87a505ea30ec3b9874f0a62632c67d98d328e616c466d85970bd63b84484896711ce2444964945d06de5e3ac69d8cb19f6474477482f51876102c5d8977d854e5c7e1fb977ca8e7339c8e88ee931a6632c67d85170f4a474477482f518761dcc5318a5f0e9e546467a878728e62fdc1d8839b1d665c7cbbc823f12864bc432c9740b1a70fdc18e98cf831e0f62c26c7a7052a4af2bd4c4b925554af625797a8a3a3474467d8ee90d7e31ec17a92bd18755f1e2f78cbca57b101c95e535d8a2e0bd461d8cfb0ee61d3c368840706464d729c5c74f27154fae8b783cca6bb4fac9ae52bd9dd20bd461d839517ee0ec41cd90bca3a331ec95e85db1dd21fb48e852bd9dd25f1c67392bd0f0624b2be3c51705ea30ec19198cb253a33d4be388e523a20bd461d87730bf2336cc268cbcb1971fb477452bd8f4e14c42d898d319b53ba677492bd0fde606617a8c3b031e51445fb83b10736436aacec39b217d3ba667c92bd19f61fbc17a8c3b0ee61d3c63d8323080e3ba4c8098ed19ce145ca29c7a1126a4b244b2895929fd4af667c82f518761d3cc678cdb0a2a4af463d94530bb6636caa8873b19ea18543d094a330be2d745fb916b2b3a254aa29d45319ce633c66d85970a2a33e417a8c3b0ee64dfc472856b30321e0467a846d1979606667c92bd18f6514cc2d98caa8a74af463d8a5f14c617dcaf152bdb19e336c28a8cf90f420bd461d87730e9e0c8cc0c85db31b6554439d8cf50c2a514c95e8959023260bc9fe87b716ba33cc1f083e528ee2fdac0cd8f319ce0bd461d8323319e336c28a8cf90f421d3cc0c878119ea514c47b895922ed606617a8c3b19f21e84c678cdb31e6339c1918cbd0dc26064c8988f6b1e70bd461d8323319e336c28a85310b6233e43d0874f31a6176caa88cf528a62564c4093691955634e17a8c3b0646165c28a87730e9e17dc78a90f7115a202c475894128ba))) (q (ReplayFast.packedGroup 6 0x9244b6877306461e9c786876902663c6c67485212af6155c251958b224306442eb4f1b8e961ac498b4f0d81da09245be83e512ca1fec9fe8bf884932df41f2874b12ce24444b684070ee60c8c3b286c92f6609241cc912113963c34c9d8bed22e2116c05d93cf045a138425d923c9e1b25b41918773080e2df41f28249073244843a589650ff6259c4888f1b27a23c32890c13328bd3c364b287fb17ea4e047864f1ba8b24d9c786d36917d909263b286c92f661d2c4b389110f321e5c2c9865928b218e49b38637139608b45f684530d6e57345fa8521033e154cc3f85d681db09240768f1a8f3b10b422f424999f23c340768ce30bd629ec89087690266259490d896d0ee6166c9b9879d19660e64ca783631a021d14124515b8eca57fa890c0ed12ce24445ff875122b633e2121c3110e1508c6b75842481db03b489080ed1e1a648466a40ed99f214c412181331e1a147c4b2916d12da101c1918a8114f64f141cc835f04923404118823316ca0a541e6817d0ed204cc28f8553037e070c2d685af01d909262f083230ee6101c4b38885328625ac3fe891112d24b944b6874d04914f167868531048604cc3b485e10a3e1dcc927879d92ca486c4b389110f321e7438b874d0cb24d446809367196543762c9943484871f2c3f78f0d0bc2156c203836b076256745ff896522da259c488888510f6101c3b983230f4e0e6c3a8959121ba3b3496481e30a36147480a818104853c367868cf8a2431b446bd4f0d9e1a656c78d8cef080e1f2c3f7836b07761094ace896d0a4204cc3b4957b0aae128c5e181bf02fa44845dc4f0db2b633bc3e587ef12ca45b44b484070f4e5704c7782952b22340478d8bff278a55ec6598cc50606248478655c1ab823c6aca8c59b1add57063d3832312ce1d343b986132592144c311891112da456cae09959097265428adc77319c6456c5ff58efb1de3c6e3e587ef19c63c6c66a58efb1de4f1468058ef9a021f2c3f7896d31dd59660ec9658b1df63bc5b2560d8d861b8cb06559d86d60ec4ace8bfeb2b763b467759598e9a4c5acabc3030a21655636989249e1b63a427e8f0cb26f036493758e98db24af28c5c5e7231561fe09598e8b09f1a34c9b578b8eca5e2c2908765307957064b6877306461e9c290957b02661da42ab84a308be5a6cbae93eb0bb619fc98b929a8c6313f4ae0424982660e64c27995330fe164c318843b2899090e3b9994307365d041be837b0f32056c09d826b106e20c44128121069a00dc1218248b07b21ec488983d0699654e3b9879530fe1e62c6bc4070646635aca8c67f27d5653e3b3813308b64d942ab855102f61d141b153178ed204cc309896912ce4b9448892c90a2650d42ab859308764c5ac3fc7930c121814070849530fd635ea29851327d6174433f98d6b29b4f8430254ff928625043fd914d29fd652e22d975ab29351649e8943490e721cc0fd53cf8eca4d9c22d8659279e153ac52c91131494c5e319879904364c5a218c0bb09725074bad84a108c200b421890a3328f0a3c9f559458bc251b296dc15b25b5650e024804706fd6506360850d08aa1c2c2558550b02f1adcc0b593f8c261accc63593d8ea20d2223ac4752c2d64ee35b95cda8da4da4a2985bf12a645348ca95ccb26f12b49f5593587ce2df2c90c7730e9e4742c63c7a70db60a6c49247c58ec61f12a3cc74d06460e6c111959107c664c444b468b88861acc3a6877307361a2c3cc894912864b9446c9479068e150ac52c59f318e1e62bf3c7512e81090e3b9837b06fa1e64121815b2fcd61fe1cf839d24dd474619187a70bc2145c8e851578962455a4b1c40706461e9c1e6896327d6225c3408936a2b7166c8ad58398b26153a78dc2f50b3e1d3c3b983230f4e156c2f285150b623c6c94d57998946155abcbc1e3037d46eebcc85ed237556c621d8556a34b1d34359862e92db0f844b68b7d307256c48d28bfe89ab0c0c26a55b187c2101c19187732b622444442887b2a2e5e5c1cd87512e820d2c1a4837d06f609ac124882b2a6d09261048248b0730f845be896d30710bf614e86e306220bf28d2c3f916c92df63b9874b2e4d2dee2f0935092db0ff45bd896d0ea22df25bdc96d0ea20f8414a95bd0db20ff45f7496d87c2101c19187732b62244443d98a50a262dec3b0896d073660f41a5496d92da0ff45bec3ff168925b61f082952e7256f494a86d912da2df494d8d7f997a178465d4b7d87c25ce494a896d2536176c3b98407064662942898bce8493217c42a82492742089a5bdc3e1080e0c8c3b995b1110a61fc1cd837b047e2444ba08799234a166c43d834904361964bcb86bf31ce35fc1ff8b7b16f24e84bd78b7c9aff0a5411195bd1ad21b4cbd78d7eb0ff0ff4bcb8bf0b07b1e6408c924ea34b0f843b9840706466294ad88911110a21ecbcb839b2e820d2c3cc837d01f6125c2ae91a4afb31afc3e0579787c21d3cbcb97d90ee6101c191983d2b622444a8b8bb90f961b8c36887ef0b3e1e5432c86c32c1960f61f08b6530730a54ade97e38db23312becc3fd2fb145962f39164afb30f8434583ff07c22d1414a95bd0db22fbaa49cbf517f2145ca4957998db217b43ea57978ee65c9abc8c6d90bde1f525e3c6db178d5c9e19184072e4e1ed4c9a993aaec71a5c34f8708add71e1c3738650978f) (q (ReplayFast.packedGroup 6 0x257448887fd25de49e430242498e9e519459d86d10b3e3594370839d0f0614c43b983230f4e0dac52d8a5717ea45745d784051dd22d6c1fc938919d251149fe86b111062564c528ceb110a24441248ca925de0e6432c8651047e56341bf892f06be04dc14f82a3025e04a4c5753898e9e4e24a2c949312b1519659d839d28c9524e32c891125dd51a62578928a8cb33bca2fc7ed12714576c2a8b3a9217023ca9048d3a74e4bba441d3fd12165d223fcc0bb05951866c2a8bae8c2f1b143af859f0e9e236c488915c873b1b44370945f0e9e1dcc28b87a7064651142cf8d650f06156c2fc98550fd6100c77488830c2a19e430b86190f6625644a988db110a244492491952ff614ecca192ef0f3258a4248839d030205fc33389010ff1220e3b9874f0a2e167c19187a72ef24b2440588831286225c47b88d725de1e64b14853b0a7a19641cf839d02fe12445be811f06fe20a44698667048a2e445d994591685517e28b87830e9e0dac49c98550fda1b442cf945f0c2618546808d070d7a19ac9788cc52b1a616431d984911ed517e3b9874f0a2e0c8c3d392c911ee513ec2c8cc4a7d7167c28b874f2ef24c5a759c39b172135963b9839b07ca53943cc4b3b81da3acc678874f0ee60c8c3d385170da2167c59d94451aca185433c86890f6625644a988db1222492429e853b25de1e64bbf8491073e0e741cd817f0cce579c08f4d658e9e1dcc28b87a7064651142cf80ed2ef24b244a189590f324da4a30839b27a12cee0768b3b1aca4924c2c53d1950a2a246818cb5180257b45b34b3b96762cfc2cf874f12062504ca985df1ac94c2e191930aa70351146814eb38da203b4678859f0e9e03b419185171d654c5e405894311ae4576b7e92eea183340c9c38cb49d671afc3b9836b072a3acc6004ec787365f32759c39b0f3225041d88ec696fb03eca92496d85360f12218c191313903b6076929b0862101c3b992010db235fa4b1cccd0bc2332a345c697229510c6203877301da480436c922f19821874218896d2536176cc918ca332222ea45208a4512c614c43d486d10b3e179465c878728ca32fc3458bef0ec651a24b1c43101da101c3b992010db225b46b98cb68863101c3b980ed240219dcc88896d064610c43a7896321822df4c9a83e532722d6c5d78bf5053a620c361831119520b34ac493690436611c674496388621d3c076929b0bb6101c3b992010d0e258c860993501da4a6c2ed84070ee6480436c991112da1a5c5aa8a4514822ea4759831127ea5d7a4b1d7d312c543063b980ed080e5f8c9004431886203b4203877324021b64662993516a93c6eac291a49e1b4b7c3d947c786226062218c77301da6444203922f0f961fbc3e3874b0e9a341c5dc84311a011f1e3e587ef080e1dcc07692010d0219dcc88929b12da0c8c3d387c71132225c94a92e52592257c2898f0d22ba3c6c860515d8bc21ecc67c50c199de2ebcc758ce89e37176c5e74f0d86461dcc20380ed25361f1c3d392010d02225c96489110db232dc289877332923ace203877301da480436c8cc517de0f945be47c78bb6480436c8687079a05f43e38cbb2d5232da3e3c5e10b7e514c67c443186225602076c7c70e9a1c543a4843101da25a44b687a70c6a580c5af8cad052a63a465f47c78f8e03b43b1896d31791f1e203896522da10c4191877312da259c0768d730f8e25ac3fe89110da264842cf879907362d145fa8295079a05f48ba8bed22ca2fba6b9c6bf22951f1e5ab959117e110c607683fb086115766b9859b1acd10c607686cd12da10c43a487c8886310c42de836b076215744b38911110a259420387cb0ee60c8c3d383bb0f8e3c34a4995192ef20e6cba086131d660decbc7865919ba33f4212823f2dd53c364888885080e1dcc19187a717e2333c1cd97410c264e841bd86592592334411f85192f5e33223e3c0ed12da580a218c55d12ce24443b9843119962fd41cd87990b3e339a218c77301da1b344b687c90e62613c39596030aba10c43e3855d01da259c488896912da101c3b983231e1a3c6c8ae90c09e372fb45fc98bb327e2e42786c911110a1dcc5f88ccf07365d049d0837b0cb26104668455d81da1b344b6914a84932444442877306fa0dec3cc87972742157411f865919d6515c66c40ed92ca1fec4b684070ee60c8c1dd80ed0e962df4c9a824925ae3c6c5ab993926d22d6c7868b529e371d2c4b389110f4e04cc78d8b5f262e2d6cc9d8b5308b64d9c9e88550a62f1d2c4b287fb12ce244429093cf26d22d4a124c24901da1d2c1918773080e4c5c9c093eb3272333c358994519994fae9c089650ff64fac9fe8ce8a7d71d2c3b98f0d270225943fd93c527fa32b29e2c74b12ca1fec9b453818e9625943fd89671222101c3b983230ece1b24a2c97b30cb21e5c1cc9381271264ecc9c8a4d2bda32929c0c96d0ee64e029c4c7670d925ecc52d93692bda32a29c0c23306be04bc9c4874528b2509c25287670d925eccba5828927025ed425c9947125d4e0601084bd01064fac05b828f05a54c5e12480ed16fa0f943a589650ff6101c3b9832317e264e49b48bf517da3c3625c98d6849303b43a5896d080e1dcc19187a704923c34c9d931702663c6c65680bb038605f4a278cf2a62f1dcc203874b04922df41f28bf90d6265145fb4f0d81da) (ReplayFast.packedGroup 6 0x66466b874b06461e9c3b986c3061e339423a87650c6e5f6c28c8cf1329632d48a9895912225e2c32c97e68c6f185433c8d090f6a19ac4ac98190c7111d6076830f19ca16fc43c97d32b3a1d2c3b98d03263e2564488983c861f0c4436180ed10f22a24542819919ae1ec4371836b0a3e11d468187650fde1c3438495810ce619c41878083026216bc2a9447586220a7436180ed0b7e300443c97d32b3a1d2c3718323263e256443d891106925f9c9d0821b0cb23424167970f26aa02ec23a45bf81da2a24542819919ae21e43a586e306461e9c3b987690b7e33943e3894d16ce1ae414a87b512b625644a988c310ca465448c817d0c6e144c28c8cf12af664342e98593196a33ec66385db26ad18de405948b0c261a246848d030cd61af431b917d26ce10ec27d84cd196925363d887ef12991f1e099876915122a143d383e107ce1f1c5b386c3053a0c44c4182d127ea02c491e93810a3233c43d6957b0aae128c8db92c68b7f06640768cd7150e2a0c43c874b0f62147c67d87ef1e1a25345b386b9052a1ed44ac895312ba24448ca87fd31da246467895890b7e4374ca95589ab32331a4a6c29d07f2620c4a68cb51a0656bc8a94f0d87c20f9c3e38b671a060a743588f0d2ec9253614e831107f2562243cc2d701da0c8c0cc877319ae343c3b0975d308233ecc5e8b672b3a30041f082950ea25d044a68d0319ca166c3cc89491286247c43c8349043647fc32c866b1a1245a4663584789622492c20c3fd1ae560f63cc859b19f560868ff95f50ca15f6e3a88729126a22044a197dab03321ecc6f580f87fa580abedc3492f1a1e5abe9c3e518015f369d3931eac3f0c5cb0f444b896e112a993c6cb264d5e4635a98f4aef31e94c4c569b8f5e62828d4c7ad2351579e36397daa34f1eb48d355d18bc25742a92c7772f2152e63ac94b8a92f1d549b441a18d4a0682954c759255149e635a9496a27f0fdc0cd83dd0e6649e489f54078ea2501a93fc73324fd4b1eb4d9744929b03b4963894d1a1d4e5e36483f90266509c11982d328ee114c0589706929b03b41b5894d2a4a49141fe959d24f70ec486d494daa4a147c3b082d701da1dcc191836b0dc61afcc5e839507c25674af397cd129a1e5c4a18a891802340c8b688792b220d241a5840304360464c73863f0aa61c0433586730b5e4e5c93d494d8d760a5407686bf072a56743b098bd07c25d7428f877306461964bbc8a871506300468198e7043657d4c1e83492f5e218c4408d09057e0b044a6865f0cc2036c9c685a30f315f3614a80ed2b3a0b5c3b983232ef25d065438a832e823002bbcc0ed19f5579e076975d16cd3c6e32d8f1b27414c1635a949704464c12963d2c701da579c65a575d87fe5d2e366914aae831ad4111834910fa22049728865129a525c99d82c10f32199433180db0b464e32af3c0ed1a1e5494af987a92fa203b4b7e95250ec21e1c30e851f0e8e0dac1d8959d0dce579c5b355f38cd64d9aaf3cc011a06088c82d82112be554960cc80ed19ad4b1ea92819901da579c9638d0eadd71b0437180bb06220a7416784db0a9a5c3a963c19901da1dcc19197d12b3a5bf4b75974119ae300428f92c6ae8303b4ace8c011a0657fc5b356fd87fe61eab75c0ed1a114b1e8b893cf04364b1c4a155ff8d6a196ca4b95852741579e68783e12e76335aae6c6b329c957061919913261547b614d91ed261510be050842e8f8f0f841f283e718021f1c5b3559d87363002a92c0ed196951e63c09866a62f03b4681947916cd3b0e201892c9acb19e4abb46d18d2e06442ea42498d7e0e520ccc6d11aca1454124819917e51b4698b8d650e461d3c3d3839b07ca603a0cccd650a2a145c1248cd9262e144c761874f0da2167cc408ca726d21adc4ad88c30332176c9ab8cb88333329c52a8a510a620664baf975d00521f7466e94e519714c5e368859f049214c42d8931722654f461098260a62f09246b285151d861fb467142eb85d6626a6b2cec7049214c42d88f110da21d3c9e88ec71aca1dcc3d38323288a3b0c12492c9126a202c47b890712b223944a188d726d251843d997fb2a4a1abc33e856f1262654c2ed959d30424c5c3988bed27e22fd2acecce9310232b2a92ccdd14a229545f98ca72bda2d6298bc6bd262d4f4676382490a624f449ecc5b11e214f4617a824927a2338c53f8a7b1d8e1d3c3b983230f4e4b2449a89071286654c2f18cc4a7a33b1c76182490a621fb42d89132a1831e049f498670bb64f623e2c3fd0f893b1e2cf82f49d8703b41248ec30a2a3392761cec704921d3c076877306461e9c6728cb50b2e43049e88ec31a1d4f4635e80ed049233942cb874f1aca4da4a928c009d8f570407682492b3a0c8c76386c109861d3c3b987a71a1e51146b28d0318024f443b3982f0e422562ae0c0ed04923392acec59719c93b1e3a7877306d65f4467283b11802165c763558ba43624c298bc7670b3e1d3c49a93168adf012c023856eaa4b25643b3872191b624443904ec381da092467285150ee60c8c3d3836b0ebe1b14c108395076230041cd8ec291a7234c9fe55198d8a5ecaa72c4432711524e335863aa8cb01dc28848d38cb6234aa12c07b2849068e25781a2a71313f4b7d52798d2e1f22124d8ed04914576482860496774a3c985439d8c2e23da1bfc59f12b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc2cf939926fe24144a192ef0cc2197c8a752b58ece0eec9c791a8a2ef176cc3a514f8c1218140b180e12d15212e425859f2d721d9c3b1872f0e5631f4370914f0bb648ea8a7d2910c1233a448287fb292e55ac65697592569212e2cf87671096453c63e85db2d721d9c3a4873119d232fc9ab941b1959453e3b38c7d0ece1cac932981919d1212e3b3872b1096176c63e88a18dc248ea425c59f2d720cec3a4937f120a4d64070884a896b145c4ac895311b6492429d9335229e123428384b52ff1212e28b884b12b2236c29e815d2fb5212e28b948d28c245dc47b88db0a7a05740fd83eb1142212ac0cd8970fbe601e399873107de066c1ee86ab0bb15f6e28b895912a6236c924853d28fa453c07e811f01264c5698a8822881f103c17a578b8d825a6a8d4d78b18f9228e3b38bb2881f1d9c5d9840f114646a4a53c7671a0546a63a496b90ede1d9c39792c7294e46a494254a78bce32fa8d4c9650ff6525ca308f8b96be33a49448cac989b179cb5c92c70ece1ccc626819918fa62cc674440f881e228e3b38cfc911b066463f440f8ece103c5d948898af616c2207d7db2f72176c37496b90ece1d8c3a4872f081e250c3fd937f292e1ecc6748cad23524ad2207c76714ca29a4bed97b90bb6107c374836b0ede1f2c2cf96b90ed20cec3a487330e564bbc3cc865f0cc20e641c88137294e058c1d28889111a228c8e780d3081e17e40f385b11f15529e94894a719d2570c66e57db8ece2ecc61e819930fa31f2bc5c19918795d963a4872b11ce24442b698710f315d0636c85ed0f99522e259948aad731d9c3b18d00ad570f9cb7455d998f231f463a92f718e14f0e27e84af278557068f295a529714fb63aa859f0eda4fb2ad7c7610d965cec2ab81b909c15676c1c8604ab134e3413982750f2d4d7e35b871d0e264d7c9a854a1a40652843e888fb0e3a2deaaa4c2771b25548e25496b8a9171b649dd547789fa178c8c2519989fa178c26185310b2a44bc892919912414e5e0c8917aa4ef064493b538f884263229c0c4212d554d562f49360a64b1db43e653178eca18e2963c5e127e549ce18f875d1269493e3e9937f12c947c638b87b2a27f12e4c6a485184ca2142766c83310b65522543c08701852a0e2518041009a03a495b491987e645f2434d2a908865f922e4c5170a7511d625c992e8533038495d4297a3e24c9210ec7a526e614649d44091861e32140c7830f190a024468783f72ace0874c6c83dc843b0244687830f190a0fdcb018d0306d61a64150839516ce08ec1d8959d1802088c82d4105b11e44fa048ca89150a0c3c642836b012233c408297ff076104161878c85012233c45448a852ffe56743d887ef21b50246663810517761b742e48c01063e56741b583b1123232d43a587a10f622a1c541830f190a1dcc0c7821d19f61fbca1e8ecd202a256c10088cb302e147428d829926620244939421d852e331a082c5c918020c7cace8919196a1adc663874b061e32143b9924f07c20fcc3da8b6712b248dc43d8d03069208740c7976b066a0cdc08282978bbe33ea082c47519ca1adc3da8953095e1e845428a8715064e3c10081050a3649cc04282972fba3424bc38868a4e700444208182a49f0c3c642917d854e063cc0e45c9923232d4663830f190a0fbc92791c106520fbc25786b70e961e845dd921116ce48b430986150e46340c684876722fa2a2454293350b9217a40be98bf19c9493e48c8cb50e96256c9b44f258d825dac3a192a12d3524669398b670e961e843d88a89150a0c3c64287ef28c2256448c8cf1283e55ccbff83e11e4a335cace9807180124669398b670e960c3c6428cfb28c2254c924895b0f621fbc35c8cc70f420dac25998591262335c672924f21b624641d8527395122a141878c8507e6507c67880bb198e1ec467d87ef0bbe44ec0c79273254524be36782a107e624bc05d845b045a064c270524f873246dcace5237a2d60fa4111993112b148460c7939ea36f0fbc0998769285145f647d98c0a1bb14642f493349e1b5de44a9494daec24b7c9fe491986521ebcaec8d090c2a246425684b9245a33c45dd85df0b8e05f4bb54919a46e33c42ef84b30b8e48b40be976b177521e621d81190aad11d62f49210861f03b418784750e962eec48c887916ce1ae41f38b3b0f692466202819901da335c3a583230ee65f4c600930b2e86225c358867b0d6e24446818513279e32d243cc30f01da2eec2028a89150a066466b84750e961ec41b583bb084a1dcc3b4813307f218dc681891907320d7c1b1821b0e8a21e4bb092e51292493c3ca487999ae2a1454486371a06196c43c8d08923311d4076819919ae2a1454486371a061ac430981330ed20c3c5dd84050e961ec41b583bb084a0c8c3d387732526342443c87971292250c97289350c5a144cad848798dbe335c1fc81330ed20cec32c887912325e540a9816d02f633ec3f790f90b363f045be8ff292330d7c1b1958d0e764bc243cc6c30fde1c223e3c5510a46117a31bc3f90266509c9cb947708a6548a2dfc0fb100d11d618780ed064606643b98cd71a1e2eec3b0975d080a6104c5e959d18020f8449f93172b82225c684887b0cd647fc10d993c861f03b41dd836b10f21ec42df83b12b3a5f4c18784010fde42e2187c0ed0b7e300443c97d32b3a) (ReplayFast.packedGroup 6 0x25644a98911229a5d9c3e686d91981198620e8733195e198412b94ab22860e642c7813708ca5a346534c5d989a2db420786b10eda1d2462e8ba7191a31c262ecb6d0eda525c4a9914d18ba1f32626cb6d081e1ac45e3876d0ed21d2461a8c75189a2eac646c40928d931365b6876d0ed21d24399841d189a3344bb382571282163c8a68cc9241632da1acc76906b232946659221196d0d661ac8b6d081e1ac45e3876d0e921ccc6b693f3187232a46758c79292e51b44ac840308122444bb38bae86b32db45e3876d081e0eec1ac8d6d27e630e46548ceb292e32344a986db2af10d665b68bc70eda1da461a8ca51996104c9018c4d06b21f3436d8baa978f2db43b480ed178e31d48fa918f178e103c3b48733194a332ca18920302fa48d4bb58baaa3eb2db48c7840f178e03b43b4873318ea29341b598b3034a475c4a9914d246a2eaa8ebd31f07c25d5c93a518f978a2f1e5b6876d0ec647d45e38cb319de5f8c8c74bc7a3ea2db40768763190647d45b6876d081e184c3b1873331660694ba68bc727221f544b487a319662ee45b291d719894e462058bb8a3eb2db4076876d081e1d2439986b123ea4e449eb98b328da102c5d353d781da31c29c8c6b10e92525ca368953081645343e686d918e64b7639998b3175147d63b693f30d6203b4a368403081631e4a608baea3af0a44c7451ab8d6a48b28bdc76319893e2ec968d069adb4a146b0c9650ff64ff2626d285189a259a646cc7923562eba62ec6d90db62ea2626c91123ea2db420787330e5663f4be493a08e5b12bcc9f44d188861acc361872f0e5a5d14188829d095a54fc168821b01521344a5c43598ed21ccc9c88c3506b233425e2c7690ec63352126d61504992e965e9954118b92db67c5840f2eb21ac496e8ced0ed23e2c67b9759081e2db498f8ba50dc61cc4395819122f6174c4a9914d0bb617d45e28d45241635b25e2c953229a4a143588bc51a9a358468c87770b2a4f5a5e2c953229a256c46194e5241634aa5d2cf8b081e5d645b6931f12a645343588749189a2e949918bb6974b32345d28bc5031e490c2019450991b1b6c3e984032bc6063c6404c4d9f16103c67b975916da4c7c4a9914d0d621d242f38bc5246a4c8c8eb8c8c96db3e2c67b9759081e1ac4bed8c4d2ad6254c8a68b6d176e320436d84090fa6179c6614b6dafb632047c5840f0d623134ab5895b25ca0f845b6876307ce1fbcc758b62afb71da466983e11f16103c35897592ad6254c8a696f522fa2edc91a8c40afab1ac4ab554cf8b2a533abaccb6d1a195c9e1f39726ad6b10243e954f985220eca8ebd6f5189d1a1e3e987d10d0e53e25b6cb6d081e3e2c35887a10c261da4398872b1986475c66985f730ae2edcab586dd0536256cc0b93f11961475eb5a8cec96db330c64096b519da2db464096b519da1da46698cf7081e33848eb93c319615ae62fb9856ad6b330c3b48f8b081e1ac43a48cd310de33dab14c29b3025578ea288c80a9231454a4845418a2e110c2a054a78d865c2c38654918b2a14eaa0dc7a30db212bc492889912d252441e253998d6a24929cac4432fca52e26d0c5951b4145063b49140a3a31de48e845c18812631c90087d30e3e1704b1452dda43e330a8ebc73128353e2e3b18d0a989b1da46694ab7b1ee55aa491d2a925be1ed2451c7a10c26604c448c95b27f9222e28b86b12b9521be28b85df2b95199e0ae96b4881f1d9c2078cfe8c1f1de4b93440f8ed2103c3b38cce896b2564488895b123e1dbc3a487330e561924be48796881f183c3b38bb32d7212d417a840f0e925184a4b87670eda4b1c3978f8a881f103c30788a2881f1d2425a876d2d720bd42cf895912221e6497782770cb2236c95a895d0ffa254c8a6840f0ece1904aa08c4d27da1f3430281630db2038424a866712462adc031460fad7212d417a86db0eda224490089650ff655ac357867f291a1d24a30896b0ffa25a4435859f29fe1e6497782770cb2103c19d872b10de066498992f109f608fc30782e502c6037c445486f84ee196419d872b26264bc427d823f0c1e0b9406f830d10de227c1f54891896a1b6c17a859f2d721db4207864106761d2420184090816475c9f687cd27c2259c302891125de1e6413b849502c6199c1d289231121475e25a876d2d720bd496387670bb633a463e8a6b14ce578a8d5c4112dde0d661ac8660a353482c2f793d512cd45de3a4872b272a4f5433e89590f6512d617a9177096a529c3b39758a2ef103c8bb94a6896b529c20784b522ef45dc372876730ea46a225ac7672d72103ca5385db0dca1cac2fc84b52ad619f49ca8cdc896b57542cf937f120a181407094230e9212d28bbd85f294d2db62f9980694d3167c4ac895311b624448ca83cd0e4e1c7c192853d25de63ec3cc484baf3a475ca4b46618e661cacbea440f85ea212c3b38d03081e1d9cb5c8cfd0dae1dbc2cf833b0e921cc49638b6d18fa0664204920125ba53fc5348a6519d232b4330896a96db1d9cb5c840f19fa1dbc96386d70e9245dc4b287fb292e518467487330e622db28bbd20119d2100cc4b488b911646aa330d2ef0f321ff43309176a56b00d401c854296db614ca0d8b6ca2ef197c9f885db229d212e17a96b90ece0cec42583bb033233f45348a6523521b848bb92b527325d662fb8ce8a733)) (q (ReplayFast.packedGroup 6 0x323a14ccf8b0ed231d45e2840f16da46ac9fe895b0d621e841ac86130ed20a643b8928a85332f142078b6d23ae46ac9fe895d0ffa254c92489591222239c35887a10ed21d2495585dd0b3614649b990dd2b8e49ac30286090f3215bc95686630cca280c14c52ab978a103c8d593fd12b61ac43d083590c261da4945ccc930aa2eacb148cb6a4d7256448888e70ee6166c28c926d0f320dbc10047f987f21fe26b5cd6b0cb61b5425a51ab9f161da463a8b6d178a103c35883590c261da48d58cb719966204652943d23f732444a951f5af061faa8d5c3590ed21cac5d596b9199546a632d9168912324944485177a51e4c7a7fbc6130d6651a49984bd78ee211b436a8bd69f17617c1ac46ef8ee24a2a1acc76906b21bbc66b4db987ce2d9a6c4c6df2779356e30991aa9a7b1b0ca434c918f4e632a469c76f11a5318e95492e51292167c977871d26dd21be10782ae8f3f1dbcae246ef96da3b1c3a48c911ab6103c358956b12b224443ca895b25ca5d8410d879f0732236c38e853d02320d7c1f08d3d0e5e36e46318d890dde1da41ac91a710dd36266ad87630fde44f2631cb6d1d8e1d246488d5b081e1ac4ab5895912221e544ad92e52ec2086c3cf839911b61c7429e811906be0f8469e86c10ec61fbc3b7835918c61c2436f8d0898c72db417a8ec71922103c358956b1ab6256c972874912b2236c48891e90f3e5d843ca871d0ee614f410d839902320d7c1f08d3d1b721dbc1ac87690e5e331c672959918c636242fa886e98c731b463186df234d36e63b187ef081e1ac41ac87690e921aac89985b1255621ba6c4c7670e661cc4395814f072649ac2c84d63996a3e2c9544d3d881e1ac46ad835916da1d244918c8d1a7a54f43b7895912223b1c3ca4d5b9ab6103c64886b116da196c1ac87691fee34f46c48db92ad6256c46194e51ac53fde7fb876906b2335a7fbc7670ed21cac36f86590c9e57f46ad8c8d081e110c7fb9108a2931aac26c4ff78ec61fba437ccd719f633c44378cc69ab7356c2078c910d621e845b6865906b2184c3b48ff719ae02446788c4527fa55044ad89531776492466397bf2c52228c0be8c85051e5db27fbc40f16da196c1ac8d089ac31dc49da4d5b8e624e5a688c0e905da626a648c3590ec6343a646c359196a24ee3b48ca5081e323435886e516da1d246ad893b30ea61cc2ed987922ee344249dc93b19222db26adc93b16da1b946388ca9033217dcc3a8c30992330c40cc8c70991b1d8c659493b8ec632cc1ac8cb5081e3234648841b2aa2176c9fe8953249224eca3e4c918836324264dc65908ca51e2648d897195132363b48ca4927705f4a28490fa716243c2a145c1ae8e478424e91488a87196c49d43598b8232441ac8b6d0eda1f2c20787670ec61da419d87490e5e1cac17a8ec70fde179c2f28cc51482291465c86b12ad6234c4ac8cc111b624443ca87990cb25ebc36f864f2bfa11dc2a18ca31913469c1098c8c8a87110c2a1910702be57ec5be8ff6989b10242058c2e9097312c0768c888b8317045b68c9106b232ec2f382f48b83326c5b68c4d081e212c0768c9106b21db42f693fd12b224442e08c33083a19822e0c40f0c261ac4648851727fa256c4a99249229a46542e083590bda2ea264dc3591936356c2f68cb88b831b6c2e04d5b99b2326e6b0835897af196cad9484b8ec6356c42591a919365ec45eb51a990960d642f6917a90970d6442591a90bda31ca8d4cc7910975ec46ad8baf06b217b45d4840f19224ff44a9924906b217b4399872f2ed605f4bbf884b095a5e2c6514f8ba5be525a6b0c5eb0bde32ea6adcc9106b22db4207876305ea17842f28d612faa356a6b0c6db0eda25644a98911229a48d490084031f1532461ac91d70bce46a2628cc9101da31425e3c39928910d665b68bc7081e1db41ac86d91ac21f328ebc76919990d661ac91a98ed232da8c7c2c101b60afa515c26f2ec114fe33187930c0a1824070850686b32db45e3840f0d620d64261876d06761d24515918f0f9a1b6417a8ec72ad64fb44ac93e10c0a244407087990f2a058c3318665074a14fc283518f881e2f1c35889650ff655aa7c5cc390cc23362515ca2b16da2f1c3b6840f0d620d64261874905ea3b1cab593ed12b2254ca3693e10c0a236c4738911229a038495a92ef0f321f343318665073e0dcc36c984b14a64aea515cb6d01da2f1c3b693f30e92103c358835909861ccc17a8ec72ad64fb44ac895328da4f8430288db1222453420180e1256a4bbc3cc87cd0cc619941cf86d925762964adf8a2a991b12e40cf920c8cc31d24399866098bb1d2439998a897a749249ee4b838c262e0c8d58bd2978f1d8c5b6876919aa3174671840f178e33bc3958cc50b2e14543b686d92e825b8c7c58966978f1d8c5e34c5d86b25ea4626c76319de1da466a8b6d0eda33e46628437b0b210dcba0435996da103c3b1876906b232cc66a8c4d19de3b1c97b4c4d8ec60d645e3c76919aa103c5b6872b198a1b64c768ce30b2e1454b718d070dbe46a2330d1fb07323b1c3cc45b584ae0bf21acc35916da103c3588bc70eda19840d28c4d2dd21f341f089650b6a1fec4fd91d6989b1b6436d92dc8cc32db45e3876d189a1984618949712a645343e686d9186519863a4840f16da31346b6876d0e66317420e8661292e) (q (ReplayFast.packedGroup 6 0x40c28fac1a52f3e1cec3a291f4949329245268082a55b014cb6852ab8d561a64a69528b8d9a1f22940c759270d49aec6a869f2b85499611f991aa45f12cc49892d9173548ae4b2916d12ce21ec4b4886525ca1ad414a832107c61d6c111927923ce0afc1a4918f069e18cc24882752641488e9529510a3e71464be542e58dae0b928f4c3e7052a475e20491ab8db625828bdc6d3052a1aecb9a514fa4921c8c99a5141882e5df289fc18f07eb1b341fa82a129a21f220edc38f03b60e4a878c7812e012546917921312a13e2e33598e69b77126c23e47198e321ed25cdc77b1735368e3d698330bb1367e10987ad0a4e17cc3c1983531a935ae3ba87d489ab13540de4d59ab22353e8b795249a97145c9f14c9981661382646c6130d62488c98f47bb8e461c5438d87250f75322631988b712b24c7a643c61d0c3619d2625d49725be52e2622d2e524f125864b08c450e325452622d2010e2625825e2c6b30ea61ed25d2c6130d6612bc34742e5880a4c2c12292fd05c92e8e142823697430cd415583de973b084c1b38363050650b25cdc6d523e52e663bb95ce970712ccb944b6d812e00ba597d4030b8d280e3d697de913b1c9c38e8409113a4a0249dc4b92dbd23467638dbb0b2a368a446c213007e00f41b24769831e4e6a3b3cd511ab11d8e0488c448a7f084c039803f007a01c4bbb440f911a30fa1acc60121e10bce947896c8533178c1ac42138a7e084c179829916da103c19d874905ea0d642ee86638bc632ea2cbc5dd0bc6312a29fcb6d05320bd45b6829905e6165c20787630e9214fc6838bd7198914fe3b182f30426110414c8b6d0e5664b447b944f0ec6084c67744418bba178c6ab43598a2a1dc42cb87a10d625f54a22895b12b2257497288db11ce24443fe8441256a15bc2b691e92f1e19941b7914e84270d64399979f06b217dc39596b916da0a641798597081e1d8c3a486e130ea0bd433185e317ae14fc9e1829916da1cc41098c7f03324fc4623421386b21b84397872b1b12195c109893a8a7f119429f4663986618b60cc8c728a7f1dc42cb91e311ca1fecbea885085e70a641ac8b6d081e1d24397872b0cc60bd476387672faa234c4ad895912a6230c488924905e61dcc0cc87950cb2234463f86e510ba1da43288477144231ccae698591276322463c42138426469a179c40f16da0a6417a87672faa254c924895b1186234c33182f30a7e0d6419d87490e5617e446886e10fd6100c6178c330c5a5734c2c817d173244fc61c47698cc60d642fc87690e621caca3c859132026172468c5f911411d9e33183590e5617e4450853f05322db43b188508cc70d64c2f853f05322db41bfca0318ed0bce179837f175a24e41ac437f86b20bcc39592650bb61b8429f829916da103c3b387692456198cc4682f51d8e2cbc3b9819911a25f541bf86c12bb12cbe14c840f11a25f544a992491872616461946638a7e30dc3958b6d06b20a64179922b033231da179c53f05322db417986631407066461b466385e6280c14c8b6d05ea2cbc20782992faa254c924895906b22db419d87490e56336463b8bad30b2198ca3d4b2f85e60d64c0c8c7685e7103c501829916da0bd4bea89591222256c46188d30d6214fc1ac872f0e562cbc2f98b830dd251ecc668b9b0ee6066463f92ef0cb231cc97894e505e6469c6384b9b86b217cc207829916da0bd4bea895b11861ac429f8731186653949f88c30973332346234b8386b217cc207829916da0bd4bea895b1186234c358873117062e745cc94e527e224ea5c1c35905322db40cc9819173d2cbe501853f05322db45978b8317422e6c0cc8ba29743103c14c8b6d05ea5f544a992490a7e61645cc829916da06645d04b83b0aa0d62597c35914d31b84c424a038ec62ee41ac853f05322db43b1987d10a1234614c835916da1d8c3958bb92456214664181991885198e2ed8b2e8cc30124428453f96da0a6417a8a030a7e0d6433098c90bee3362330c66106b118b614d8a6888831104331862c8a7f0a641ac8b6d081e14fc2ed85df14065544468914111a6352a501c42106b114fe1ac842116da0a641ac840f0ec61d24501853f0ede2e0c4458ce32e46341a5c1ca0305322db4207833b0e9245ec597c59f0a2e236c29d84410a7a4bdc9fe95d526fe254c0ae890524924d64a3e80e101fa047c41488bb0a0d280e14c840f11ee2564c2c97d511a30d643b18d4f0cc317e48a0453f85321e945b68359081e1d8c3a4891125de196c468853f1116616425988f90cc2367c64c8c5d27f62e0a29fcb6d0e920a642cf89110f32103c97787a50c26145c96488db0a7a03fc19d853f05322db43b186611a9d23465b687490532167c4888799081e4bbc332865b0cb21e9430985172592236c29e80ff0a76189422097fb0ec60cec5018cc50a7f167c28b853d02be4bdc9bf890511a214fa501c72b0e660e641c882990f4a2db42cf836b06b2103c309876306761d24445985911f24924b14890314062cbca3c85852aa12cbe597914e94072e946cf429986b22db420786130ed21d243958f8b178a1e8435891ab27fa256c4ac89531222492414c842131b6176c2fc8a03190e350cb1495cb17921c7462e8d6a990f0d6439582990842636c2ed8bc5081e2db48eb91ab27fa25643b8859b0a325d92501cc8721ba) (ReplayFast.packedGroup 6 0x19147344eedabc6474a757c61d0c4257da73bceed0c5639e20a6c14d0ec538763e487ee9ac75bfcbb54c5598aa0c3c6c64d119e623bd43158e8498c7397473447638ec6343259ec6a50e86546a599d27932325642317c4ab0c5d248e14595148c5f0a2464341db9cf6374c2648e76829b0534a0b861b0c42343430e8d032e52076c3178ba316ce248c60082231cfd248e0a68cfb0c36340c686874d0c3a5ca4a0b87430c42248a317c61d1a121dbc30d8d030e9a0534a0b8b670d6a3abc59e85930f2a25249729279166618ba59ec14d282e186c3108f191d8e335c59e8e83308208ea59ed41716ce186c681822316670ad4b718c0092470ff4be8950f196a318c66b41db83b6187430d8d032e523c8a0edc14d0d261cbc38087c0829b343c30d861d029a076c14597350d461d04349872f0cea54541e884ab0a9e13646b141db9a1e076c0a697350c36340c5b389232c265862491c61d1a12186c68181db1a2205341cc87430c421cbc1d58d0d046e0d9c9d083e12f99076e34d86a30e861a4c5448a85235e34440a683992e6a1d0c30d861d0e5e340c68481db1a1a4e844a4894325ca1fecbb0931f04360f841b341db990a5cd4be98edb1246393c0d881da92475cd464297d31db6248c73481b703b5248eb9a8d111c3a03f476d814d2c26186c68187530d622a1454482b106d605747798e39166654c409c8b3d124620c46f392bf29013bce30e8d092e6a187c0a78ce50902581c6634d119de60534688973506ae584c741861b1a0630041118b67151200f4ae24ef3829a34441ab81b903b53446b9a86a50e863b6c6888ef3035a0f7497dcd0f23e75f4c6424ef3ae6a0534b098e831db61a943498ef29a235cd476d814d0d4a1a4c1ad8d0f1d063444779cde705a60aec5b34d11951200f435287430c42187cb0583dd190a0f9c5b38129016200ba1e8c61b0c3a0a2c1e84b3d81de0b240d88401296a5e9a1e8c4a50ce9076e0a6973506d61a9434996132c7a591c0ed82d3059e0a1c93e94f302f605b470e8f191c7254c429885391de5076e2008d0f25ae3b6a0d0c23706aa0b420a6d77703b60f443a1872f029a0d941fc81b92efe2d9a0a6ca852eee076c1e89673029a2ccc0d0840096671d0435287430d26188430f82cf037202c40d894de829b300468787a10c36340c3a98a850c3a3424bbb81db07a20f84b3986a50d26188430f8b33059e02ec1f980b1196a32140cf802f064233c40a68bc519ca47cc4ac4b339802343c30d8d032e6a2d9c593d279146f22dc4ac916a87a31d0c30d872f06c2340c97d8d0e83b75ddcb3986a50e86186c349872f1266076c1b08d031a1e2a146008eb1020e483c1e88e7304462d9c4f8c0b105a50f466008a850d361a8c3a186932fa60fa464291af16cd076e1e883f303b526f62558c8683b71d0c39b83d12eee0b24b80838f08060c4449986a30e8218740ed888d167a27c459989bd146e4d040a787a10eae523c19085d115ea225c8f98b0487a324ccbbb96730e6e1d0c39783d1080222341b281af025206e49a18d1115b307941c74aa384f648921e8caa30d4a5db4b3987370e860f44b7f838f00de626a551c3e12ce65cd435187410d4a186c3978411296a51d40d796ff325e010459e89f1164e2a8c2ab87570d62248c56c579f8e861cbc20081b506c95e0e03d8079190d358e66b8d631a055dfe7558e7f056e378abbec26f04e639babbbc21b2e6a186c681894d1a1d5d9613980df06195d6674486451d714bee3528693059a300497d8b668afb135c22f447d8c3a187c2be847cae9b48941c757478a9258520edd6730e6e1d0c1888317059248940ed838ea5f70fa497d57358c36340c30e97299a12196c686551badfe0f72499c7370e86187431083911266546a72ece5d1ca15c8e0d981a72685076e39b86a50e861a4c167970106220c5c1c981db02925762b80c6a50d260b3c188831724495bd601b826f1b25326635186931931067e310861f033d5b8e1fe8edaada30c841f28348ad1b0c844055619ac323002b3ac6930e5e06dc3e4561984463a0a767ce851d9e0d1470f419f833e4a0ab0ac4a32dd93bceb768ef2abf71cdc3a181d52c31578e0d7812b03724d0aaecc1e5268557560c6934283b71cdc3a1861d0c42096c0ed55d38c3618841628281046d571634d86a30e861a4c8d755bf86421d6c14a822326764c6c1a455b39cfe18ac77755798d461d0430d86930c3e1cbc25084a309be154c231553f800e5cfaa9ec10f2ce9418e1a1834520c535f66be8cf6aa2b12a464354f98d321a8438454e582ba07ea6bec2f51af9534e17a8ccca807496ca0154d18eda10daa55c4b10966328aa43c0f32f4d51f625385baa8f70bd467b5339a09244cc301912895970bd4565525b80e24ce4209925b04fa5bd41dc54698eda17843a78ec717a6574aa27c51f2481500e99c841324b609f43c5832f2656053cb7a818f2c8e5924bb583df2e5a0ab406681eca2ff520c8bf53fba24a3e842759116a7e33e64279910ea25744ac88d84eb1f494f8e29393f0a5bb1e0c29392dca7bb01a403685b90b761e0c28f92dca7af177c27e915da2ba4ed690d87fb26a24e4638b9368a64b1b6499253878dca1e0442e52fd8d7253e2786c2950d723c34a3052df988610145dc52dd809e014c2c852d98f160cc43a350318bfa)))) (q (q (ReplayFast.packedGroup 6 0x73c0eb8b750fd6137c8e5963330a61c1477e8e371e56386c6f28ead0916036c2df4df39c96393c3c98e42971f3c647278b8f1c71092e1258e0087a339944c98eef1cd60f4437f988c971f040c96d43d19dde092c4c98e651cd6613c25287011bea0f446fb861f0c365b24298869b0d4a1d0c30e872f2e8e2f0c6f486750a9a156c13f8df106ca0bfc1a28b8f03a254b46f54b8f9be637dc39b87431bf20e3c16c8371171d39ae77784a50c36187c22f8e6500821a8c3498e6b1d022dd426f4e81894a5d1c1d74e6b8dfe264a733c2ef2c99357e29884629327092c4c98e6a96eb188430f804d012a00bc3a08743039e072408b43af8d461d0430d86930c3e1cbc1d7499393263bba56fc1cf0b21264e702804d0d36010439b8c8b03ae073c94187e330a63cba1d7d6ed08be154c0d984de84973bbc5ba8d5f1dde092cb7684a10c3a472cc25960f0c3e186c0368463017e3bbcc4680410e6e1d043a1873d0e5e322c0e99347022e02cc907424b9dde02fc125988d0e821cbc2a9861d2396612cb0780410d46186c349861f0946117c26f81a9075d174678584eb1dfd0ebe3a087430d46074c08b869309be05e430d86210c3e46749f381b7005e543c310806b0c3608e439b874303b24cac1d78eb11395092e777824b0e821cbc2a98993094205e430e91cb0e6e17442ed85910b71174629887410e5e154c4c9857d0c3a472c02087370d362b7c2e881c3039607340c78e371c361fac7738a252a62101c0a645d180d6186c31085d1047237461fc82368ba31d04397855302f2014403585310e6e1d0c6e8892325f217440ec8397076d17460228e370ba23bf470d8f2b01a2122c2df4dd180a237440ec8e371c363b2474c83772a6137463a1872f06ca03d40d5806b0d4a0f7c5128dd1232e1c14b73855b1c76387c7678e2b82aa2df26e8d70100a201ac397979f063663840a689ab08123a8c16d8e8c95cf1ad41f3932895bf1d0439780bf00821cdc3a1873d19164d1a4f0c08710d9264e250857d038e013c05f80412686052c5e1485b8bce4b4a2e8cddd09e63792125ceef0afa02fc02097771dde186c30f84a108be130c2be824b10225b5c6f1424b9dde5d1c30e91cb0afa092c5b686a30e82174439b858d017e186c3109723036a04cc0358ae315be2b9cb20823913c2177c4c982231d01092e41988272e8e18748e587410e6e16340b8861b0c3e128422f84c30afa14c405f80410d361a8c0d385d70bf607643f29723036a04cc37f806b0772092c6e78ddd2a1a3732125c0450066021c06896d7101a20ec42d824b1d725c4c77f485b9c66392c08181831dc60efc76a424b81a200cc0b880f5008a02fc34d86a50d2612246e897191d5e38b4b2891ad1c4e38a4104824b0e060a2c17f8e2b059e020c15b82db12f5092e714885b1c7257dcab1824b05b60dacbca8e2a9ba305c407a861b0c42098c04180511ba24be409982389ba3098c6434d5f8c3a472c72f84eb09e63984733861b0c3e128422f84c30afa3744b6b8811104e5bb42988d5f1c1206f4a9b81dd1c49357e2be8dd101a200cc25096ed0082186c31097470266398c2448d5f1c4a5c6413182391ca2321c1388e689abf04ac05f804f2baa483a645c18b2ca92dce6af8b7307ce322a5baceef16ea5c42c46c1b331195c46783861b0c3e128422f84c32a3e5c422dfc1550b7d5c462be8de2aa1b54dc0818dcb2ca65d1c6f04eaf89125c42608c3891d5d2dd67328b751ddd2f9e78985651c692dd605f84fb17ce62325a8cb7507ca2d425f3c6a30d4a1d0c30d86210e5e06a4b3a81b703660f7476b8e19311e4f9ca86861b0c4208ec73f834716932f9c60883e71691623e3a0861b0c3e1cbc231845f0946154ac46c6a30c361a4c30f84df08c6117c03695792e4704acb91587f90325a42c3ec61d239561c61bb8a06b0cf20ccb29457d8c36187c250857cb0a7053439b87410c3a472c2c88d511a8f351c969560f9e1213ac77e4b6dac1e2db42af85631c5d2db677c85691c65043e027810f16d9613e3a0861b0c3e1cbc2a996c8b09713bc2798ef6b093549c055583d8e6e1d04c1cc04f00a61632c1ac103027560ce035806d190d518e0269462ac7f055c081963eac0f20bcb03581d82ea5a92c0cc107241d042602681089b77187430f8dbab00f4afcb2f45a58b4a3b1c2d44b6d8c42187c01d8b6caff309ec1769224afcb022406d80aaafc7250c3ca57df810e02aabedc347023d5efe351869305925efabeac0d1150d5bde30e861f2ded5f36024826b10015f2e0278107039e5c8abe4c7430e5e574c1b1965ca69303ec9a45777834e041cbbb57bf89b2541abbbc04f26855d86674822316b53b6e7658e8306823b6a4f8c6a50d2627c2b91c03d2e455cd6533927913093bb601e8eecae5309fca8a57018d361a94b71c04d00a20c12b39c3791c594ae630e862104f609726b1cd6300a24ae2a8dd51b1cad4ae634d86a5082e4ae46b1c7431ac5042601e86210c3e0274084802e8fff0a543ff561d81a6586606188192c0f210c0fd55f79c5238e43228e2eab8b390471183771c85546eb0e8e52a9df01fc04083aea9bf505c3a1861b0c42187c1fe97d12a1e118aa3ac1b50aa53bd677a8ef69de73bcc72f5341a682125c24a8f04a68353bc78c51af8916122478c4ef59e1619147484ef39ca6) (q (ReplayFast.packedGroup 6 0x200440292bf108e02b40fe8de10bfe3792424c04f2cde05449a181e72df117460278eef09425bb4095857d008259bcaec45ab9dde031c25096ed0e821cbc2a9812b0c3e188402082f7009e00bc30d845f286a092c0fc80bf1dda481a17bceef018e1284b7687410e5e154ca1a861b0c3e117c2be80410d4a188417b80bf0b5608ec99695e3214516ae125861d1dde1284b179229051a080cb19857d1bc63bbc2be8d790496034c30d861f0942117c26180872dae2044406880510322e3c16b80c285ef3bbc06384a12dda1d043978553025604c4777857d09421874b179229051a378c700824b01b200cc30e8eef094258bc91496330c36187c22f84c30afa0104310804d01d600bc041808504c60bda231c0df01b2375a17bc20310024afc0568de2851b46bc77c84971dfd080e0b281571c65031e1258eef2c564d046af884d05ee30a406382031bfe37c42d58d948407092c7778d5f109a0bdc4f8820300821d0430d86930c42187c2e8815302ca385c0ab8dc31e0a39f47198107009e00bc146919d0932118c77c94352bc613ac76a8b3d16e62d241118b508ba3031c1258eef1abe213417b8c29268258ac02088490ba24be41388051191638fa2e8ceef1abe21342e88045049658ac6c945d1806e0ebc6bc81ad1c7d031e12582f718523bbc6af884d268258ac7018f191d0601140b2803703fa210c4238819100a4be45c7805105ae0a3406384990ba136560b280371b293846182838903d927c602086a30c36187c9f3846308be623c036812b2bc627c490742f7849658ac17b8cf69bf3012c0248e8e9be74b5c67c4be797ce3bea17bc24b04063bbc026828d2c560bdca694dc3a9be0ee26cbd47b19990bde3a094352c8d080e7778d5f109a0bdc1014d5f810201ac146484d8d461d0430d86210c3e08dc11c93e7286a118a101c24b1852264c9a0962b1dde080c7018df71be209dc01b8d930b57012c0218dfb09320a32101c203049630a44c993412c563bbc351861b0d26187c0228849109a3b146cb8e4b1c9e38fc13b80370682473c72288f1037216ac26f8d5e9b2f4d0412589931852080cb158ec5109a01140d781ad1db635e4aa4499382ca058c75f484d808a080c1258c290e5e4d04b158eef00821a8c352861b0d26187c424884d035e06b43e482d31cd6137c22f806d09325bfc6bc8993169217446cac2711b252d26349872f0f922d2476b49939cf639e44c98e729af300dc0198dd2909301141258eef0c3a35dc0fe82d71086212440c91cb171e473c01b8e7b2d2239e25c7c263244a4be2426c0451c9e390c71f8277006e364a101c24b185258ac77786a30e82186c34986210e5e623c2a98e1709be4f9cb7695fd00da020411b884d05ae38046bb8d791c9a1d0c39783650d263bbcc47919d0082483c07c86a327ce137c1258c292dfe06c43e482032bf22e3a6bcceb1036258da6bbd2c52cf130a6070966c909b1a8c777988f27ce1d0439785532dda0204426824a971f37a47098e111c2a264e2758b48909b188430d8237244a4be41d7964f1c2e4d04b1596db1e0d161e275884c875f00d401b8e0a85ef092c17b8f230e5e1d042a9962b0c3618741d78cf707a335e432d8d76875f58aca3d42f79dde0134146808130fa0104125869b0d46186c349861f02120ebc23184df27ce06e47358b3d23a60bdc1e8964d05de1c2a1e8d62b1326161c1e849939c9e3c2c71c8e8125a1161e39b874307261a4c39787c92c5618742c38c412b8a38dc4c98c7f1852370c1f28ed6932757dc77a8d9725a1161e39b874307261d042c6861d1be62e3c4c9858718b21e4cbac4b8f8c3a066471b8c7f0f2653aa1e8c7370e8216349a083d12c62334c6fc899287a33a045c742f78e6e1d0c30e862105ed0ebe0848eef009a0a34040987d04961cdc3a087430c3a18842989435075e0f4417bc25b04ba0bdc1c843d1ac560f445b68e811b2a07ac6fc4e819e3259dc77f4df98c3a38dc6cb8df907362fea71bce892ce63ad26fcc61d1a0a365ea7595f70aca0dcc76e4d958e6e1d0c1c98c41132737cc2c387931d72159471645879e0a5a1471943d18e6e1d042c69341171e186c30e8cf71b2a196c6cb43af849607e4026861f0c423bbc020812b005e0a34040807f30fa079c39b87410e86161c0a881e526ba5d32146c0410e82186c349861f0e5e5bb422f8553233a04ac907424b9dde264c73283d104960a3402680e71bf238dc0b881b503663a04349872f0f9201040cf87370d461d0c30d861f1d46137c1d78e8d08c60204bfc813329aa53bcbe583969d47010402681b5167a05c407387370d361284b7691ad03aa04cc0e781d72cca1fac0a698531dce3b6496b92c09d1b1a6c349870a851b3a34310804d01ce37e471b8171036a06cc740861b1cd608ec020861d0c3e3a8cb76808302560a3401795fb01960982751ce8d0d261a6c250870a9d1b37e471b8705075e06d402680e702e206cc740869300821a8c30d86210c3e0204250831b09be118c09580cb005d3a0602086a30e821a9430d86930c3e0b441699641050250d404184630942137a735c7410e86186c310872f286a0d84b768081046d38de6fc80410e821cbc2a996ed16ea55e204ec095013a070a6fcc179009a010407384a30106098cb0a85312e8e623c0cf87370d361a8c349861d03aa) (ReplayFast.packedGroup 6 0xd1c5be41fd809a00ec04a818b241d0156026803b012a483c03097f90e06188430d94d700aa033c39b87430c3a07f406682d705de251413d96f70496079c0a4822930ae39b473c8e75029a191463f8407187d092e07c805f0d461d0430e8e231c4e38a471795f70412109cab18c7f0bae092c42c422980be09ec3158095019e0334030804d0076483cbfc87370e821d0c30d861d0e5e031c0f3814b1b46615c6dd814d0452386c70683891c2508a604a8737019e0334c2b814d0e861cbc3a08da300be18ac16b804d0076483c07c97f90c3618741148347061a3b647458ed1071335243228daa861b017c31580952ff2017406782c9017a130c18688b510be3a5477d82092ac50c3602f8447084e3bea114c05900b6186c08f8823105220ec42996830452390474c80091a92061213dc0610e061c14798424b80be00e430d861d041218ac3f981811b55091e213846e83fb1884030861b29ae0254026803b241e03e403097f900b2016c0678e7f1d2a082406682d705de3b941bc8125848e04e2030c0df1d55017e777824b00c2017c231857d0249017e125830d02ba017c0fd41a184c609d413b827103423a82087c61b0c42098c13682391cfd017e4228eef00be5854298830d04962094a999747311e130c0fe95371bc639340878e3483fb4afc412953f01590496030824b01c2037c753406180c23bbc02f9747311e130cb0a8531049604946f180d907123bec13d81fd1c990e26c3e8eee84f7092c777805f00c2378c06c86932e8e623c35184df0e063c8c092815d006a130cb0a8531091609ec70096d710224afc41395432f9a54dc13b8e951c6a3044762427b9dde017c3499747311e1a8c03084df0e063c8c6f181252c2a14c41258041009a5fe4a9e8e952ab238d20fed533296e5af2092c6931dde017cba3988f0d46018426f87051c3d0186777805f2e8e3864030812503623bbc02f96150a62092c0fe85d10c0238047268f212a665884411987f1df507f6125815d024a06c40778eef0afa017cb0a853109465d1c02087410e86013404a97f9241e03e408b816f08fa020c6fc8efb04c60a240fe8807090e122c78541fd84960574777805f2c2a14c40268041012a483c07c81211056223c54186210c36535c2be80e1074a39ec1a28eba80c33bbc2be824b00c203847834061824a06c4777857d00be5d1cc4784c3049609ec70a8e07071237a41d788211032235442181fd00c21414c3e84eb1c250ebe777805f2e8e1874b4891cb1c250e26310861b29ae3bbc02f974704f6382c2be8e15024a06c41d784a3049601043a08743009a0254bfc8a83241e38347078117009209940b1847d1c26121caae427b9dde017cb0a85310496010413d804d012a483c07c967a84f704940d880ef0c42186ca6b8eef0afa017cb0a85310946092c0208389256e211c2c388151c46188430d94d71dde017cba380ef0082128c95b8125036258dc2be8e490e861cbc1b2861d02de11f4041828904f639047238e4f09d6303a40ac0fd2cf5161e125815d1dde017cb0a8531094637dc6f68dfd1be237ac137847d1bf6012c24380ea8713092c0ae8eef00be5854298804f00a62054b5d8eef00be5d1cc4784c3049638bc6f584870b0d049607786210c36535c777857d00be128c020830d024a2a0c1c492b6908f092c0ae8eef00be585429896ae902b092c6148eef00be585429896bb1c610e2602980510086013c1258c2902ba3bbc02f97470e5e1d0c1b3861d1df60e2473d8ed31c620d1c5be89eb08da27621c4ceef00be585429884871cfe38d474a82650b7d0496125830d02ba3bbc02f97470c42186ca6b83af2c2a14c47588125105220ac4478389074a17443008e7f1d8a3c8413796211df6012c24391ce8ba33bbc2be8f06874b3bbc2be824b00b603846148ebb2ff20e9474883710b57399c76f43899dde017cb0a8531061a092c0ae86210c36535cba38eb1024a209442281fe861b3bbc02f97471c310bde30d86211d0e535c97c41a18d4a186c34986211cde0684b09428da30259a2075c0fd100d031e0279818815f1d6cbfa405f9dde017c25280af0afa357c64340af80be187c777861b094a117c351869309be1c0c7558de30496017c77784a50d26186c30f845f0d46137c38184630e825b24a1a96270e5e154c09584c30262010431080eb015e013c0178085015a205443a9627061a1bfc15b8e84815f3bbc020805f094a186c30f845f0e821cbcb648553026250d4b1386930d46137c0758de304961c0c23184c30c3a58bc1019229018e39f415b970d015d03ae381977d04da099c73898a31cd9031e06382b71cfd031eb1991d509123bea02fc24b1dde010439b87410e861cbc06384a10afa5bb42a9813102560bdc02785ab1092017c06780df01b2020c6e48dd72ff20a1c56c405f9dde0104063857d0e821cbc25096ed0aa604c409582f710920dac30f8621009e00bc042861b08be130c125861d01d6017c0b289931bc259441c491cb015a39f474994eb10220824c0a40eb9dde0104063857d0e821cbc25096ed0aa604c409582f71092013ca1a85d11916187c3108eef0082013c01780850c36128422f84c30e821cbcb7685530afa092c30e934301d6472c041828d04c6186c0f3884d06d235e4423804b1df5213639b8743071e59446bc8df9108f))) (q (ReplayFast.packedGroup 6 0x176cbdc81950106092c18685ef156a110c55c853100820e242af85b7157619d432d91048713243c55d430d95ea0bbe56082c38bc62c5213dc5e91581092e00c951084531e2c10983271405089e3af951883ff0ff40ef41db87fe076a0efc213064e63420edc29d0d9a598a0cac5db2f72065456180530bb65ee40ca8051083a47dc57b85e316310726028804f0e8a1ce41cb41b180a20134355869f060906562ed8195083a57a40d88aab0bd6064455741b18bce17bc571419580a6014402785db0f1616443a2841d072d053624c879c824f067419b976a822700cc022964481c7044ca94864c812b0e6ca1f40618d66568a006c00d1c69016e75580d51c010036006805500b606cc732405b801a015402d81a91cc9016e02d80551cc9016e3a08743022e016c006805900be10ec30d86210e5e05e40db855700c2035c06a8f07094e16cc2ad8eab29ae386476b82291cfd018602e8e0080b7038c7008743001a02540718127029a06dc3a086a30bae1cbc310861b29ae4684b3a80d71e0e3c4c310800d0c36535c3a0805f08761cbc2aa80a900c236ec3818e1900be10ec30d853900b63bfc7688e791cee595a02dc0fb0aca016a0a6c05500b2017c7318e091bde14e407d80d70242398441180611b7620bcb298e5e824f188430d94d70e82017c21d872f0aaa01543a181a90362398c7048e511bde39641b38539068e035c60a8e610e06318a071c00d00761d043a1804d00ba322c08b40958e82017c21d872f0aaa003405480550e861a4c04a8e551cc6382406a80e301f637bc73096f700ba018472f8117032a15940d887c900b5025600686a30e821d0c0d496750bae045c02e8127029a37fc2b28094829b156c06b80d51d4e3aa46dd85651d49049e093809501aa3aaa04acdf51bf60254b2d41278e82017c21d872f0aaa0034054873708ca163475580d51bd203ec6ff80e300b5017601d86210c3e518a02dc05900ba017c30d8539105a35a42d38d6f1ace1acc3a687b32412602a006cde301b63aac0a6812700c236ec6f180d100aa017c21d861b0c3a1c0c0e4800d06d64ae40ff8e251bde398c7348e531de6397c1bc85651cb6366c72e81df2ba659440dd400d9bc6034400697f91c0100360e4814d0e06049c0308dbb1bc6034402a805900ba016c02f81db03fe398c7298ef31cbe109c2b284712d9e22f4006968683ff05dc38297952cca38120edc14d0e06049c0308dbb1bc6034402a87370e8618747128deb2bee07541cb81d716da31620e4c14d0e06049c0308dbb1bc6034402a861d12664ae40e4822703b638cc71c8e2d2bee07fa113ce570c3a398c7348ef303ff1e4c63541db92664ae438180611b7618743828f1d18d6316ca75856516da075c6fd41c992664ae4a8d81c90e0a38ec1bb8e9c839324cc95c8df703aa38da030c7370e8201842c6414d824e378c06d80d101ba01547308dfd1d4e5fe47488f051c621cdc3a0874303aa3b7c1cb81d706f23c242c58563186d049e0938de301ba036c75380d11bfa5fe402a8e61019e1cdc3a1814d010212ac24e8f0b1dea07240ea83972d9907266f180dd01b63a9c0688dfd2ff23a44718805f08761a8c34984dd0c36187475d893306ee31a4623862b0886076c629965d02665f220a6d7f91d2201340bc8e3100be186c30e861f08f6053495b80831d7624cc140828906ee39ec7858ef50c5631a20a6cef71c621cdc34d87410d4a1d0c3978013019a5964c2b81c91e1216440a68da30ad207f642d8aa8824f033c02f843b0d46049a084c6a30d26138204acdbb00c3126cb17405580ba033c02f80d901a6018402a8ddf1b921c0cbfc8de71baa5bdc6ee84270c8a02546e681091b9e040c0fe8471107258d20fed6f71bba017c21d86a30aca3784093c4a72cfd042602f96f71bba109c08481e11b9637942b4952f1279025606c805500c2377c3818de701a63724bfc8dd52dee37743228127009a54f404a412780be186c30e803f024e2c6a04ac05501b201840698dc92ff237546ef87031bce5bdc6ee86450d4a1d0c30e8dcf012a37641ee8c7f077e07946ed41278c56374a04ac05501b201840698dc92ff237546ef87031bce5bdc6ee864500be186c30e95d31ba618ac67e405580c2038402c80cf00be10ec30d861d0c421cbc01d94d700aa30a4bdf8e7b009a0254bfc8ed3241e3a4407c81fd0c563c2c12581ff1c92049c06381e5044e385476f882b068e223c8e482c303ce3aecaab8f1683ff188430d94d71cf6017c21d86a30d26582c70a94d90562136405e412781c20154718806100be188430d94d71cf607f43158f0b051230a4026803b012a483c06787410e86045c13d882f108607fc0938083095658aa13dc0e100aa0184614804d0076025490780f92ff23a4402c813906f216aa125c0e100aa017c31080610c36535c73d8c292ff23a44026803b012a483c07c843b2f7e0164067884f10a620a41138e3104963b7c17780cc844f3b4c01d827a83fb038431080610c36535c02a8e7b18525fe4748804d0076025490780f900be10ecbdf8ed300b21a943a181fd1dbe0f5c113884f10a620a41258e3104f7031cbed8e14849701641bc955a844f082402d80cf0c361cbcb41822705620fa41f180bd0c6a32820fec06100aa399c614405581a6015403087051c0901560fe80548453) (q (ReplayFast.packedGroup 6 0x4c0c4c440579086015a177c39b063e0d22161c04726f5015e423885900ae297c3f9806f00ea14442e893030cb6196404a8071007e01cc40c82ef133e2cb455f82232a8213f41da82c320ad0bbe32d8659012a50f44ad895912a64b9443d914d1042217c55c83e922ce55044ff82ef063e584240cc9d513de15569e2882080af297c02b809510b21db44239303087a2084556898b10322afc2aa894d0426088c4ea48bd9ee2442c264912c90b749e4ac297e6909b0ca429f481b965a266459389e8900b4a1421ec74d007a01044b389111099015e42386b310b21d3404a876d0c261fcc3d18013003216f42588057087a164c1c484c115621b64992922112d2259c58886e30d7e249448887a9051e1e54356865b0c3a2c3221ec03d0082154202bc4b1108e1acc42c8613012a1e8c16b80310bc2216c45e85930b3616842d1890f0db213f4992896912ca25ac46188cb124a486c3fe918d2df613d427b808b16f6171c8c580d9087a012cb3c851d103a206c3fa8805257e0a4c02b490f807a010455f8aa90ec24cca45ec09510b2178442d88b510862afa45ad16522e64c92447d25b13fd21861fb8a7c90b70254910885b10bf4c0c4c5485b908e02542f0943102fa4ed44a186b310b21db43a69945080650043939203250a488455c885b145203b44ff954118ba19642aa485b90b250f44ac887b12b64b944238095054e5dac1ed94b50e660ca41f0855513aa0bbcb08916690b302543e588430fde00fc83d88472606267411185d113d9211e4168a668aab1db401e80410e9650f44ac8953122249243ca86ef0b26155428985210a3e2dec56e48218bce4c923f9c0950f96210c3f7884314fa211c32c803f22e21fcc4108a6690a7179c4274821807e010468886e31042295a427c6d92b9d1fce04a87f30d62487c52047f3812a2ad43f9921e9093210c59a803f22e22c7c358806f0076010403a8abb243e2bfc25c967f09b5211e04a8843007e45c403980750dc64c0c4238b1f166a2aec358921f15fe20846438f30908f00fc8b888430082211c282874b0eda00f4424884d8f2a164c2a848498e964ffc4a148478eda00f40208b111646267c55f874d0bce4c944b4896725ca244493c87950dde27bc2c98af104264cca2e8c2130ba1210e038803d008201d43b085511073561c2ab45d180e200f402080750ba24bb2416c03f00821d94415c6bd0c7d208695591a69033148401e80410ec2155a40ac6132595193615c9052812b02543268a848ba3147c2e847ff8b361dc43cc47f3a60614123ceca510e22295a326c071007a010403a98550ba316e42a845a7807a0104975458783be5d5a294c7450aad137639587390aad044e79e82b71f5d0256542807100de01cc03a8a490a5229d43a7809509ba161c0be86e900e201bc00c807300ea61542db85d12f720654c4a951103c2077423c8ec7022628a45548aad15721e9c28a87710b8a185447b940711b6239c29e94cd0ad9044e5378ec700e601c40378075032a1d3c98187ed0226169c56e8af11e1a2642089c6d5007a00ec01f80410a2a11b47b1906f1f8a43fc7fc91931f220554b34849104e2044c41a45d193f214a653a80950a5116ae2f191128b4f615451844dd812a13742c3c41914ea28844a3819913f1137626e8a748afb11b48f144dd812a106426e89f90a53066451044dd88322b2c03880750fda4c0c0378073032a14a426e8a7c8a5329f43a78529287a51844c4452995963b1c4ae87fd0c1207e4c1344dd8f0a01cc038806f00ea065420f97b91d8e4c0c374803f00821b04294863b2aa65ecc26e83b90e66079c1c8452980760104282956b12ba1ff4bc0860489bb1b0401d80410dfe1c041e184dc8933089c5334095812a106603a807100e601bc524409589320fdc53e8a8508320a9c0c783df0e765ae4542818f054e1ba420c98c30bb65304bb7809489332a1420c94c12ede0a9c1ed9251286e066c2ed8499012b0254a3d45058d621ae44cb409593f2295c4e3809514e912663f68a7c88df1d2cae342ef93fe2aec1cd89d4858728644f7839b166909ee35c87fe8497021c0689849150d07f6309892710c24cea0cac19501060b0c1c485db032a020c00c841d03fa053c17791e108f61874aa082292d4d07f616181fd032a020c2ed97b9049611bc13d447d88fa2aa42f28ab088fb179c2f78ae088df176c2379545154911be2ed85ef2a8a2b12161c1950106176cbdc8ac108de0b0c57a446f832a020c2ed97b915822c542ef98ed16090e261c48af90bce2ab2231c75926dd0bbe3c58391071a1d1412b847b0b2107f629881fd0bb60bba1c4c5e10bda2ac2177c5bb0f16053c2c585290e8a5fc20fec1950106176cbdc81fd05de0e221d7cb290bde2ad21c4c5db2f720e2454843a5a4f20f8c98043898bb6092cbe78adc861b2bd455485e715c107f60ca80832d3e5a8c0fe8227098614c420e8019007e01042ed97b92a220e2457a8aa915e22ba436c93030d7a1f744c897b30c762bb418689de8713176cbdc82ef85de17bc520430d8cb212d48b5427b95ba17bc556424b849617ac13d424b874a2bd20fec24b0bb65ee40ca8083061a0e240fe43a58bda2aa2125c5db2f720654041824b061a1e8c1c48aa915ca2ba425786b3260626441d297dd121a4e2c57643a5851e0a54c118a308713) (ReplayFast.packedGroup 6 0x1adc01881df1302019451a41df92fa4c8a032c6130db61adc3d182910fe64a1c4ad89c125ca219449283e90446459c26382c080630c3435b8057006225bc4d08979136a269c20c83e922d6088c14a81db0642256c4ac92e510ca21ec488916724f20afc8c796d1069e10fc13b815f2b120e9a009c05713520e2418684c3002614fc35b86db00ca265c51a829107ce2122032c53507120c3426180130a7e01944c287530c26084c35b928707da0f840ef89f50b4e1de4205915714650fb63a9928705221b6c10987a3191a12c42d38a3280cb015c4d7898d159a2b9c516401380ca00540098019105a1f721c4c03d007e0e24109847507da462223ac38908ea28840209427061a1adc02b8a67265226a223ac3e10b0d0e2618686b70712206423a9743138d11f6b3182a1144111d64238a20887b1d4c3ab88608833015c3b689b887130c3402b8389081226a21c4c6c300ae0e2497389a687131b6c2058a21054227e4a01982314a210f452b430d8a6a0c344998a3b071226344c5882d08ea14144874389871210644168a670d6211d42e8840b081216fc23e45d180ae25122dfc2a113f2290490f982314ad0e262df807100de01cc03a83890cee1ac44308a4900ae01c4037807300ea20b44da8ab5160e179c3e9896522da210c9738a3487130e244ea921f08ea278a1c4c03b007e1d5c1c485d112ca1fec3da83e12f7a64ba1c4c76d071124ce1868535007e01042df9553042624cc1fc8586928b26b490f89b29267263428285a71316243e90f8994911f0a6c8d5430d8a6a0c3420c8213007a00fc98386b9111e169c23e488f8d720f9c14a91d7103121262048960900b0f9c4b0447d9452487c519430d8a6a01c4037807300ea29244e3805713521d5c8b58953229a48d4186438995a6212454e430da2d6254c8a6830d153a201454a430da2d6254c8a687cb109211f49059325061a176c9f1838888fb0fa435c8057135a1b6c94396e91452223c23e486193b620b44f3484d8d7a206a2e8c0573156480436c89ac8a6b14d44fc85d10eaa015c53a89a914421db49438409130a62ac4b2916d291e271c1fc81de8ba30cbc2e881df111a0fb41f0839914ea2614a73895912225e3c92d8a508ba3271c2e8949722d626142df82a12cc60f84a4645d192a6453492d85d0908f1b0c97348438812523a29ac0570a6a26a240dc03f0082524a40cc057135114d629a923512ca1feca4b8475147516fe36086c3131114d629a87790eaa015c4d48a57138e102c18f99388a7f084c98445358a6a084c3bc875500ae00f401f89a91442102cc55918912ca0f84a7145358646101c3bc87553272295a299c31f10290ebe3aa86b7270a47920ffc2230bc257020edc7792e4d065602385be812b0ebc5724057903214d404a81db14ea01c4037807300ea015c0ca853f1ada254c8a6932503fe1964aa08ab883ff02540ed8a7500e601c4037807500ae06543b6853f12a645343e8840312b224444ad92e50a6a1d2c6b6861303fe0ac43d887a32fd21e5c3ca83990a664b2418e9767111a206a02bc1db03fe025453a80571086211c4fa982f12a645344ff88211595211e421853503fe02540ed8a750eda0a9c42689bf22d6088c4ad8c4b25ca27f4bc88a130c3a1b9c8d38a0927b627fa421c09514ea03b442381db14ea02543b685350c261e8c0ff89c722d60fa41cd831f312514d60ff809503b629d43a5876d00ae1e8c038804100e621844878959122224cc1da8843159a283c4f3839b07d214d43cc4843807e010442184988a6b21ec1cd831f0a6a0d2c29c8eb69087243c4ac891103b629d43a580950eda19643cb88611086271c499c86114ea015c01f8041109a24cc35e955292672b3450781991469243e0ed81ff0d7229d43a587b507c2161c0ed81ff22d6271a430c09500e201bc0398075032a14fc4a9914d250a2184c1f8a6e90c329d404a807300e201bc03a81950a7e254c8a69325156914fe0ed81ff0d7229d43a587b507c25bbc0ef87f289331af431d41ffa60626120edca7d03fe076c4c241ff94fa07fc51d890f14ae1b2c04a81ff093229d43b6853f0eb61ad430980570076010443082950642138425687a300e201bc03980751492290428b86d92b5121860ff849914ea14fc430807300e20cec1dc822300ae01bc03a885990b22922430c861144114fe29f8a9d2fa227b2487c6cb007601048b1453f8a7e217e2c389c68a7f28ec29f97d107ee270229fc05700e201bc0398075138e292404a890f0a7e22341cc885e921f03b419389f890bf1d3404a876d00e201bc0398075032a3b1c3cc8941229a4c94520485980e200f401f80750b763b1c7d69061068641620ffca7d044e299c0ff8a74908f213451041ffa606261440c807300e207fc1db803d007e211c1fe835e908f110c0398071076e271c01f804104464154421c39b13f1206602b841883ff015c20c822700ae01c4020807503b607fc2dd88191d8e440c2218a66903300fc0208b1f133a27b4221822320d91fce8b587b507ce27022e8ca412416294221ec4b12775015e04a87f3108e21643b68057152a174432c843d100b208454545d18fe6015c4238859012a1db4038806f00e601d42e881952a822a6432d88048ba31fcc02b8859108e02544fe80ed144e21344e7884315420c7c1cd874d246e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17062fa85c08a831d642a048698d6621a24b0c6b3272920b61f1882c929f1accbcd49458bca4fba129c6e904a5091e242824692670994b6941df8fda077a48ec0d32cf1243e20d91f488971b0422548a5842661a2449c2132851223e109940a911b084cabf4885842656521b0c21306c10d9e109836686c7084c1b145f38be64b72430c6c52fad217e3d0944490bb1d44c8e42018f4a08023bec77d25252166109919e909b084c8d0455d9d8e1572424c7a1302d211e3d198e890871d6c982482d8eb658e240dc7572e5d20663d298128fe71af4b9547e58ea2525200ac0392d2d002e2f093e4800b004c25582891e05000e2648005102202b4001800b00291f763fd916d064255dc33f83c4883f107c37494848b0f004c22d8525247a485405a84e084a70cc421082a504a6161c18247c18f0e21723cec3f72c051c7e0348053009e01b439587310ec2649237ac72b0e62163231fc4c9207118ee0b281630f311746252845b0ce916fe8f295a52551169e9b9935b12ad038e10480e286cb084c1b24587af721e140f383968a7f004ca41858e8a6f004c8e69254898f0c9c263453585725f92282c0132a45131e3c59498896b034c6bb44998c5614e460a447d884e121422444458a9205d4b60440d8a9205d4c4f43ed8272229420643898f16053c2c6437b88da54021a0c647123a13d2172c38d29120e4216cc74b0eae305a15fc911110a1dcc1cd97e706f61964bdb425985ba0b6c84742259efe3df416c8f8c82770f8c14a832104461d6c35a895b12b2254c972886510f646548b382bf231e5b441a783cb092209cc0af80ea80eb004c39f92a124ad01ce18f839b08e901c6247844480df035406d8f3680af00dca5f40419d8e51ec2ca8c96807f056c09d403d836a06bc0f6403b804e12ec8ce961b09c1005e009813304260d8cabf874524fd005601c84c9091a4ee2009c03b002e015c4d48a210026223418e8327007e10144fc401380262a1400a803d0ea61ac40388073076e1e14020871f071200fa020c0170b0e0f8400a803d0ea61ac43da89591222005c2c38351073229d40098a85002a00f43a9821300e201bc039807514be4e843cc8a6f1d8e166c8d18a490a3e294201fc0170b0e0f8401d8a2100ae26a414d8015007a45dc1e2403d802e00fc020803d2aa6299a01ec6bd14cd00ee29f801680331014ba14017938e004c542807300e20ee402b806f002e00fc0208075002a1e843ab89a914ea006432c803b14ce20b435e884d0c7e292412d8a6f0e561ccc3b7803d13f209641c78a210806523c7638892807b1dbc01e8041063e0e6ca628245210214dc7d9403b94ea006432c807300ea188c33a82e51442089438086f50076261451b9734807700ec01f931c844b006432c894f044a27e498f93a72fcd0b963c0847c803300641f68a2080330d0453382e5003229ba172c0571352005c039864104b609644fc839b05c90fb602b89a909321e144fc840507d912661a08a6708fb1ac402b89a90eae0e24ba143ed80ae26a4a4783e5068245dc53343898dc2100c3f585db0bf217dc3ce8a40868300fc020849884b31e1420a92e8802b005453e40198f021b8402b8017003201cc03a92f10c9e0964c39847885cb091482542278a2a205200ac0150b0e271c23e801500e200fc039833b05ca089c8338345077242e2113c33b08fa01c4039822685cb0cec23e801500e200f40398fbd044f0ee4112c34107d900561fe847d002e01cc02b82e504b6089c1c48015044a1f043489872844b0e24039807107721cccc36401587121e1403980710772005425a87c10e660e4c112838e896b0e243c2869108421f9223ec7ed07110b961c487ed0712089c210929c844f0e2402b8017003201d411386e50f024ef4b0485f908f1089e1fb807307c20e2411380750cea1afc3f686e10e120c1c02b89a914de28844fc829b05c911d63ad947e887b088c83a44198ee208721c4c013150907f6ae691db30b1077e35f86e10e11025625991ef30b1019610991888027004c53e809500ca01c401e803b007e01cc0ef83e1056a0ae42c38f3b138e0ee41a18f4c83bf089c53386bf00ca2064038806f00e601d453a876d03be271c1dc8223061a28841fb914b10b1025603281fd07c20254113858707120ac402b8071007a00fc03992f314ce0ee4111904f06863eaa1a0c03d007e0d041a18fb087db00f401f905f068e3eea1c4c1fd07c2217a0fec01303fa29f2186c3212a2d07f6186881900ca0a4436d87a30d7e089c1588057007600fc02092f3138e299c35a822303fa3d2c82884ad098e4c3a186c09503bf0ff42c340658026019453e86bf03be11f44c241df90320a6c20480650b0e00f401d89c714ea0c843b698ab12ca45b41e6817d03850196009806514f902560098a7c80cb0ffc4c2403187ca10244474013861a1adc29a8057007e01041c48013087a00c4311882d0d7a18ec40d886115a626bc4c6863f0cb22b3c1f4916b0eda1b6c9e68403081612d4502403190320e244c28389002614d421e8031061a1adc032886107d245ac4a9914d012a1db458f4095a46a283c36d87cb00e201bc03980752b9e496c04a406580ca0fa44e3406585221b6c18687a3263e32344ad84af25ca0194263916713a9019698f895b10ca0c3414886b70582088c4e34031861a) (ReplayFast.packedGroup 6 0x5740754de7aeba374e36297709b975b1ca9a8dd2871708541c583389b9337246e549b38e5e26ca6f2cde521763fbc1bb908c9bcb37947f383711fb937961b98379210537867fa90090c563f626efc37306f24212294c7330a51377634c914885cb1e141724ddb8c3e4c326ecc4f32189375eb0396349bab055c96181fa96932d2411d8dd38c421d1a6e7c2b516bd37360cb802e9b97416c13890d89b9309bc13b90789b87180430190ac9b7703740688f989b3703846cd4dab891a2b3a6d4d69f0179368e2ab8ae72e12020a243c487225a122c8874487892a121c88e4d9f85020a1c1af4d9b81a63e626ccc281050e0d926b4c1331ad250ba6cac4ab0b712b4e56987629b2712ac9d24d7983a216426bbc1591f4d35be2ef8cc29adb0aa49a582fe9ad75b346b4c28306cd358e8938603226128260288a089abf059424b8d989aab1d9c89d4d51a78e11e421a855694132824017820d06cd352e1bb80df2c7d35262dc85bb0ab614c4a964d4782de16e2688c0392771212e2f085e71096355267ec5df0bce33c2650c7df0fdd325e27596912ad2091a646c1632de9322e13b9824990f512c0174a35865e28d2634c51728d1318e3c3858c98bb1784a378adc86fb0e7c1be815b0f31314e8a19511278e00b4bb8400785b6001a628d1291ede13248844c4da25613bc2738f948007123400148f38bbe166c47990dc9897145c2f0868130a1311e227802e8e2f1ae414887a109661b74623892511f2256c99a871728c1311e39187152b9530a636a9596982f14649c990dc98231e04496471987ce0a5435c87190789303e641892b18852986109861d0f12564a4ccc17701ea1412402c29d0c361b2435640758e8601d21d3c29510090dd68b58a6107c6256443d832108ea1d5c111834f02be0a544a99195078a256c43292e524f209dc8b384910d72463c309813b05ea26641ba83a697af1ae48f44b8f8e661d142a74b7d81e21284aaf45b382f216ca5bac21328412dc6236893511ca478a5b6c04f00a20e325a8c9030c1109fe028827f01052d26108823a951757342218a8a8c9b3d7c32682b505763d4a326c64d1e9d244e23a891322cd2cf63158b5e89330d1c24c4b358d321a44b714b2d85ba092a3b3cd510ecd2ca62f085ed16e12c9e040807d0b651d9e6a387671b512c8e35d84d6963f18ac24894e887e3084c19483f12de52c6e33e87170b85183e3ab83e50c1d2c66b2681ec962b1f744b24b11897a12fc0174b0d933223da583c5f72a892c160c8966695ff1d1c2a7843b00bd067619b819d07b12be61cd87730f312bde28b84b1088652e4ae08af5122a17f446284cc95eb110c9b694b895e307cc0fb820502a12bb6190881495d319acc824ae7af32154a086d6670bae043409a4ae581b258fa570c6bf0dc21fb43834add8eda17843e648b58bce22d23eec3e50fb92b6607087990f2a18eca0246818d0a1a0497a4ad3989a2e5c2038b9e959f5afc264954e959b040c0c24a1980a2083450c4a2b957e17849e94125957e1784c5b40c38bc22afc3e887d311f65292004c2771455001e1338ecd103a030c003800902492b2e20494c8958b0a041b047d58ef22afc47d85e10f46145c2e186850d121f549398964958315dc2fd4abf8bc225aca57924319852aee3698d6a9563176c5588abb0dca61d255dc5df19812ae608c839906c52ad613c98009563177c2f08cc6955b4604b5b466f813602f2128c2510cde629a3cdc74d2b721e6a26bc7a5308d114626b80b308a12aa636387af0d5a481415695e7005d18ce01b80390d6218ca552d07d20e219148264aa19e863dac2b28f64953b45a4909920a9533100ca474a95863e5152548c7a10a2e4ea498c424588160912545d5a122cd2a1e1a7931b058118ce3a98632950b31c41f28bec9507040c0c148c98ef611b436a85e90966146446484f48027004c64540c78026031a53ec0131ac529d60098b3c833f004c0cf4a6f80262dd2533c0131b3d297e009972c94af004c9564a51802645fa524c0131e4904160098104925f004c4974637802618da520c01330dd114600984509477004ca414a3780265fca51ac013307528ce009990c9463004cc024a2d80265ffa514c01330ed289e00997869443004c9344a1980265d7a509c0132431064e0098192941f004caf64a0980265c1a502c013256d27fe00992a693fb004ca0f45cd802617324fcc0132af927d600993f893e3004c9fb49ef802651aa295c0130a5527b6009927e93d3004c9a249e780264d1a08ac0130229278e0098f0293bf004c8a349db8026466a4eac01324e9273e0099214938f004c91e49c18026483a4dfc013228926e600991ac805f004c01740838026020a4d4c4c91e81091612289a8936b0ae497049b38e8256c402f49af8f56638a4d6c18f083664a24d4cb9b242654924d3c6130eb60c7c49a46e98db21ddc2f187cd22e651da12dc6e90dca096a4d0c20d058e535c35e9466933f004c2539296933b056409c47118bba1c4214cc74f0531228e35888a293331e946a549978f424bf24cac7a11919198601b866091171d6444549938e9a2f5a4c8c2f518a126362ad919893171784a5049898f4a58a24c2c757246d26063aa987890bf1d4c42f40af8d6a02ba1d2c295074925f61f195be92f3188496c489d8db622724b7c74f28b5)) (q (ReplayFast.packedGroup 6 0x1dc44c988ad29fa178c68488eb0cb21b7c32784651ac1089ebb9822695171c64664859f19c1089e1138431842662f2113c2272c0610c466e8b59194e2fcc35f8cb922962a2c6644431886232042cd8eb48863089c2184acb8a2a4a02218d6030d7e452c38c8e2f21ca0f8c5f88bed0dd22fba113d60325165d2c1fd8431044e329c6648ce1197213462cf88b4844f1c641138eb51901089e76a8749044e1ddc9058acb194632dc65f84d11751089e38c87770f46259c4b588db0ffa089c0c881bf02324594a678cb6844f2fb41908ca5044e32b25bccbf526e62fb2468c8d11ae221ce2cd85951b191c662cd859519a5134e5ab83e718e9011675b89fd0089025e8b687fb0e3101160228ecd19f231ec64e83e716ba025c6cb40459d6e27f40228ecc8133026476885ff0c02447a04cd041208a17f481e4045808a1fbc99c40459d6e0114a84957b0f5a1fbc0c881c1037e2df40979049226644240b28b790072123c04c8a330b9e5934131973d2d623e8a04cc0f109a602f4a83808501325cf47d195eb01a65864858830924dd173e287850d0105126e03f9464808b1fbc7678eb710e612e434f87ef0b9e4ce436181c116fa585c24184a909365834384964d058e011482491331f4644f4884907b02ca034c01c827124dd2c7e1388b1e90e73adc3f786c305621eb40c881c10862175c4ed80b10a5e14b4350802f209244cc30191292bd6585c9fa964710e53b562f385e519713b4e14f802e9da34494301912e9d9f412489985ff22753b363f790e89d9332ac9108cbc8cdf03c43374eb78ece1fbc75b4ebfa43a574275dc6d90ea6573a75cc18f038108ae5fa83e916b5025ea1a813322f21d142928523038a0d9c04b822a9d6f17ec89d4c9d99f231ec1f28bf698cb319464e4e938de23a4a75acc73116a31c2758c6970d3e1c326bcc5f91af21faa757c5e72822208264fcc3b061e31ea633cc9f061e319a6dec76318f230e40768cec98cb31946de44df89be1bc43564ead80be10ec05d81089d533f8ca668fb69d4f053c752c41d07193a8e4b3887b12d24b941118879a2ce21e41a74ea1ab2245bca574e9d8642312a74cc17b24f93a4e37c86ac9d233ff480786451fc13a3e360919d13d921ce858904921b6037c0b188732ec93a3625584a70e153a2e25584a70e1d38ee2518e3a9d0f017c24884851dfd3a16619839b17dd093e0a7824f071931960768c649d071e2c8df4e818bc233a273ed2952de1192e28b864a9cf74464ab8909e9ce331e42f08e70862b12c48bd431386260c540414e7988122ea273bc3170632020a73ac5e1227517ce0c885f29ce756445ad4e7198e24bdc63e4b1b8f722c6c3db4e6fa50a32ba736c7a30eea4eac94240c98dc60324a424e6b996e39a690e87b712a649248a68d5c9ccf61646634e6197a6240a72fc6090ffa2afa4f0c2dd13c139768b78aca8fab102c3ea4c458d622d7a09dc95b0276311272dc6d90d760a54ac8941b252a1c6c9a64e59ace233ea72bd6d72a4e5f5272ad48f17512ab62d685af2d3d1f9e7d19119225213ac55642f18f061f9a173c2e705e21ab24aac9550f71348667b82f51a41394e2ef95c89baf055c0818dd69ca3040cb1a400381ba000a01dc0b3007539063b08e409c9f1e94c224df181e656da091c1550245299e3c28df094431afc7c5426584ca5c5a25bc4b731fd17ce2f98a66841b09e4106490f8bee243a4ffc41d14411b2636489fe93db1d144f643418daa0d02520c787148128a63678a2883271aac0c94e4b9c4238ac71e4e4999f632f42f68ce6808b012c0228f928d4f1a5435384e09c8f17e49304d7f8f06618a2bdc1ed0af607ca4c8ccf7132235f2556cf6f1f9e3e8c8058aad12790e2e1c5842499fb33f46bf4b2996522e126bfcd7f198d2b360478acc946f0dcc1b88fde87870f0c51b4e458eca55ba721c5eb19cd3906b9d928b2a0d38feb508339042e0b32588cb112ccd18fe31f8f469c7300d49904e379c6e4432626cc4d27e244aa711ce391c451fa63f387e90e76527a718ce31212938de2798f968a9305d42a485b72e3a38da71dc4a709b538e6800909706ee434271bc4a309b538ce06980d91e7138c61bb8ffc9c5f2d7c5a98b5516ae2d649e18b5c9c5b40bc7ea83772041057e0aa815f1fd51526c0e854909b5279e39787430e82279a714c15702c63faa713c0b9040e0702709c5491c25388e855909721a240047118f98800f03540034e2381aa05640034e1f86f20ddc85f4e1b9fe63f841b88fea9c2f0f9c63f438b87160ce410b82fe9c1701b403485b884b30a149e5422584b2089470590a49c2b2f945f88bdb03322ff2704c1591c11384e0dc84da814f12ec05342158cae5cdc10a91a29c1f1a4c35184d89c1b273c6238dec990f57c40ce8c869c170b8c83f485190a23352207c40f19a1041e0838ee098b31dc43b9876f18b108ae115802e9c130ddc003436580da01a42db425b86560d92106c20d04b5381e040954c9c0b33842ee8cec84b309641124def82f637ba1d4c1630751380ec3a81509bff592444297a09bfb1a5ca1d46918d22641a6fdc751126a5f8a29bc3310a6d37e65b18b4d061e2d3a6fbc7652ac137d61f48b529be31054a614defac8e16e26f6c02f138e10e26f5d32f198937a610a8260859353948e3953282bb06f416481be81d7) (q (ReplayFast.packedGroup 6 0x196c587470d8dc21c3270dc521281e3d2a6a1ca8b226518b63168cc28247532c09143739c360dcc7d5486f86e6402a12dc86f04b60aba68ecd1d1a853f764e385529fab1af4bb84edd9dba0e427e2d91f31c1387e8488e1f1fe51c3638795550e193be6242848f1df11296a1984a50aa13dae3b08f6b289d3ef63c583929b9b46c423d4c879b9a321a7ddc51f2d1e295c2c54fb78eda569c3cc4f8ba9f2640a636c77318d935de7c5876282bf057c6bb4fb384de09dc83e4fad9e063d8c2ef8f4e9f570de48454f539ea62fb27cccd0b17fe0e6c6214e339f223d8a6c5ce331b163d227cbd069214a0adc7b04f958d324bfa704d00b213e436c8588e091f45153e2c6814d0a9d3e4e01c803720d9377e28f8556946f377c51b8fe893c309cc4f04f918ec6179c7a74f6399ee3d8c5fb4f8b8eda1de46204f7f9ebe2f927bec7450b192cf628f858c8c9b43ac83290e10c9a2cf2636c76f18d93ace5cb8eb3176d3dee8528f8d217a3fc4704908e9ee33dc47814f6b936646f271bcf6b1c6d3dc67a785ed0ec53dae27384ef1f2539262fe902499fb31cc661830f18652fa667e8e4897bf33dc6128bdf01da2fa2576c10b15d93d8e1cd8c3a9ebf32041cd8c2e9ea732c41cd8c309e9f3a146614f4d892616a27a5c5210aa53d1e86b90d30bfa4332106c20d072d14ce29988f69e83032c0534f3b84461ad41604efd9dfa62c2093c1a5024d3ce6035806907722db22bec77b0af92d465e98b509e6f0a543d397dc9d471d6c7514d1d8b2a3472237c6ef08de250c33e958a961b2c3498c4c9b99361bba79ac65908ca51e463f4f3184ee5a2a494c6151252255a62ec4b318b939f62048e7d12d93cbe942920b1981080628c85dd04012be63a88af888331d3420c4f2ba80e259a792c617184d3c761118d029e33146428b8cc89e2f2fc4669839b18693c267848ba69e170e5c1c8964713713c2665a840b18613c1630a86d709ad3c0e5fa8c39073633b262dc77718b5306e3a58757183514ce3bf85329b1f1ae49164b9b8daa13e623688cb123e13e49328b9a9acf1adc5a94c5b8ef2316a1bfccc906fe338262bcc571ace06646c74eff9872332c0cc8cec9dfb23ec4b593249def101c6194e6d8c2a39b23e7c29b08121f3a77acca5033230c2779c74b0f29316e3b68c5a9ddf101c61c4eed85c651c2773d171279e08b42c3485190a2342a771d32523f252f2770c76d315537ee1908dfa8b0f1b3c2c3455f8ac6157c7fd4edf8eca641215fc31f057d29f63638ede949329f420b978b0362292276dc4b323de4372093ca7d024e105cb4d8ba11db53b7e22d87652ee13b76bc283969db712fc25e81b1005d0d06236834095ff1cdc57f4ed98cb2086cb6c4ed5a63e4acc3da4ed18f5a14845304ecd854e485a75bcd8d09b13ad63bf832325913a7637183112ed139762048e5d127d382606a8e089b4331ec67d84091761363634b869f0e0d35366c692ae9a87350c2cf8d4c9b1738cc0688f7a8b3316842cc8ce08b9b17342eb4d2b9a56167c6d047c78f8e4902695d9511b152bfe39787430e822bfa68ecd450b36350a649cd631a39323e649859b191d347668e859f1a5539c653b859b14a539066718c7707ca2fca269c4d319a90d6e1ad83b8936b09cc4da467381b609cc29a46718ce619c4041480f8112023c79c43d3aace0f4c1568117005d14d615c880f0a6938fe34b869f0e15029e15480a69c5f4f1c8d9967c9c4f0c9c1b14dfd8d225c3a6c6c6990d421c2a6b8c0fd2dc25ff26b1c59b0b2a349a6b0c0d1159a575ca784c899daa33942f18cc6933b0dcc4ce4c47811e022479a4c458d621d4c644455d8aba35d260ad1332016159488c473f81c258fa39ac7350e7e0e425e8d70d2901209e413812097971ce42a74bc98d9e37f492584e105460a7c623468b8d16599a5bad1c3238a5982576ce3f0e8d0236046808b12492b2e109959291a3358c82347198e32167c2ca8bd08e332f2c2cd8bc88c9f1d543a98757182910c63b6859f32990fd635c8c44877b1d2ca4d42278eda57743cb41ff8e9a1e5a022c1ff077a011496a822687e333cc666844319550ef602281ff1cca3c4c2ff82278bf63c820ffc19f008b01140ff8d731b2d07fe0ff8045044e27f41de86cb16ea27f40c7917d240e06fc71391d30bf603340f74227808a07fc4fe83bd13fa063c1f883f5037e07048e99507044d0ef68a5869923d6063c0df81c1020e3904113c5fb03dd07fe022822703fd0cf63d38aec83ff580c0ff8c7918ee321463e87a50a321ddc6b98c750b2a1d6473890e50d961f241098c8117ca312c19e946883ff35cc0ff86cb0f921d24109843119ca33c446885dd077910c63d3843119b22fcc6648ce106421db462544318bca1c641dec5fb225d07feb0181ff19ca340c6788cb519ae17742ca92f683ff10c43279603077a336466e8b59194e2fcc0ff8cc8877b580cc5e87490779193eb01928b07f61d241de8cd919ba329c6648ce10bc2167c97b43bd8eee1c643278acb26e63c4447d821d157e0ef48724acb8f4e33a45fa8ccb06422b2a327c7a71952329474e8bec844f580c1138ce51a06321432782130c6a32d4abd8cd710e74f0c663464f8c9e2d9c60083e31ae6335c2ca90e48c9f1e9cb018d030c264a2cba583fb0e561d2466b8c011a1a21cc28a8321198e) (ReplayFast.packedGroup 6 0x1f247268de31e4e016c38297cb1e0e003471a84c90bfa011c0ad8d251d8e031a02dcde31dae3aac0d0810e80ab187439e8aff0c36067c0388f2307a2017c789848f0072184470c853902c2349402a8de309923c1c79387051d5606840a980db032a38d402d963b15aa36146c08d75295a201c314877b01fe087202dc04902d61a4c30f961305060edc7f48ff9029227e202acf131c32058402f85391e46123c39e8aff009200e40d481b700aa393416680fd201e04840588825236a3a5402d97cc80e33c4c39e8aff0092017c35286930e5e03e40da81a703661f2476b8e4d1bc602240948f0709920374b5f8811102e3c9c45988d50e0201c475582d11d8e0ae45b741299dae1c0ca8a8eab04c6043e06d853481f31964789873d15fe017c30d86931c3214e40b080f91bc63c9c37f87011e0e3aac26480031a46043c1368395129a34a207cc73d15fe0124b3a81b71e4e1c043f78e9b00921cdc3a1861b0c3a1884b4a94dd174629bc9c78421083e074c76e407180be123c30d8d211a46349c68f8d2900e2141c2fe874d0d6210a4ae540e38e06248ca8a9729050a038a00acf2300be10ec0848e0f09863c4c02486a30d26187430f8e190a7205846e68efb1e4e1c1400a805b94de016a031c4c901ba5afc467850a80ab01240db84991dad0126024861b0c3a3eac02a405d8c562c7202ac04930663c8a024c06301f226cc0ba81290c36188430f805d00aa01240958133037200bc16680b1047501563828f268093378c02f806301f226cc0ba81291e46124473280550072186c3108eab0342054cb288ec502c604b413c8e9500924b844da82b11df23b5a096c9b30c361a4c310861f047208dc096835d13f1054e02f843b2b660b3a02ec05f00c603e44d9817502523c8c24885311cca10ec30d86930c42187c3978f07025604cc017808502a6398cb108efb084e2b3c6f181b900ba02c43e48ed714ea380411d84eb2b662dca0a9c05f1e46124402a843b0d36186c349870b2cba49f4ad98e7f1d8a2c2464641299cca015402f80390c3618743179783095626f4755969504fe098c1428ec51d2a058c024812925c24e34bbf82d72c9a3a22094c05f090a123477d96f71e0d03e6732805500c6017c21d861b0c3a16c4a1294410ab626f479183d101f2020c52b84a71df63c1c731804b084e222471a815702a6383c09441538096017c7918491007210ec27e84c9048e378c45c87f704ea09c417b8eab134239fa094c05f1e461244732805508761a6c30d86930c421c2c0a994672e3604a415882431bc659445518dcf23a9054e02f8491007210ecad98e7f088e09c49db41298c363744b8d81c481f3017c4de8f23092200e430e862102a605d40bd816f1c323b1471a80fb04ee0b0c1b5837704ba3a52063c05f0c36031c2218dbf284636b2063c05f092200e430d861d1a7e34ec69c8d310c4a19744c092ba80c7017c21d80630986187439e8aff0c363d2c1e8962d1e4e0fc43108e651e2601540b296f71df6012c00a85391c323ab464c89c1018e03e4094823b0405005602f80150e0a09d475540638c3a1cf457f861b1e960f44b1683f100be1cdc3a086931e265bdc58f855d282e018c2ca85391d8e110c70c8d9d205e1632031c05f0c3a1cf457f861b07a258b47328f132dee3bec213804b02ca01547938491007210ec31087051d5609d403188a7089256cc11d8fe9067658ec1d4455d8c3a1cf457f861b1e960f447328f130bfe017c2ae8ec7088636fca11819f1b59157602f861d0e7a2bfc30d8f4b07a258b47328f132dee3bec213804b02ca0154793849100721c14755827500c622fc45384490aba156ca56865b08e115767a5805f0c3a1cf457f861b07a258b47328f130bfe5bdc77d84270922012c02a816500723c9c3828eab04ea018c45384490c5234acb189361033e157258fc61d0e7a2bfc30d83d12c5a399478996f71df6012c0b280551e4e017c24880390e6e1d046928c930e0a14e4763858d1d56386458f827523a639fc19d965107513d2e79183f187e21bfc7934be7b07a60cc0298051009e18747918e951df62f9c7a5502f872a474a692c61b0c3a3492812c0f7094e2812810c28b29e5403e3a1861b0c42403c11d4ba38e86186c3108ba306ce58f2807cfe906c53b2e14394f284f70f9c13d40e39dae3aac7628e951cfe386472682b501c53a6e762805f0e86186c1b18e192c4e418cb21449980be1d0c30d862129ae06cc4268e7f093238624f3c7370e7a279a167c6a50c361a4c167977f16bd279e0eb81d313cd3a267558e9505b638026e7cdcf04ee09ac7444dcf9d9609a474d42cd8d4a1a4c166805f0876186c76b8eab1e4639fcad98dce8753017c01c8e6507523b1277cc35d0475374602f843b0e6e1d0439e861b0c421cbc6e88dca87e358b439e8aff07e1080e77c8203001a3c4c73f8f231c6a3bec02b88352ca5402663d8b5d07ce33e27fcc05f08761cdc3a0873d0c361cbc14183551b953fbe03680670a210fc602f843b1c1e186c1f84fe980be10ec34986210506519a77ccef900bd389651289cb07ca2a02101c2031c49398e7908f070c023992121c69b0d26090a712ce6302b638927f3c2c72b6d0f4667b82f507a13f8e74585b89fc316c40224fdf8d7e56ea7d5ca6b14f2196c5384f4b8c8a2baa585ccf71616)))) (q (q (ReplayFast.packedGroup 6 0x1b6c204829b0fa625a44b2896b0ff61ff445c8bed26d21c5442448b9af5249dca0e8bf317e213ec8c248a797ee177c35b922118022ff43a59363287a572c5f989530e4661545348b9119222f92447c18f2acd221635f87ed0f85193e35b864f0f6920960778fe68337066c5884817877e2a0a402c2dd2c390a361bc828d2d251a9e3aa86a68cbf11a432f94e08247048c49e47378f42363a39ac3e908e91b1e02793368d4f12cc325467b8dc2577a336c41b22a117161f1830c89c71dec33d44338f4e47b2094c5f919f604a42fc85f529a632f4c208bf70b8a339c3b0851f0f521e2c167831d0bb60eec992896912ca45b4531975d16ba0a541f18ea32b2233cc6d080b919561aecc1f8e4f19e904a617a8ccd197a1a9c3b687370a3e19b42fa85f90bb60eec36c86c7264a259c48887ef193a205c412829d06223a74b0686e309521964113879507323d8c2c981291d4e053c20e84e3071219d42198735100920965ec8b9317aa0f947344817a64a25943fd896712221db472e8c2322a64c7c60393cf18411b1e28f83bb1be6205c36c876d264a25a44b3896512221fec3638825171636dc14a8615108e4f3c69a4825a64a25943fd896712221db48a9870b279e2daa40bc787077637cc36c932512d225943fd86c70eca12da363c7a71daa369c5c58db509660a5430993988d4f17e467d44b78cd64bc4afa96d88173147c3b28e4508b61b1c9b395ef026240fc25580830aee02e425b86a709c212ec28547378bf2156c1dd833b0e6e205c633473781da30ec2fc855b029e131c3f78e3d06761cda336c2f50bf2156c1dd874b0ea219b46bd8c651846205e0a784c70fde38f439bce2b02663882336c74d0ea21c543a485f90bb60eec3d494d30a3e19b46068c2518422f7c36c89792eba2d2c53e8c070d1363cc992466d8f52131c2e2c3bb193d13e606980e109ed024e3b8923f0f4a1d3c28a921b11b2024c2e1873706421a2449a40938a2a486c46c85c50b865f0c0498103301a59a21b7cca706de14c40828d9719621afc1ca8bed0bca1d3c28a98ad18e20c847368caf2f56259c9058ca286df04146538777196232943b0975d16a632acc5e85e507c20ff41fb8bed18e21d4475083211cba100c5d386e306de32bcc1f9541228632b432c866d1aa20464057436f8da639b4942851912d232a40c88ca32cce12b435584f8820b32c46538c31147a1f2c1878c71020a32a440b8ca50e9e17ac3bb87a31a4231a4625836d06de2afc475923e902f1f2c658830f24e231c2406d4af325a259a3fbc5170f9f17845a8479f8a3e0b3a3a3c76d295e536c97747438dbe19acc1047418db63eda33dc46d0c2a1e9c28c84b3126a5a64ad488c71dda19ea39fc8fb0ffa23acb1286090c0a1cfc936473d8b2a394a39bc5dd0a3248fc2ca94cd0a790e361c682fb15a51cbe3ab916b07d2531a385c6b90f691b265128a8107ce261a356c777262217ac28c92668c4b18945d546a585463b4a351cc7907ce2d6a34dc6b91acd1a4e6dc8c848d0753347e8468188da0122339c3e517e919be10997548cbb103c682461b8d7a186a317c6b70d6234ba316ceef18f118a677f8c788c4b2e7c5cb8199176d18861f18e5a8c3f10245d7461d98e23bd4658461b851e0b4214bc61505360a5a006c00d15d91846006866e8b9b0034749458d801a2b2a173c00d05cd137e00684de822300340884581801a37fa29bc00d0a6d15760068d6c8a8f003455444c7801a131a29ac00d135d08a600682288a1700345284507801a280a24cc00d2d3512160069288814700340514471801a469a214c00d2e890be600682f8883f00342a343f1801a5c521e8c00d111d026e006809a870f00341c343c3801a52621d4c00d29390e9e006888482170034085438b801a47321bec00d0b010bde00691bc85a3003435642cf801a1d1a166c5ed1df90b0e62b8c94850b0e6c54a427f8c5a30ca13cc213045e20aa13ac94115b109b6466850884d71a64350870684c72ebc2058c3884bb009c01684bd137d093ea5e948d2952349a123ccad244232fa121cd0b18860c3c641423babe2321a11cc7570ea63022101c78b0f3d071650497528343550463f419f860210741c541958bca44d20c2c6db0f9d05ae36d8e7c82bf173492e41538f5a1b22096c39902bd04a620e824e81930c44064410f829e3a0a084c76d18d903e6b0083c281c71dcc1be40c7b0a201c6341868080c71d54548405f8eb22bda02dc32d13d901563af8de6809317a460b40158d720e9a009c75915e90036009806d00d200542dd89b31c16156cc1980531d0e013c00680510086017c01c843b0c36187471a8e951df63c8c13584270c8a2c7423895b3117259443fb81591d8900565f380138092017c00a80551e4612447938013036a069c0d98ed71c9a378c02d80890e0a3c1cbe584c901ba018cb5f8e35101a205c081883b11aa060c0c28507077e177c77281d91e41004e7938015009205e402f87370d361d044d99425288216c452b947d0ab63bec78380131af239343f78c972cea38044f38ade80ab01240bc861b0c3a18bc25597211d565a544d98ec5036a069c0d98ed71c9a19cc6f140158092017c21d80551c1e04240d981a9036e038c00a4055833e3c4c39e8aff0092017c30d86930c3a1cbc0388f2307a201540da81a70366) (q (ReplayFast.packedGroup 6 0xbec38096d51bba20e42948314907301ac03483b7149a107c7dc862d086e3a123c6c3f70f1a1f1e38f98bc8f7b014c027873b1ef91e36a0a85fa872726bc02a87ed0bb6100c1c98249315a1bae6cb8639949a14a62cf841f0eda1f444b3891113f6117e57c89ca883f024450e43938d7e0e541c9431595b62a3c5688a2f131e0c545644393935e0e4c02a801d00d204d40ec97968727100c02a87ed0d7e1ea42ed806900ce014400e801f0042013c035806d07fa1ef41ff8135046a0ee40ec81e3037a36a420f85fb09724e5c26c87450e725b541c986591322280c526441f83b201ac03483b900da16ec2ed80510036008402785f513ce156c03580690772100c03685bb084a264437187c1083e117ca578a39061e287222fc96712221bd432c863911a1107e4f989dd13b253444f240558fda014c00f804f2eba14a46b983e107ee01544f68a7d0a3e107c0ec845f1c26318c468445f8a52007c3d485db003a20e47b5441f87ee14a43d4801d003e01340278f39007a0ce47b540558fda35cc1fb83e100d601a429483b9003e5d7411a86bf0f520144026804f08be015498b8a210cb21bac380841f071a3dea20fc067003602f403580690772176c20181d903c606f4206841f0ab617d43c689eb13e6274c4e1897f062a27923c6c6f512824534a578a88883f100c00e801f0f1a107c18e8339083a1f1c4d1478d8806006c00f878d083a0abc16884ad14a21f1e5448a251d42261a22fcd7307ee0f843b085290f5201a4029805100420134027806d08be1f1c0da803d14121b7c32b87c10b72233a504ca0911a129464f589f313a6270c8bd897e91a301b4035867514c63eac4684a0980d2176c00e801f00da16e417b8839944a0c7419c841d151205ac4d547c7804201b422f876100d220e43e34a038e8e28e40cc8a1c9303006c01081c913011a2636c868893db49dc2fd46f580a6014400d8021009e5f9c52a89fb0dea279e7de87451301268e4f989c302d6268a4e0c3f7144926be5228053009a2162294d75d003e008403683fd301e04cc4d785292a1d26fe763859515dd26f6395873304263c2a4dac6d918b926ce02980510dbe5c924cfc5df2669216671b93fa8e5b1fb4aa542158f020852020c041191d18063008e488e37106c389c18f23051a46bdd9426899f196c9d0839910b10bce59d87b683375d0c0cd82f289432fcc61b839b19c1126e70396cc8853014c12e848086331d74c164317993a1a442678a812a120f840c8871325f61cb42fa8e41198a10a4659871b07c254242678a81032210a438996670d560c5cc7c80b731a61fbcbb14317899e0f84a848a81032210a424d85f50e260c6418b899f1cee011425081d903a6233c5c78f0b04851cb60c896a9099e1c4c97d81912bca32cc6628cd509a2342a348c4cf0d221c4e3708b07312a2142348d509099e1a4439692cf0e251cb63f78e9c8e27133ca848691283a1c4c5dc98ed25f633142f386d91c8254944b488cb0e5a18c46808deb0fde56b238dc6e919a91c4e2678cb28d23133c641442989721b3c05d941d0852276a267c69123e6066c1f284cf160e31d2267c19b07ca32040cd83e50d2247cc2678a850dc250f4763895912222be4c4a8c2e8d23066c1f287572a120ac463984cf150a3274170c6b70db21e842f3936912b6254c46188cb229a463499892430f9a092c170871b321d133e712950907c212e436780bb283a10a40c889da88531bcc348439fa06a06a47b0419b993a066c600800d17ea0e7cc408bec873f066c60086e117de00345fa8bff0f422f94a8483e10d6e12bc27e8bfd287a256c4a988c32df6133c21d80a91a7a2e4414d8c912fc2184c5fd989517f23854335915a83372fbc0068bf50f5a2ffca8483e10f961b6464e819b0bce2e4424284291a7a2a1425680a90d6e13f426788c1118645344ad87cd0e264da2006cbef17ca2ffc4e5950907c232742ef800d2fa6487c910921d0db21ac45f68bf930f62e4420480c3157e493c4b388fb17e2244499a871d1dce2ff2006cbff193a26cc5f985df2a120ac41f087ab0f0617e436188a717da2ff49c783b131b602ec5ed8e150a3e3db486b839f17a24114103820503a2072c7dd858b03860c5c2a5800c936727144e48c9d17fa23ce25989312492240c47b891111ce17a428c874b0ee2166c47986ef0ada18243cc80e10a02055cc8444e38536138a26fc51709624f0225dc3e11ae502d625d80230d4a02d426f49afae76580c22f49a199fe2fe41cd8c3c93031e2cc1c850a929b1854369928509621aec8aa454f8a3e153a491c8f912d23572179c2f30f691b5e3f691de852f1b5c14b48d98166029a46ac765005e114c7ea48cf8e562f2a466c545059d231e1b58421118e055ca7a48c7906220f42fd85bd15990a36068828c917f322466d97c719f5132e2f08c8484c7098c67844c5adae5f54b5b8087098a132c91680aa9173051c3c585af0b1513be2778f87219e13ac86344ef89de3e0c2738f8489df13bc6ec488f8c0643523e9c6010bfe432a0c9c19307e6223a22acdbb23a90cd622a84da85b32f8c0488c2c83270fcc0c980bb0542428c8fe924d0de64f9a0cdcbf7117e30045ed923512d61ff44b287fb0bce272c3e988b917ca2fb49089369066a0cdc0cd82d8917f2fdc60087d317ca0a84c1147d38bce) (ReplayFast.packedGroup 6 0x24e49c38043161e007427d8ae3156600842c993dd11920122010c05300862b8c9c38b0f156611b40278ffd00ce007403685110ef613ec88a85632236008432c8341096601262fb8afa80434e1c58780211b2e4e1c9b38b0a80870124021893906ca2b1c4df9132808724e40249387003a01a40368aeb0b72015455584c30a6201347d1805300a2010c027806b213e402c88c8e7b226611ac23487030ba2056c858910901aa099c68840559fde0072024c01d0ab601a4b528053009e3052010c05300a2013c88e909b0aca3a4200eca45003a0174540401d8042007402a8053009a3e8c02480d7189a01a40358109270e17dcc4383b7058e0dc4060410981ae01347d1805300920b8c62685fb1356013c026819103da07e40d8966704810156b8180d7009a3e8c029804905c631342fa89ab1d3a06c459a84991512296c3d886c91cd1012687a84eb21dd008600e802100a601342ed8c4d1566012402a8aab2b562b0caa285e1155d01562f285dd15862c1c5574049957a176c0348053009e01b455385bb1d8e162480291150ad22aaa010ca4500aa0084084801d00ba4e1c49c988715e6012450d41099682017456140d7809a3e8c0298051212a13ac84b402180aa2a2400e8021148a014c02685f71899008600e8939148a0074035806d270e1c3452a802109860134034806700a6013c62681d9310e108c2dc903b076e0c6c71482b101762f4455040c18392285a024c04d1f4601a40298051009e01ac1b583b7058e38c42368a70804301ac03693870e1a1b843d587a100ce006c01084c100922bbc5558ca715d61d2c25786b726d2256cbf0828f05a21b0c211831a80934e1c026805301822a7c5468a9315361dc4626846d221e076454b903b0c060122060c01b004213049c3805301822abc57e846d221e13f457d40c18dc24e1c3d5936326c24d4c55e8b2b0e2a1d4c47c86d51092186c590405580aa291402ec01d0d7e1f0caa593b3009a3e8c029805d09d6446202ec0c1004201b4230932d2202017483940c1809a3e8c034805300d601b44d986df0f820ed42db82c7046e448a02ec053221e01347d1805100d601b433a912d044e017202ac01d009a3e8c2018051009e01ac0368a45248625a44b38965123e2444060810914f2015459280d709d6400484b8377143626cc33a81ff1661035e0298051009e38c42a18a1b13662cc202ac76d0ff64b9436c87a3003a01347d1840300a60144027806b00da04f402a86590cea3bcc4d986df0f8208dc27584931e0242547188269142225c435880d6846f014c028804f221e400484b856530e101563fd86d90f4601347d1805300a2013c243865314da2c74309931f0d6200241f080d7221e400484b84f106ee0ecc50a82df136e63ac208805481af01347d1805300a2010c02780d709d613947fe90951c620ecc0ac82df049904f63a5891f0f4600740268fa300a60144021804f00d601b4320865f270619d4748815903fe25d409e8227221e035c2728c8b1006204440e885504ca08dc76a4265803a01347d18053221e035c02890950e1e185400f82b104ca2a94a6b84c51ec908de0298051003e01ac1fa823716be5f841598aa4844f13ac3229096827b04f4a7041ff8cb6150c09ec4eb22590426201924312ce244436c8a7900a601443b681090e96089c32c86531f5504260298051164a07fc9d086590ca62cc2060ca81003a56b45388a790d7a100c92189650ff6259c4888969123e00740268fa300ce01ac3a580c105ce04f416b81090636196485882db12a10b9e36c82270cb2042209ec01d27060e64201865f0eea1af4ad68623009a3e8c02781090cb22a74a708ef312a213ac235859302ce3c3c80086f506ee0b9c839854d220204f4457847d292e111a09ec82f10ae551c09e42e7ad0654ac499410980ce014c028806b0e1e3a7c6c682e706350306201924312ce24444b4801d009a3e8c034805300d6030432c945907720424163d0d109d64322084c4032486259c48889650f26117c4e584030fba27ec2098a248183007474e865f0e961dd430a891f0db201347d1804f0f2e2a74a708ef312a20e649c1816709d6164c787900106ee042437a80c08213014402789b10f7a3ef44d240c1856200740268fa300a2010c02780c105be388c330884920e611541638f66803b00743d881090fdd09065318a8914aa25145264109935e17dc4d787d90fbe4e1c3d5801d00a2010c027810916da17e418a8cf712ee2cac5808aef142e2af43bd846d1bca48bc86e80490a06140412088f911f61674401891f12ba24048b493fd0cd10c564d7801d0bf20bee0218a6312e6296c52a88f31489072662c8a07140228545068a0b08da166c024410980d201ac1db83b90392163202ace171335007653c8a81135e1afc1c9801d072a3ce200ec1090fda01a403680550b761e346cb86bf00a2007400f8021009a013c03583b7062a2b4c1c68a4d256206c417d87010bf606442eb83950e6204d411a841f2daa37747dc810509a23a1218ac7ed00aa1afc2ed83950dd504263f6806900da01542dd878d0f52176c38f898102120bec56998bd1b2e0ff431c42fb80a20134371830482131ea4034806d00aa16ec38f89810fda1e346cb85db00a2006c00f8021009a013c03586a10f8204242fa87c707fa0ffc01e8235055e))) (q (ReplayFast.packedGroup 6 0x25ac29592850a7e1db476382cd0c2e4bdc65f453f976e16d468244618a7e32c46408cc330f662c45db88fb12d6118229fc5170eda3b1c166874f17a61f3c00e8a3f148609d229bc5bd17d20ffc6868cc71d8e1d3c25998612322192c65a81f902325e8a295c6db08122b7464045298d9a0e542de975d2e62335c4b18cb709661b64669876d2e8225a446585290a162fc43a88cd70eda32dcba0896b0ffa259490d8967122216f44b18a471496522c4cf8cc90a260e242c987990c0a18241d083a30a0614049374529aeba119431884f5194a13ec05d96052fd9142e89f97310ec65d741ff85050a1636f40c898ed22ea0dfc27886e919f9142ebae97310a0a35dc3b1843704fd141661a8c75061e334a279cc7508122eaa278c36f1969139639885d2889b17e43c194272f6a1a44b61844d0b2264acc2e44df83221702262c213065203543b444c1829e5fc2243d75301ad11be7ca83d329f111ae2f286ef29b64a12234c4132545118636d96b488bf0f8c72e44558e9611ba228d249133d02d630986b11121001e00380b48173001c05c4447800e3b9a0c9c007032510c600388d4883f001c352425d800e097211dc00704751046003902487a7001c4cc43cd800e3f821dac0071fb90e7e00383d28727001c338415f800e057a022c00700890e3600385ce86f3001c5e44313800e0c4a1b2c0071d1d0d660038e7681f3001c07c4341800e5dea18ac0070a6d0bee0038dec85cf001c70642df800e114216dc0070a8d0b46003853e858f001c2c34075800e01d200bc007002d001600380048567001c282428f800e297a146c0070a1509a6003892e84cf001c31b4265800e28ea126c007146909060038a32846f001c5184233800e28b2113c0071451082600389fe83ff001c50941c9800e283a0d8c0071409054e00381528353001c4fe4195800e27e209ec00713e9045600389f08213001c4f740d7800e14aa02dc00700b5035600389e8818b001c08a40c3800e278a060c00713bd021e00389da8107001c4ea406d800e273a035c007138d00be003802e80d3001c04140679b86429a02ecdc32151014e3e9888f219d014602890f70c0643ca028c5ff06b1013e38c8bc1225d01367b78e571f45010e7678d968043409c3009022803f1b84168401d9cc2181200dc7550861001e00d8043000e1afc4e0914a8037006c0608020800f010c00d8007004227ec526801d0806101c8c18a24803b007400380430042006c4fd877914c601744e5831f0f461d746258a5b003e176c3e5852914f1007e033806d2bca144200dc9b314e2010c02e8a6300421dd4003804d009e014cc9381ef0806176c55d896522da008402198ad000e649c20e804d009e07bc2ed84030f9601a4028806b0d7e0ee400d871f1e661f24a0c831d144a0f844d19591061a25ea00dc7a900421f2c00e80670036007c03685110bf645d425c932707fe0abc2e640539e72076420181f90042007427d806700a6013c03685111276296c2f08abf0ffa23ac30685930b1229e452a837b1489010e540800700421f2c3f7804d1f4601ac03480430772014c028804f14f2272c3b6874b010e27ec307839b202a3fac84590c9011e0de408194ff03062be4c33883e810f272c0358069077201440278f391d4a100c20989ab10362892021c021003a021c06180d5018a010c5128a79083a1db44d598ab17ae25944c387fb287a4ff451e8a6b28b208cc38187f8808700843e580c30fde0c9c028804f16262cdc02182291f7a1e2c5818399021231a4c1c851f15ad010e00e800700421f2c06187ef166e2c4c06280692d4a010c57980d72035042619d8069009e01b42dc85bb0ab604cc72583c281af01347d18021009e06542cd81d92086231c80240c581aa00843e580c30fde0c9c00e806926561dac3c596a521f2031402140d581860c9c2018a8126561dac3c580c5800e008400e84fb009a013c5318a7914aa07b43a5859b0bca07e49f08606818303044fd40c3810e00844fd8a25018303b453c4087800e0084029805106524e7c9cd94510d421aac1538403010e599c54089871356293435c87552ad648c44a98a71229a5c9491a89fa810f001c9cd82a706524e7c01087cb1502261c4d58a5b17d21c5c522405d803a1f1437c8394800f001c2ed817d004206440c78a2514b6298c02e88fb12d6014c94280c3253629c420489fb228626aa003c00703f2069c06081cb00a60134027839f1f7e43ec7f890ed1f1a021c06880fb02aa15a4279950b0189030600381a703520084028804d009e06445318a5b0bc242748038fa11eda3f34043828c800f063c512819102fa001c44d88fb0042296c02ecb831489001ea9d840300420074028804d009e296c02e80d501ae030484e90071f4241140ab80070e0a42ba060c0c10041035e06a8021003a1f149d9932d0182014c028804d009e42748038fa1222e411483b815701a600dc10480072d1242bc381913881ab00843bc8323079a1a3459780c18bda1784559405d8806030402e80ed166d030653180c30bc223d202ec4031626286c51585e1083a22744dd40219512008400e80d501ae01743f680c081af17e436340d580d25a942fc93dc81832a0417d8a7880bb0074033806d3102144202ac6b309bd00860108a88809324149ac404396262bcc2cd8b368043) (q (ReplayFast.packedGroup 6 0x2a272c7711e22501a1cec76d0a2e0e745bd41ab83560f7a266c95912ce4f7a180c8d711b645344ac93de841f083ca3342f98552157417c8300892f0cc4c78449590b23d3c7a34493831e0f7223dd1c10826563223bd7890a9623321afc35f06ce0c9cb6642d38d82128c2558eb6803f1eac00f405180a240cc818903685831b0c16940ada31e02b4160447392b224444ae85dd0ee2166c57c873e8713164c1c444638e96259c4b289110ff650f456c44618802542487444438cae5b14328443581e20aca1e7c7a71d69004ec418012842b1b9410a434b879e0d2a1bcc0bb06f10d96196836486871d941a142ef8ea20bba04ac41d0129024e193809280470fe4011442b8a3e22e21cfc6bf0dad089e113819287270b2c32643778f4e37ea1b9c7a51db50d2e1ea839e868f1e9462540f98f5a03e216dc06d05b50d0e22c839332090bf67e7834321b50b6687e886f21b50b461b98e1e852728dc8478a371fe20ddc85e426d8fde636c3c18e02847718f46f08b5e844306f41ab81c0843f15fc1e141fd81e201a20fbc1330b6107c628f858b0b2216b423d418189f249ba08ed03f23962cf204ac6e704ae450c260830508ee032c132409394c255048a184c1086a5b12045c6d322aa4a1202fc19d047501564a180931281004e05d82fd06d20252008ccd700221b0428b86230c26004c01d8d7d02361ad408e805f18262fac0458c2d05b20a5447c88f71d8e0154727881911ce394c2748c2b172a540412b9143083a307423b82d080bf16f46638d0d17d232141f1832100bd0476c568762823709445b3401399ae004c9fe8d0e81bb063c524409586220a74c81408b984a267c609405f8c264c6458688f911ee4b9443d92790f2211d202ac7a50129004e4a992491cce33ea008ccd7023632d4258801105420fcc009979d02fa4e7c1978762802723e4361934e8023321408d801103e21d6c009862700aa254c02f82512aea350202fc05512a6235c4608011002618ac0f882210c4e00dc190811b05621d6c31184b104da335c28b94b10a8207dc29d84cd01ba0d1c24b805f10024afcb2f80ab01164a7a02fc251167d015666b81f10022046c0098cb509624924315821f0c4e00dc19082b10eb6188c30987a50a2e4794bce880b02fe060402f811d0ace158440480550a76237446d88c312b252c413680dd2cbe2cfcc14411d80be07c4008811b002632d4924979d030205fc190875b0c261e9428b880b23ca12c4315821f0c4e00dc1588623023a015429d849511ba236c4618959296209b406e965f167e204445487f51012139c3218472823b07c400883210026189c3158cb5249247943ad86130f4a145c405805f0962188c3c7811d099a230c4ad826d1a1d0476008849703e2004c110803706420eec3ad81fd023a07dc0b388e111024bec1a541fd8bfa16a447688ff0be213fc59c96dc80bf094408d4013996a07f4009868d0cfe07c4190811b056200443ad8cd70c261e9428b844300be253ca5c89612b82202c29b89150ac21e3c46288df099a07dc06e84611e99004e27281f106421d6c30987a503fa004c40541fd823607c448681fd2972335a136c3e50c9d07f60fe82511a8107f61f29258802732d400886130f4a12c4359892719ae110c02f94b912c257040098915092e158446284cd01ba13b4136411b996a335c35981f116ce088c02f8cfa80c30f840e1401199ae32d428b81f10eb6184c3d284b108861acc43485bf2552118c030890d122a124c2fe924911be5e742a081f70112046c58b801111e221042d285612d1a060a008c0dd006622ec4098509015613b4273892708560a4c00841f78a2e110c2a081610a7507c66058c19184a07f460940e783ee07c407380cc8b3b0fdc6b9858787ee45f45d5871b19ae0fdc66682510d7e332c36d8cd316ae2b7414887c912d21d7c66786130d6a161a2c4d7d11949161e40c8cb68a8f151c3fb4197855a065c1ed45658e96166c2f193568ac7381c24d83a723b1151e5e982750039150e3a787790f46312c1b68c688a7f14642f58e6c832b145430a877b16e102c614f97a48047009c01180b1032914de3ac936b0a75142e1b78d3689cb145c66b4461b00e23ba1ffc5e10bda3452128c2512eba365a029c053205640a42fe902c8127238c04943fb8f161632128d7312eba0ffc230825119ae33c4a0c819131da1d7c8ba8ce509e221cc6814251ae625d741ff825119a633b40c898ed22ea338427886e91985094612885db07f650640c884e487f709442f38cba84a31db41fd86db0f9a259c46d825119765d741ff9419032263b43af9175197232fc65b937d194509463b683fb0db61f344b587fd2e625d741ff8251032263b48ba8a8b079a13c40fc84fd0c1909463b683fb0db61f344b2916d12ce24444b4886b05ae142cc56975d07fe1b346658c7909a24bbc30f829b19521964be880bb2c0a18d45fa8ce90e564dc432d817d19d607041289313040a0e321fdc76d2eba14dc94283fb19962ebc65d84d12dfa32a229bc50b0eda14dc41083fb175e610c67543fb92ce244446d896925ca142cbae83ff28320fec0c898ed0e561cc43a4875f22ea2a2c99e879917662e9c5d59187172114de65d8ba9198214a60c898ed093d118628598ad2e620ffc2de85290a2e2fa429b8461024a2dec20188f711f6) (ReplayFast.packedGroup 6 0x114237804281af1be4c2f82131c3901de534876900ee60da06ac0db061501f619480f702123b3203bc0770086084c34c8e1c80ef084c12686a10d3201dcbca83b705161c241ca87ee80ef0ca4109807d00ee09143b486ab055a0aac153824d01aa035c3c3814503ea0f543378ecd29f21534097817302ee0d2c21c80a50b0607ba0fac1450652084c06a8787055a0aac06b824d054e0a84355807700be09d4449836102e2089c0fa4275828a1e1c355807700fa084c0bb94ed2f4e07d6a7c854d0872160c0fa424584261be470e412f825e224a121c6ab055a0aac17d40e5b06e104c253832901ca05d409985ba82130a1c56240e59ad60d8a021c32906c211ec19d8413077643a40c79211008607540f2810921620914072824282130a04a6a4043831e0ca420b921106c2010c4128df10381010e446818f112604bc194942f0426104c13a81e903a20544084857f008509d6194836108f63822122c0db05722d341f58e2d113e38a4b5942439eb63d247a18f451a963d42113c0f72b6d080e1d583ad00d1076e7158ff2806b011c01a93488337145c2f083471cda05ac3bb8d05176e338404ac0950982450c15282a90666289a053c5e119a631d43b680a719aa1d2c8b08e6b09a60f941df8bf1131651b465286b10392333a053c25116ae1db42f080a71756102422f91590b122fc2053c25116ae0a5435f87a90eda17843d286e303362fc43a88321018e144c3918f19196e12cc36c89b5124605f44238925194a1ad4667875f2bce0a34065809b014d066e1288b570f521e94be88093194a253466841059aee1d8c28281051b7a4b1c0cd8242820b041428287631aee32046208323080e080c428875503b6514c289939704fe0b8430e420399021d8c62084070a0a0944c7682491bf209fc1bf8d591c29041610181910a0a1d8c113825131da09246fc827f191238542688ea1020a09045694227840614140cc8ec703221d8c428827f0aaa179c75782271861080e0c885050ec63204763820310a233f464085550bce3abc63882279dc607e4ab683e10799080e2828c811d8e1d3c61787630f4635dcc76824904fe0dfc2d88e150762208428a8f5f063e3af20cdc5170bc2066c6408c2f1446287c3a78ec7059a150c5e987f7003a049413a419b825231048e884070eba049470a97d1196104a628b85e117a6250446b874f1d8e066463492ef068e14f413b8321064a5592018ccf71b2e00c40cd81a519ce31ec35f87610f52552c128984122961fb45ae8bf707c233ec64f875106421db4a8b8bb10dc6107410181290a3e053c3c5897908560b3c2c8858b197a0ccc24e974106263a8c17c843119e5080e66d853f19ea60fca888cbd19e6148c7519740834b31ec290839f197a33ec64f98ed22420944c20927719b6142c25686ab16ba2fdc2f7920b0c4225a41ba8da08337517467b82f50b7a1672018cd9719ee066c3f78031031e365c67b819b0fde00c467c81a517620a9cc0d976d07623d8c86d41a599f61db43a586db040630ec91a89650ff6089c67381a52ae632ac8a983e10105089e67d874b0eda1b6c1018c3b19f648d44b287fb0e964da465585bd12ce24444b4891f0eda1e8465e84b3048a147c9e78cf32e92356c1138cf4848b32f45f48cfb246a259436d8cdb0bf609147968cf5132e089e36f822716b9080e2099403065e336ca51818f24a65dd45ae83e10d561ae4b338e432b9d00c667d8cf9193e080c673852131da448465e8cdb095a1aac90585ef12d20dd49cb80310d6e32aa1baccdb197a0644371841d093e2e6c67a40318a4231ec67d8bb11b420a6c0188bf71da233d489084ad3189080e67d8cf91d9216f463d8c9f19f61db467c874b06ea57cc9b38cf50cb21b4c5f48cbd0f9a2a744b4896719b6247c48881290a3e080a1bacc9f19f233ec63d8375176210743b68cf318f633e43a5801316ba0f9c38590e912b210044888133064e5d9c2678cf486eb1db43a587a10db62f5c204829b16ba62ac4b389651222111c65e8cf30966184c35883b2833733dc67c874b1b2e1eac3708b0719ce13fc63d837519b624e4c2a878330e62ec461d829b080a1dcc19183c1197a12cc36e84e317ee32740cd87dd132a1ae44a18cf3088e2d72271c6c102660f0c13c805b19e6063404d806113290f0663d8c3b06462ec42028cf9195609ec17986b726d22d7464e895304ce33cc3098c9119790dd665e8cf70ee2365c5838ce70a3213fc63d87ab19f21d2c2599355195613b41e08bb10846138c5fb83752be64d9c67a86ff1e1a5bac5ae437594ba33cc009837516b9138e13c988319e62d7430983e7052a1c2c4ca89590daa0f3c67a809318750f0667c9355195617a4259851918f61e8436e829b09c609e467986130d62265440c95a9078223e42e5427982661b0422d93671c8a09e437f919d00d5138e63d829b0dba33e49aa8cab0bd212cc5fb8c9d0642138c4ca8cf52be633ca27fcb0719ce1b8467c87a1031e621420d985b30be2e8466d8b5d17ee32f42f4936322d612cc655895b01ba29f45d88d5b19e513b6aa58cf90e962c1c67387a51272336c3b88519310e30ec65e832309da33ccaf9936719ea196430a953922d113b63a587a50ee2146430986b1126a22ac48d898923522ec48788cf489d3147c29a44e78426016c167400b8eea))))) (q (q (q (ReplayFast.packedGroup 6 0x6063b68751295e3a844b38f5f289105fe01b80010ea20cec93883f7315a16746cb917d1d8e05fc2f0810082ff2ebc1318f030e8102b63b686d3250a25a44b3891f1222191c3ca84650711021676385c880ab177402a403b8f161e7a01bc25100020cec3a887a919e21d8c5b398ad190a0c8414a83e3006e33943c58181098600ec68183d504461ad429887610a3e0b3c4bc833300da56bc21d844f22ce244c146890d122e0e8c042919510ce220405683cb069e20440bf882680771d8c3c5803b0d9633ec3d4875f0e8634243b781a519ae147c4bc8a7c834b1e949f54181996a06041288b67196a1aec67d800119e21d8c01b8ce50f16053cc568c8507c60a54190809106761d443d48d0307aa088c3b08d730a3e153c5a485930b5a16bc7ec8d49069e20b4543885d1f5e21fc0548ae5156210340da87fd0c7e18320c0c33b04a21d8c01b8ce50f1600ec5b386bb19f60004678814f315a321414a83210ebe12dc684876f17d2331c58684fd2ef2335c4819439023900ee30986151a061d0c6844037998e0004678851919f617743b8859b0ab609445b38763315a32141f183210f4a02443a885fb006e32d401d88ad0e5223ec475888130b249b41bd8cd72a623424af98f1d069d00ee30986151e2a340c68495f30b6100de2ee8f1f043900063a8833b034a0944c7681912cd632240008c850ec62d9c6728cc70f4e0c8414a859b0ee200dc65a86bb00761b7436a8bbb093e342201dc4af19ca1d8c3d4803b0bae12fc25e826503021d841678789125234220c0cce519ae16c428a8f112b5100ee289852127b256a201bd66b190a1e9c66398ed19ca1d8c12886cb272e49dc39c852d0a5e335c0ca8d090dbe110c3a18255007600ba000d8ed034a3224b35819104a21d443d1876d069a000463b8cb916b20c8436c9325052a117c4b48bad093e337c30a8e6d257a144c9cb8ca680030d343b681a50f4663b4644966b0322094419d87510f52166c1b493970bae174c27884ad097e12f4132803707c200043918515057a1d8416787891e5e25a44b389110f320e841d1818118e62d5466082950d7665520c0d8ed19123cbc4b587fd12d2232c9cb84f10db2255c5368180857b32dc5ab868918e900dec5e8d73079a1cac103820503b2074c785400183220da42eb84ad31da4e5c27881a50b360d341b5876d191259ac1288751074a1b6499284fd12d2259c4b588651196239c48887fd266215b43cc860d07420e8c27c81812c7e00dc0198001143e260c1e4886d05790da60d2859b069a1db4c768c892cd606443a887310a261d1439c8521317a0f841d2932506d22f1c4b343a598e60c841868e6d1752127c66043698eda1d44992896712ca239c2b5856d08da04dc1c8840306d231d44068c7e86d30c84c15434d8eda0694c768c892cd61d4467e86d9264a25a44b3896b119624443fe833f0b361e6457c83a1074627dc0c0852102090606c768c8903224e5c2eb84f1095a13f4318804b08ce0604306433f98ee0c3c61b41a59b2e49c40d24307b1ca16c437087ed0d7e0cec1288b572766333c0c9843c848b1d843d486c51ba6114c17c802e83bf31dc37793730cb24d9c27841018eda1d446348ec7068e0cfc12286850c9503de20d83f7031e5c7c1ec86a10e7648ea057c3eb19d233b40578c7919ce03dc678876d0202500c66c87670b360bac32c865b072a077c6758baf0e4e1e24b7286db08ca48ca175c7512b6a49e20efc76d0f46196c1ca8ceb175e1b7c3c486db0f9a259c9ea88150b0e144c3b083a8820333b407b8cf119d2088c30980af18f20ec47818c392bfe0c7c675810103be196442d41df99b21e1c6788ce70dbe1d44a2b8be919760da4b72882120ba2b044b3858520b221ec7eb8ec72a5a0d32080c31f0eda339c3d187510b362be44a189350a2a167207bcce9056233b40578c792c963c0c61c831f0ee6040432d80f70f0233aa080c7ed04461ad4421879b07c23b1c9228cca815f0fac1588ce719d25d8405781011e061e1407b8ec3166503de6748ced0cb2196c67581df125a2b8497880f705d5040667483e3064225f442183070cb2077a057c6b50c2633b43a88a5907c60a5419087a7077636f467883b70eda0e5493c83a5108602bc486891725ca09cc1d1880b10ce2524080918f25de1e542d08806872b196432d839487d709445ad43dd84a22d621eac0111a050f067ab90c2876f1db41f183212a2e2eba0c6c18d019623621d6c09518a50e7e1fb8c80872b550467543758da20e521b1c91110f65f9cbc682ee869731f41878c3c864b1dec340430b85220a6c5a742fb84a22d8c1488295176e450464042f58cb622f2170c27f196d0ae63c585068557108c31242a5835e2e02150c3f906350a061db938f0fdd09d6081899c80bb0174813424d9d8e1d3c3b685e1068e145c634831d17a60e641b188d72fdd09163a8876d0f46178428b8add03ea3caa113c5151cd907d63918725018d064eacf933f0e11054607a98d2825f393c4b4928481df04bc0778b8c825f212c594410987b6067435082ad14820542077cb890bbe2dda072d74f0325036e5dd80d797521b64900876d176d01f68b687dd2b222ee41288b42806b055401a4077808601dc7ca8329092501de1948109031e0f7476680ef0381010e06b985f00ee03943b4983700fa) (q (ReplayFast.packedGroup 6 0x35cc64087750da64a141f083211cba645c7518bb7188233fc3c5841d029e21842c8842d03e1022e00080370e5a34340388ced01163384a458cc28117000401b876104a233dc0388ced1ade2d8c19d87a90a3e022c3c38cff1692088c83b408b8f0e1d0a01bc00100e233b467b8cd30eba09446b787a505f62d8c01b8f1f198612ccc2c88fb2bb6343436c868f0d6a33fc3ce9603190204141f08321033500de67b8ce10bba00da038ccf731da06446708cc32d52178c01bc5b1151644ba000c0010fda24e401b808b00e219b463b408b8fda19b463940718062166c038833b00021fb4c4383b1127200dc3a885e30e363d7c617954b063e31d42d88ec1032901c600087ed0cda0cec00087ed310e0ec449c86e10d7e00dc7af8c7f04a2552c3c08743169e16c463e81930446416201bc00106761d441dd8321006e0ac414a83e300e21fb40189887018e03543b8859b011602b43c08c110e864fa420185f7078a02bc44b851911ce244419e90c1134262e206ad54b06fd031e13f954b196d02b6aa5840e811700c42f1859b00021fb435f83210f4e1d4403e8195253200043f69887060e3bfa03ec5190ee218549d6837a806f000401b82510e5a2d5a038d45f000100de0cc8251322a2d32000c251006e1db40008751067605fc0c0807d006201c45a78c790bc2040463a8761015a022c63e86c5075a31fc942896712ca244490d87950f32077c32c839923fe57d4753408b81160baa056c5930b3631dc3c5814f012a0472045c6590cb60682038c037006201f40c082510eda00043a8832100e22d6c2f0810116ae022c5af8613015a2d642cd85190a7e0ddcc088b60815b147c04a8b610cb602b2045c25100e200c401b800116b617840808b570642060403e841d02fe0cec31180c70a2614645ac886103ea035a038c037006206040bf80710116178408080a6811701c4190803700fa060412880010ea20cec0578ccb0d8a1d7c1d68ceb01161d9c1138cd881170cec3a88001006e09440c0807d083a00c405786c50ebe0eb4675808b00e2332c1f1829506421ea43c58be919764a1473684d112ca144c654916d12f20b3caf383cb066609940be82df1e8101c6018818100fa1074128803700021d4419d87a90ec201c405786c5075a33ac371808b08a6116422d8ca901aa33643c5814f0a3e0a3408e82f90b5e0c4a06ac6d30c2a17949428969309a32ea045c86126ea336432c846a80e335cc3b083e3064200dc018818100fa107416b817f04a21db419d87510bc201c406385130e46146404580d70aae06e40cf821b01aa21dc8a69741250a32fc5748cc0833f1d842ab812b04326194656806d2b5d035e0cf80d6811717843b082950f4612c435d97d90f7e07d466e83ad0116337a0fac6e30ec210743d4878b029e00ec04a8979066604742c985ad0b5e22d41898245197d067e3b087a908b6113c66e818d0519035e3b087a906de32b43c5814f0076025422984590666099408e82a9019616bc3718313033d031e01880370bc21db43a880c681ab1d843d48349069e0e6408c84dd1bbe125c1c584f100da1b2c27040718bc20f8c190876d0f461d4406b87cd00e2088c29883e3052a0c843a885130a3a146c0d28863112e241c79d933b079602240fa91671226245c1d083a3110203541a7882710e107d6298843b1b5656720d2c223116e21ec43c40d78c26259c49b8ea280fb05fc12880370eda01f45ae8c7b0b8a2ec203ec07d02fe00dc3b6800101ae069463c852b173d035ec5580d6834b01f401b88211cf101f60bf8251006e00044b2916d034a01f42f08c79175e10240fa41a596ba31ec6d0959080fb05fc01b800100fa069430f8c78834b01f401b89652436259c48882510eda1d4408081a5064210245a18bab052a0f8c10e8bad26e61464377836f067a19649b38bb2843b1d841288b4312ce24444b48181006e1db43a8833b0f16147c7518bb30e864f3c5da8ba70c2a1b4c59141a5806e259c4888969030205fc128876d0ea20cec3d48b4f173e31d436d830b0ec235cc1f081a50f1600ec28f831d1d4631f43a193cf18fe31c435d8f04834b05fc63a8d7307c209445a78a23006e259490d8967122225a443292e50eda1d4463b81df0b361ab49b986ef18fa1e64245821c80fb00dc4b2916d2436259c488896910ca4b940bf82510eda00043a881f50202069403e8a23169e2e7c63b8c7503be1b6c185859b0d5a4dcc3778d7318fa1e6424583e1043b088c35a866522ce0e8c8c784271a2101f68b6825100f907d67398c78834b00dc4b2916d04a21db408081a500fb564403e8b5709760c320d2c0370202259c488818102fe09443b687510f522d3c5cf8c750ec235cc01d851f07c20c747518c7d279e4564638418182fe327c01b81a50302164c0bf8c9f006e00046de85e1020214143b0859b067e40fc21d851f1ae60f841288df90eda1d444b4896725ca24448b3834b0d8a4f3c1b18c31185e1aec14a81f5057a135a0c0c17f193e00dc0008dbd0bc2040428282511bf21db43d187510676060410e839b1ebe098c4b4896712ca244490d87950cb20af477b84b3069a184c30a8723134230fc5bd95f31ea50d3614a984d07663d4c35a936713410af636c8cfc84c705fc01b81a5193d087601b817f193e1db43a88799128245340d2c82119f9) (ReplayFast.packedGroup 6 0x52344ac85150f42156c2d8859509c902be259916b12b6254c8a78736815b084c02d91a2814f1dc42cd873e80cf0004966405d8002134a01dc0010d26343a01bc00108c100760008ce28023041c0f640018002517c00880d707b900060088251003a365c67b984100022d2a00ec0ad003a0044128803716c62d1401d83fd049900ee0088251006e2d5cc208b44803b046c008c037003a004401d8bf1110a335a01dc0f7003b004406b82510f521f2c05c8037021200743b08d7307c20ff40338bf317ca2ff42f0851f052a0c3c5ed803b0f1625e40a7831d066605ac5c886e3012a10745fd8bef023a04bc2d685af0d6a0c4c1228bf8803b02bc0538cca80230174be8812500ba5f44082947b0a620944000801d01fe1dac3b7811f00221d0c615411f9d8e14c43f69133127216c207fc11f1286486cc2c80fe823f03fc97786591d8e0004be885170a62616472988f709f62b840a540ff80025f445f7401d8e9e3b1c28b8c69059a1db42f083470f9e2f4c00e816311ae250407080852ff614f4977848d01fe047c13b882913ae473a082c05d2fa2019a02ec05d015b0924033c0af006e2fd202ec05d315a019a02ed47b0492017401b8be517fa1db4094405d849202b4a3d805d020a2214092c03717f904160008ec7110a61845f7406780ba51ec0338105110a1d8a082c5310f9604940828403306d019e01b947b00ce01745fe85e1024a3b1c2a192f7073a2f82033c531015a00dc38d8e1480bb00dc5f685311a420ff402e83fd04263f7c65a405d849a32c2010c02100ba17fc03340118022309a0a5c0111e4a3062090c6130831042e2cd877111d2252464d856a821302bc2ce410181fa4c5409040d781ae02e605c98411b2d035e06b8249020202bc01b8bf50bba2fc428a859517fa1dc401b8bf117fa1d3c0578bf5098627144e48109180210dc2a34109806e1fb4c4898871c290406057803704922fd42ee80d717e216545f68b7925ee23dc5fc86c50ebe1c845fe40a7815e161c66b80a70a09035e01b80af01ae61045fa40d781ae03dec20872d0159035ec20803717de035c20180f70e262f9207bc03717de035c36c8251168a1f2c2ad80af0bf6177414a840708122f6c5c880f709e21aec78f837281ef00dc1288b4517de1ddc2ee87610ab61b2cba0896712ca239c07b86b517f257cc5fe837b17f503de01b8bef0db212cc3d28251025e0ecc5fd861318a62fe206bc7770a3246ea025c04b008e15ca06ac10b2d420b3a063c41b281902bec7680d70a4202bc3e580d5018e4e5c27840d5806e03da063c0d501ae1afc8a583e1006e031c05787cb09fa12bc128819130822fcc5fe8b452b360c3c35d8bfb17b6061424f8b9081af00dc06b80f784922fba06bd8ed015e031c2f387cb01aa0eec0828037151609245f98bf117fa482c4b388e72f5615f45fd40d5806e59ac1248be4818f06446cb868b07fa02e601b8bf6815f02bc05c8b071b2d02e667d80af815e02b466383fd31da0644be8960309e233943458d032786335a057cb07006e17dcc76988106ea2fcc5f78bed131a2fc2056c037180101c62019703029e071cc6e8071306e022c0da81d321d244ec80e83bf09963962045c62d19e101c60a781c731ba06d40e9814b028a04d492290e900e2022c3168e751939022e0a783b1038e073c0e9814508065c0c5d0981f07b604249e890db1c663acc7d282e3214101c60a784032e061d8a01bc00100e200dc0568cfe806f022c18f8071006e176c0008613015e33b405c8cd30bf2330c670877f161902e63968070815f01c42fb8036811701c40008c410116592c640408b80e2022c056c75f31c1022e128800116c633fc038808b015a2cca045c25100022d8c67f807114ee022cac880ad88063f12045c2230d6a1d6c14a83e30642226444b92e510ca21ec8b3933b231e11d41a7849104e638e2038c0011a1a00dc2ed825116c601c464083e301ee000401b85db01163414686807119020c841288b6307c602b4669875d19ee066c0b58ced0a522eda056cd0d04a22d8c3b0816b176e035c62080c7012a450c03f81311aa1022e0008d0d006e176c1288b6314e629dc30a86d305f601c464083e30116334c94295bd12d248ac6208cff015a34341288b63198617ec42380b9196102b617d825116c649dc66188471961022e0008d0d00e2320419087a3006e176c67b85310eba022c67698ed19c22a2c0ca8cc281171d740008d0d0eea01c46408321068e33da038c001077659ac67680af0b3900de045825100022d8c67b82fb00e208146768d6f015a343401b876124e235cc64083e1036a0c840b58bb701aa341406380f79882035e203973922de242206ac25100022d8c5398a770c2a1b4c9428969245633fc9b28b231961031e04a91432a82365491140af800233dc640839f031e62b4c0f8c410faa2eda056c00100e233b43d2825116c633dc07b8cc319020c843968cd330b223dc47e92952b22100caa88d050632576c670408b800200dc045872d1a19022e000808b1a0a02b4670877b006e1d841288cf700e233b46b782fb16c629cc53b86d324e235cc9888c8107c22594915832108be645c90d916d19fe2edc620937307961b14658817d08ae116caf78208815b00040458d05006e1d841288cf700e233b46b78b630676147c39692711a1a))) (q (ReplayFast.packedGroup 6 0x5d3c3b4948708dd090e2f08e5e847b090c74c823c84870ec4210827e847b0f840bc83b10772494c141817b059905b60b6827d05a90896141835a84430a2c0d38144842f0dac6ea40cf852a033a0fec6b712a907de47e895f163507ce10983870706121a0e7c32904261ebc09991b71ad2131c28f96cd0aa5058609982130a422b9cabd88a5045216e2058c0bb016204cc0b0806a838f1d2c5fe41c5a4361fec8f8899e835700345fa41a7ad3a160413f410785762dd2079c473297903ae3a6865b08d5039e3aa83010a79033e2038d4f23cd033638a9446818f5f0c55c978e80fb1f744b283e50d0e4a3c44a40638cd6069a029c28b285901467ca923904d500ae07994a306360a2413581ab07ad0086018802130b61e1439d890f0056063ca59804f838a088a015c0c70f0a243c2cb402183ee01f406387850f021e0c3b587390e761cac487841b031e617c95187e929660f641ef83b10fae1a6415693d101ce041c0e3802b05d2073c066847f014a033c028805300420dc41b68f4f1f5a09cc7818e9721323ed4808909300c639c423380eb203d00ae1d8818f03e62bc4a3a802b0902013c1128705092901de1f7807683ef1f643c181f70b62350a0fbc7850f061ce439581fd020e07dc2a941fd8f0a07f41f783b10fb21f843c0878305a2085c130825f1742381c15242178e76063ca5941fd8fc21cecc6741f795ce351a03ec18f03ee1f8439d83d900fa03fa0fbc41b0dc2031c3c287830e76528c92f818f30be0be4a5983df07620c1c07f8699055a166c07390d5038f381c1818d4706363a3203ec78103be1e1411180c707de057c3a8831f121e04240ca87a500f9031e3c287810f061dac39d872b038e30dc66f8ce10e96031c5ac81f7175a61ac1f0870b12b221ec48883ef09422fccaff879705de3b6466e41f7838e1e0c0638b5919c21d2c3c08cdf0f0a30dc39581f707c21c2c4ad8959123e5d2466e86bd06c60fbc5f941f78f06031c0e381f70e761f6cc6741f796b243a41f4985f17e5031e39d83f3018d071e3c1801c80db01b427041a78dbe1af43b29905262e5634bd794fa82e314644cf88f711ce1154a80837b1e6905660ac90030abe401a0acc159225e15a488841598abe50aa001c2070005054e7ff89a91fe9035613f90e8800b2a141224003888a00140da8171034e16c42dc849d0256071c7038133077215142a58531036615246ca96e7320a035413f87ab160e4efc370800302a6074c3ec84771b960b340ac8dfd06220b920e3c24307b5056619c82cd042e0b020a9c6e10f561fac9c7873b15e20f641668dfd0d860c441f8400384fe05c41dc8003271e09b40a983c121663f9485b8569194d054e7d690e6800709fc3d581710772074c3ec8dcb000503560b88d950b6200140da81332dce069c6c6826b2cce0f6c06a801f0d8600da001cdc91fda437c8718f5d216a056400140d58bf63552002c1b503ee03540e381cb03aa07640028e0704fe0c6c20b8036800b00140b881b3088a1b0c1ac84a7093a38ec2d8827f1dbe43a46288c4d2a262a140a940d5838e00140d987ab0836108c21086e11c0e5b9c2d8831b0a961514099812b0d861c1c3ed80d51bb6107c16041c782e206cc0ea81d9088a071c0fe841b08421b842dc8e072dce36542d8849b093a0d0cb878133059a08f41c98fad078213bc7aa951f1f0107f60b8827f1fc5071e0e581d92dbe5aa434b869f1d1a16ca0bdd70b0596529cb0f9933095207f20b0c0a303850516255817b00d1040680580718062053c899814503a6071c0e881cf05e244ec0c4901d21fa3e8c04780711f9e05843b185e11dde33b42cf8100828b44cc0a7814526723b3c82481dd03d2079c2c28165203a43f4b9e8fa32232023c244880521621c0c89e979521b608843c98a728443034cb0e926f05ae0b8c138909f2b1a41ea0e2cb97186630e438b8b4c805306441104025804a00a40e24281832200ba000c001050109b6000826c861b000418b400d80020032183c0011f310bee000900885f3000422042eb80024b3a16fc00110a10b3e0008d2a859b0004a8442bd8002303a154c00119410a3600092de84ff00043f74277800236d2132c0011a01098e0008a7a84a300046e0424980022d92122c0011965089e0008a7e84470004621421d80022ee2104c0011b6507d60008d9083e300046d841df8002341a0d4c0011b6d06860008dc6833f0004641419b800234d20cac0011989064e0008dc4830b00046874181800235020bfc0011aad05ae000840082bf00045ff41538002346a0a5c0011b5d04be0008d828253000466a40c18002361a017c0c11742057c1ef84bd097e0cdc0174125800206a418b411f8d06403208ecd3d2c1a10d474e411b800233e2084c00119dd041610981331c3606fa07fc0011a1503de198980281af0c843d0896712ca4b243fd8d648173365c70a83e50a2a1d742ad8595291a16c44ac80b901ae3c441e740d787ca52344ac895324921e8419083190eba156c63580d70ed6316c63786e501fe03dc33e86b70d621ae44988c49187a2d340a98c6081ff0f94a46895911b61d74a48843b12ba1ff44a9919524920c841e28ee90d1a2d344988c612eb63124a3b8c4e81ef100c3f585f7189e1c4463040d787ca52344ac859506421e8428a875d1e224b2205cce1507ca) (q (ReplayFast.packedGroup 6 0x2e445db8b4317621d5c1f4876d0d72214c5d4416387de073a0b0c5df038a491a06bc75701ad02163a78084800f1b3c00341538f4e0a5a0a5c30d0355051625382d2805f5dbc017412f82e60892093c0212475048e3998314804f229c0af4007804e001a090c5f9271d03ce1f280f281f71d2c28c877108aa166ca8087ff0ade1824302848b02c6642a073d6670a42084c099957b07f2155c70d84d4819b1e843fd80cd126903862ca85e50a2a1ddc0738755099a239c2b680fb128a4f848c280e12416035c333411f8cb230a2089d171045a0b1c72240f58bba14643b88397071e04dc1cc856d2a0a1ffa077cb19038103a65458d9681bb4b8cb118ca68197540c07f40c18a720b22057c0211141024635c809117fa330c0578bb6812314643a595cb0f6611cc5f740819d660c1c7818f4f09421e8438b851921ba2d3447b88fb12ba2d145b180cd0fc901ee02880e91f2901be1fa87b28077008420d9088805f01bc017818f2ed61cec48c97b101ba105c5d0803b063a01ec13f98570bf2007408d824504ca042409080fe80f70c1c93d406f80f60134017917d12325ec406e818f2ed6105c5d0803b0e8a0c7439983e100de33a43a983f5187232ec3bc884e80df0fd412383e100de02047348bee81030f840408b551e9e2612040c7791d7501be3a983e1169a30c45ed83af178a01bc61a407b809a00bc3e58be880df06944ac404d809a1b8c0c7976b0e76176c91d876280d30244686404d923245f4bd880dd031e5dac20b8ba100760fd41f0804d12a61ee2026d249123245f4bd880dd031e5dac20b8ba100760fd4017831d07c201340348f03195201bc6d68d530aca3692037d31f12b221ec488806f18be33dc5c28073183d01be3a987ff17fa26145c340698f4214649a982390f6a256403492c9040234ca034c7710efe3122026c763123245f4bd880dd031e5dac20b8ba100760fd439d831d07c2615c2fc8ce1183612843da895910f601345a68bdd08ea30f2026cbf316b201cc66e402f831e105c017403b8e761ccc20b86e3054e3f5425b86bd244e049c24c842f060900d658d8cca800300d42538001178600ec13f86f11afd00ee01a84a7178603d40bc806928820a0c4dc841107a600042379263007606dc0da8f8b009a0ec4a018036809b5c0c2ad833b306e080c1a88ad31dd63f0410f81da807742c4b818069050603540bd803b0086080c569906b056a37e201dc3b128060b3201ac0350076013474c870e809b081c01a806f00025c0c01d839902f2164c0fc8213009a1c3c0d89795094616b4a398229064e163cc828d97047e01ec0c280ff010209340f893af0295020606093af025d01ee6cb807b0e9602043b68799128624443fd84cd27fa3a02040cd0919ae234c681407b99da343466985e12521013601a803b0e1e01bc1a881b7040e00d4000817903620a1cbca82a10946163c16b807b05da0132037c03500060c0c5e185b1094637bc24d821300de06dc03d835501de2b9c10c82d700d6032c026406f9bde126c5e184a302f2381c1818a570b6201bc00180350076164c0fc835f02c2020416983430e1e084cb8d811f0246044c67b819b04ee0bd40d441138246086c1cc8113041233840d087770f9d044e089818103263c6c12841138eda1f3c0a5811303e9048e01887670c1224143fd93fd195a50f467f411f8a26368a089c0eb03e102066f785b10936058432a816d0bf607fa03dc1b718a101e6175819e80df00d4703942d000262243c2938103a637bc0378327041901be4a38e070606000c6f780ef06bd00d601d800102f209fc0d386e11afe000c6f78bc3093616c47038563094612749df836b064e1e14c3a8531068614940e981d7072e00d437d806f07f24ac455a835e80df521c8dc82d704a621341a0806f1bc23fec0a98f751ffe13ac68b406faa623cf47e18fc71ee6132472b40358a62120c109833b0dc25c3c6a699412372213403c803504763aa4a988f3d165a3dca01acea900de00d408995311bc2054c5df403585ba0c247ba80351ee501e67cb823b2a623efa01dc28b040e0512000c1790076000c6f7849b0b62381c0ec81d10396108419d836b00025aa43b3811e807700ec03d8079051d00ee0408123007605e4210841d082609fc06a81b701de3a641dc803705063e2a077c20307560a84745408183e605e41d8942d29ba5e540ec81d104260a0ca2098ed02660204b47873b0f062e74426827f07f20fbc858820f1a9240347ed80ef1e85083e7e88fb11e7e03be15b80ee83e7048c0bc878703e65e841d894dd13721314be2823083e753dc091c55b007605e4b9080532d96088429883850676131c8748e3d2042048c710403b82f208f4109803b044209fc15481d100021f6c13e94411c0e5f14099968f0103472c6ef403b847a0f840ec81d103e600ec00193a5010250b40ffc33b06d616c408f81610ecd00ee0f981d9047a084c01d838105722fa489d403b83e608f401d817904be07542129795285a09f437182fe83e707649c08939093500ee0ec86a100764e04723849a807708f401d86a904260a8c14e829f2ea20e1c0f9806b0b6100ee11e86ab0d32164c1f081d904be072c0fc803b241a5f3c12e96a903fe000c6c98b2708ba083c1b3403b880600ec0c2811b0486042201dc6a30076090c17d425faf62) (ReplayFast.packedGroup 6 0x2c8af9451012b091402f870b16a5024e122800b031e457ca28805f005e00ac36d87cb1e122fb434d94030eae2e64653407d8eae2fb2025d403194d006e65385eb1951002e638800b081202bc1228cb119562e9c3a5804b00360e6403e8ca72ba217943ff8ca912821eb48a680931cdd01f60258c71001632ac65880af0452328c6548015077e26d2025c7cb18e2002c13f803708122e9c2018e9d0192634cb06401b848a1d2c6388409174e02bc193810f194e57442f28ca90f5a024c65786d301d632b4c18869b2d562d4a00ac245195239a4651400b801631c4122804b00fa2ff4a5789650ff6001404f82448017006c0258015194e02bc3e58095194a365c13f82450eaa08a4193821322763ca41fd82f70a2644cc7638d31001634ea04ac0af048a31c4025807d002a329c3e580968037091463880af009601f400a8ca70f96006c04a8097898e04cc13f814f1c9502561228c71015e012c03e8015194e2ff4a578965012e2d1c3fd801b0f9651cc06b835904fe0264ac0931f1811006e0258015194e32946cb801b048a3294057878b042608a43f98cb10eda0ef49f9862e803709143aa8c7100fa02bc1b589d1139a2ff4601876d00364fb43a3859f29fe1404281863b1e621e62025c015194e012c1ff98ed1a59012e00a8ca7015e17842f3804b09be32a2025c0af18e2091404a8d191a262ef41148ee1162a300a00ac0150096179468a404b802a1ddc12287d112ce25ac46d88e70ffa02e465287550a2a012c6cb8d63230a504c95a8463196102e61228c7100fa005460180af0ab6091463887770fa2259404b8cab12ce24440998cb10e961ffcae880bc802b32ac1228c71002a03846524015848a3afc63886d9015e0054a928967122217bc2ad80b9026632c43a587ff017b0e6471383e107f20f1c5b4817d01cd02e61228ebf18e21b6400a85ef00fa54944b287fb12ce24445a38c0517fa01ec3778659048a01f43e5812504fe03541e3931f02fa3024b338df7058a5d8a057cc3118e203b4658405f97da37d41224051802209fc1669253005b0ec404890da80230b340c782cd29760ec4af095670022010420d80af135a08140cb805f07b206742ed81d30e6600b40e1805100064a9405c402d859a02bc0e985db040e081420d809107621b8402081b3017a112c16d85b9076a00b47dc95fd01735cdc1308293009d00b602080b9199500461669253083602bc8be818f037e004475c4025805a0092052c07b0f6902861099582813f01ec3db409987ca052a020c5f70081021e074913280ff0c3436084b9010e05ac87440418322061458386e1015e625402095c32aa210a46cb955102210106211819100822c1c6cb81850dc21eac03f81ef0132028405285d9013e1ce42e687e282232a2c170837f0b56197203fc6e1312a02bc5838d97030a1eac0f28bcf0e621ce429387e3022201fc2ac8a8b05c20dfc2d585e30cba3e7437f947880a7404cb2f8f58808306440c28b070dc24a342ea95e503a24e3c020841b02aa05dcbd094dd00a65e542888e3e82ab05541868091216905562e987390e8a062412e83611432110c214815880834a345838185032257940c485d303a2075439c96b9080616f448783e11b2e06dc0da8155059e34740208c930e32093c35b87bb23f5055680c9003225e3f247b48f9b188e0554a9085e31ac105660ac837e830b2c1cc7685b0830306f40ae97ac806b23dc4ac948d006900462fc964d002105e603d87b280a301440e140a1814202920a3d74f30b605e206bc78b0a3e01fc2d78131028e154406b943282f311a404883b104fe436a0b3c773063e2be40668942822702ec1bc812b0316070a036c0bb0d9e044c8b8845b025608b4036404387de010a0a8ce9d090a0544b0641358a1e2ab2072c5750b61035e2168b3c80bb0b34099805c81731e9465b8cc91e322fc461a8ccf0a664372048c081060e01ec05c8f031ec6035c759804d01223dfc17986e11f5a1edc4ae87fd12b2244447389f718822f6c07d881b0942036e2018d7e81af0c1c04080b91e0601ec02680910f6e254c9249855094243747a740818ec60c1c06b8f0301023d4c9108f4e810302043b180d71e060c1c7b185e11e9e487c73486b107c202444d0917d04d2036a06bc081060e01ec93b98ed1e9e128490589650ff64da47a940b9960e020678b830701ae02040c8890f1c2a0c34a468953232a3d7c05c84a130aa49ac54c8eb281030c1c03d8f0301ae013404887b712a6465470a80e51ebe12843c198550bf23acc54c98da809b1f2c183841b009a1b849518d7f1f5a0202072cf17060e385405c8f5e81af04d40728f170ec63d3c5fe830731da128462d85152416035c4b287fb22d6320411b8b62826b039478b947b0ec63d3c1838f911dc604961f0812481cb1d8c78b83071e0635dc7b893f281b73acc18385bd1e9e013c38b8b4507362d8a048c307001a0f947af407b8eae071a028d7c12d0204d2015c21d0056243c53480af30be616c2ed803116862eb40488bae805709fc06d816d031e039480e832f082611a4bba94031f2a014403d802b2c920c0c7d1904921b644cc99c8167096905b6ba7876900ee081c02840e59d6649ea06dc16d080608745db80db0e9625943fd943d174e03945a1870b22d60f840218b9082db087495198371776)))) (q (q (ReplayFast.packedGroup 6 0x4cc3c086c10dc201043d583e10d4602ecc4180b1004a017c1d38d88802f01044c98cba802b001c00b800f00820424358874d0b361dc423280151de625244a1894125ca1fec47193b10f6a15ac21d801b0a26028200ac007002e010432d80152f8a33aa00bc0410cc50056232800f000e010408486b10e9a166c3b8855b002a1e644a189410ff6238c3da856b0036144c109813315ce354200ac00f0d82001c02081090d621d3437087ab0732005447287fb0f6a0f8400d813330be005c35180a3013a5ab200dc109003619cc0a38c78802b0e6423280070082196c6758781001e166c3b8855b0f5615ac2b88513026e017c05980bb002a139c04840158082196c67587810d821b843d58421072a09545338391055e048a003c5dd002a001c9fe895b12b2257497288e712221ff431980fa800f003c00a84550cb217743a59361000a4d9c28c859b0ee229940038c3d02ce2fe4c2f8c7d064603344728905128603ea003c00f002a115432c85dd0e964d8400293670b361dc42ad86e10f560dac210873f311225744a594bd00de1ffc1f08147000e0e6465f80af002e026200ac5190bba166c2ad800f006a1e140ca801504ca1d9401781df0b4e30a4ac78004805f19ac57493c72dc9005601a819509661b84c45855b08421e1428c85dd0f4a166c3b8800f00821eac309874d1326077c085802f243624d400a85cb063a00140be80f504ae095410e8d5b049202ec003807d1c5e01ac17381490256045a01ac59b006a077c024826513260652024c03503be14642ee859b001e01240029367023e0652024c03503be169c0ca40358ab6003c3c0803504ca1d943358ae908a64f2422c8478806b1e0411185190f4a1dc4309874d005e24d44d3832302be617c0cf402f8b361dc447289432a021e5423286592dc900ae37098730039003e00781290dc200bcc3a85db001e00acc3982cf0f0a01040848195003a03fcc2c832511ee64b40ef402f801e1b84017988505bd00be015800f0b620b3c01782de8057046c007cd97005601240078041028e29a4c2f8ce100f600443db895324924374676402b8092003c02081470dc21d2c0158ec714d2617c09385b10bb64d5c00286c1002252f401a895312ba236c92487fd2632181427d802f2eea1aac26c843b12de3362017d85f00820134025401187c20042015c041001e012466585df0082332c0a3802f00561c5c5ab4049996e330c00780411d8e0124534985f009a16c4025c3b121a50126763874b0082051c20a867b065e176c65d8b5528464dfc35c9461000a241455b89590d8218140be88db09f60f7c3559423010a5e4c002400f801e330c00780411976003c65b800f18e60b840cc8a3f14863b1c3a586e130e661d465c85db0ee201549b1939d26fe2b64024400f801e010437098730c52003c370987330aa17e42ef804b173e1c5c05c80b518ea222c63e40b98762024486b40b5816a2d3a025c4b3001e1b846bf840330e602e43a5804b06460664155827b16ae1b7414d881b1c2a013c66780b583921132027c7a10169012e2ef800f0dc235fc201987330aa01041558c35009e206c44594231c2a012c61e40b9801e01043708c811afe61cc67685df008233b420182ab0536206c38b8cd311462ff45b1942319fe012e0e48004801f012c6408041009638146708cd301721d5486e88f711b614642ca853b0d4e23ec4ae88f9119612cc9aa8711291a4ff48c8873d0cee0f9427c94e50a02199c422800f116102e60208cec809702f43a580410f4202e45459357000a1b0402584b31e32572c2e180c70cf21ac435c88f7063a5ccc064404b84260cec6658cd9053233a40e48721009600d2063c74b266a572c47b88fb24921ac435c88db11ce24444ae89030f6e0f8406480fb018e291a064ccdd03922d6205ec74b008202e405780bd0ee2166c04c94bd006a254c473891124921e6486e809119965eac2be8cea817b02e405780bd013252f44a992491e324cd205ec04119b102e637080410bb6177c2f19875058502be0208c7902e231da053c0f70469025e34a869d0e0d0256371811d083a541c7084093826204ac0d9807d0126004485a409386b20de203ec50d0669017e9e38e2f0a1a136a025c6a30211010e1588036803708ac0844015803a4dcc084400b895e12c40bf4005848a328c0058041195232ac2ef86e1002a2fb4658801b028e31c4002832101e607dc65392951afe100cc2a896d174d006e6548cab0bbe00545f6875700162d4c34d87170e222e9cc2a8ca6802b002c00a8ca730aa17ccc2f8c7119522e9c14d86e130e635fc658861d1862100c3a5832304f62d4c1338cad0c261ac49fe895b1032328a00ac015001632ac0208ca90bba617c6388cb108aa010c32c8323014e25749fe801a8087002c0208ca90a3232ac22a87710cb2080442f801ba8c232b4a2c8b528017002c65a40158e9632c2005c043002a006c4b287fb0016091411b804a80870054119800a802b002c00a974f00850056005814700be0052021c01b12ca1fec005802f0f9609fc03e804302d901f6122804b80f6025200dc00b0036104c201802f00563b8491a8c488037002c0c7802f0f96012c0498f090bb6500c92e801a809701f4025800b005e62ac015404b80161de43bb804b186101f6122800b031e51444b287fb00fa) (q (ReplayFast.packedGroup 6 0xdfc87e800700ce2b4c958824119fa032c2b280048017020c1864009800e09fc7c7400780620024534800930aa00340cf8013000a065402081090bbe0024003800f043a1b7414d800b0876004435d86b304920994133876509d200ac2fc822300c60ec404881df1bd2421a008c4fd0f4a4e240d188c10e461142005c00d033e087414d81950dba004c00284fd008204242ef87a501fe002400380110bf2002c77881a28023087400786af0d761acc124826504ce1d949bb8ae902be19640ef802b04460a34142400b801a067c10e829b032a1b74009800509fa010408485df0f4a002c07f8263044e001c8ee802b04460a34191801104ca184c3a6843f1fee2e944c48c910866034447d87fd110e252448692e30c16038c93781070cca4692008c00f0d7a1d949bb8ae90cb2054c0ef400d80260104002800f0f421adc0068ced197650f4257895b11864e2421d801118f200545d786dd0536013cbf08ce919d61d945744015b0aa0022008ca69001100360048a690026001400b8cc3287a254c8ca874b002a004465f86b7001e002428f87830dc21eac6398d7f30aa61cc2018ba918665d0c441832312560bcc0068cc104f605f41f0821302660f0c195832d28e62d5410a8a410d86053404d8023289a06ec6cf80c2802f004c002801511861adc00780090a3e1b842ef84fd2712463421d80a9002e1d2ca1e93d702c2572c4a985930b4603643939249289a4b8c013817d03f603042fc9873108a0ec404892bf0e5e014a00bc009002e29a46404017802600540088cff0c26001435b8009131261545db40158026001447c895b287a330c9c8899e8023003c004876509d21af431180132956001435b87a10a3e1e0c29888c31196004466185df09fa4e248c6843b15d220ac68282110c2a1b5427a808d09ee11f406888b3102202ac158984d2ee20f446404011801e00243b284e90026001435b851f287a254c924801109fa4f5c0b085a10b260052008c013000a50f44ac874b001e00243b284e9063a147c3c186e1002e30cc008826707a22d5463980db04f5004600787650d7a2fbc1b1801107ca051c63940178242002200ac00f0eca1af431186b70a62180c2ff970530124d44971843b0a3651349bb882b0892096445982b12fed00260098041000a001c0078531003a293c5298cd9197233843d086b72956177c27e874b287a0714ae5915d02c24d7c4ad895912a6246c4a185130e4e147428d85930b32168c97288c310f64924b7d918d01ba10ec044944d0012337422486bd0eca4ddc57488af0cb2337c3f897dd0daa082c324400997e6036400e8ce10e96294c52780090e6a1e5cb3086651abd00265298a4f003a00249374013800e003c020801500da051c00f801719b232e466e8c770c261ac49fe895b13122eb42118012802f007c00a8147001e01b43708041002e01ecc2a8d7f0bf261cc20183b10122006c010802519d22fd45d78c390d620062012c7b721ae254c2ef91951caa2fba010c02118f1006e00d8099004331cc2ef90d6803f005405d8147001e01b4003801d04ca005cc2a819f02be0c8400380ff001e087401583b10122088c146877d03be0afc44b82bd127e05f41f081c10126070a00bc00f02660fe400b8d9f02250056007800700821eac00a81090492065400e87a509661e0c010826530aa08746ad8899003e084c0b18133098e0f0c0cf8ddf04460af41b28b7d261605f4030401f8082042425987a50492356c43e801d01fe00440af80730242088a00bc00f0a3e1e0c3d583c3286a0d9409a805a802b001c02080150e96005c66c8cbb0c3201040108ce916b61ae414886dd003e617c5fa801b014a5d844ca895b188a12b4432843b1e7602a4b3e401f80822d6c35c8a59001e14c43d58c790d461ed44a9813b232a2fd498584c71871005e00a874b000e1b8400b8cb916aa51844a99195003e2ea40128c7307ce4c2cc398c32804b005c0038a691971007e00398551971005e00a874b001e001c29885df0966007c5298b590d721c5ca3081c52b962eb44a989430a261c7492493cf0b8e33740be801718ee04ec79b8bf319be0634056401f803e61540108b5f09662d0c36e804f14d20c2a010c00f0a3e1d949b391711c8a13a40998258803f177c00a874b0dc21ae438b95cb0e4e62146bf9855080609ec5cf40178d821b8403a94b2802b001c0208ce119da330c5b185df008233b4c2a8717176d001e0078041000e03fc6768015000a005c00f8cc321ba23ec4ae93fd19fe01b413c80cb013d007e003804119da03fc0a3985f16c601ec35c87111985005e01d8015000a001c07f804119da1464640801716c6032c35c95991985005e0208ced0a3203fc007806d198633fc86e86130ea61ac447c88f713120f3c5db89471881005600380ff008233b49b988fb12ba00549fe8cfe802b001c0208ced26e623ec4ae80ff0d6e003c35e87b902f20f840998267019600841e88065027a045411780c5003d001e0038015002e001401286590b361dc40078041021233a477995f3129233acbf58cba804b003c020936719d1005e0038041002e042200ac0070082042400a8005002f159465d4015800e010408486b10e9a166c3b8855b002e33ac00a86591de6250c3fd87b5004a006a00ac0070082166c00b8ceb002a51e2012d85f001e) (ReplayFast.packedGroup 5 0x11c109835d06ae0d4c794901d20f6436c17b837d020609bc899911909124de2002c007000600042ed827f031e06440f181e1035e06b42fd80d51b16156c87e82170025000e003827f000607748054003800e000c13f900b000e000413f803103ce07a4b9e8009000a00440de81c1267205a403885fb05020054899816521fa3e8c7b790db151600cc4f081332162166401b8703326e0b146e44015838206f401490211d965d8c0864013800e022c0338ad31aee1d8c95893f300b90046003827f00024122002c00704fe00040f381e9001200140dc8fce800b001c13f80710089000e003827f000600140f38fa28007000c0ee8005800e09fc8054003800e02fc08c800104fe000c0f680050012004403885fa8023001c018827f26722df42a898b5017e07b4140801102861412008c00705021eb4018827f267203c405f80110e061bb437b98d3056603e404d807f0176096c2384011800e0a043d6803104fe4ce45be8551316a02fc00791210e8a004485894f9255e43f427982dd179900460ae86f30dfa184401b8d990719003e25f84b903025d8a004c00703da15ec444816f0bf63654b528d8d1609001608c80010379000e003827f03d2402a000c00703ae076413f80030bf600047d190fd000e09fc0e9900b000e09fc0e6855b203a023c081800f01aa06dc0029133007e20c495f883d03060eec7e78f6f1c560344055833b008500162ad81d303ae08142bb8fcf0fce129c6a44001800e000c2fd855b04fe075c0e981cd03b206d40d980d5000a0024000901d000e06d406a827f2016003e003808f102e040c41f88411066207cc1a814100b259e4205806880033de47bb8f9f101e205c000883f1f1220cc13a4009800e03542ad827f001e3de47bb880f0011003e00380d504fe40742c9855b011e0404004c81702b620fc4199834800b001c13f90fc8007001c0e981cd03ae07642ed827f0b7a63b4002836b001e002480b8ff3159a040c41f88332cd204e47e0815b000643e2007c00706d663b413f8031001e004409980031a850046c768205040e26f470d80070b6209fc043400f800e0a042de820503f209fc0188037061a0ac40a880d500f200f40db8fa3001e04b486d83b924fa11bc1419902801f003c7d48f3f1f4e040c008400f801e3f4c7a180fd00230344a8e400faa625024006c90b2039001600381d9050209fc002803701020ec40a88ad3217d0016c7681d90502074c0e681d703f2176c0068007067616f401883e1007a039c2d8800f00ce2b4c120800501d207f2007c00704fe002480b8ff321f23f04047815b1ae1003600398ed050209fc01880d5020a))) (q (ReplayFast.packedGroup 4 0x5c6c86d8fb31f26510c894400b800e0354005814700a1002e00380d5001617ec2ad8003026e000413f8037017602dcb06892101de1094b26836b1b363752009c00d0012005400b81330a8a004c6f74017800e003400a8009037200041e680e5002715e4009401582ea5c8409996ca8027001c09781750372035413f8013094e10442dd817b02660142009c0970e1e3a642c69794801b001c00481b901aa0014001800104fe00c499c804516fa03c42ad800d02e604bc159801301be034c8588fa3050e5e54174964d071a0252009c157008e004c80d910720ea44dc081803904e212449bc401382ae011c80e910920f644f4728848f00ae20d2006c00d1f46034c6eb901c801b055c0f5964d05ae04dc80e90fd05b2040c1df83ec8013001c0028003026e000413f81c1001200347d181eb203a3dbc16c8ae4801b0d5c81083b11d960034a7c9774801b0d5c810812f1d963e2c01b4009800e00140018137000209fc05f81ed0012104c03b802c8013001c0028001000604dc05f81ed04fe00242ad85fb0b7a407400388c7159a109442082d7103e2472004c007000a000c0ab827f001216f40064009800e09fc00180051ede000409b80bf03da07042fd800701a6055c13f8009006e0ac412597df05ae2044212883306d604fa004c03302ae) (q (ReplayFast.packedGroup 3 0x156c0028003000209fc01893391f9e54b4715893d316a0cec4188b7d005a4afc0de940303c200dc6c58fa305625f7c7b74009800e00440028003000209fc01885bd032217d40de80090b624ce45be98b51516001c0df83e120363f2c081973f2a5a54c4411836b107600b40c383f9061e31545bf80cf1a8900260c8852124ee2c1425f84bd001e06042528e8b32ae3ac2002c007000209fc8248007000609fc00481b9001a05d400980051b2a5c84255855b0266436c003808106d6494c6ea803701be0d648584005800e004c0068175081a00240dc80050006055c023827f0016084c09999050b76120c74584a7028a) (ReplayFast.packedGroup 2 0x38001000e000cc768be88007001c45f400184fe44ec003800304fe001400485fb0002002c2d685af1a923f3a005c007001217ec00085790ab600440028003026e09fca208fcf1c5624f419d8837274621d486d82fd068a020406a907b014e0ac416297652161000600380090bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38549 : (runProg 6 (evenMask 217) (s38549,get4 s38549 0) p38549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7282 u64 64),(R u1 Z4 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4328 u103 103),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1548 u96 96),(R (R Z5351 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2463,(R (R Z6086 u46 46) u110 110),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z173 68),Z3570,Z7580,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4464 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1817 u103 103),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2726 53),Z6390,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3756,(R Z7807 u64 64),(R u1 Z396 1)⟩,⟨Z1179,(R Z4640 u124 124),Z1179,Z1179⟩,⟨Z2035,(R (R Z5641 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u120 Z2903 120),(R Z6649 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,⟨Z1368,(R Z5162 u124 124),Z1368,Z1368⟩,⟨Z2226,(R Z5776 u124 124),Z2226,Z2226⟩,⟨(R u121 Z3036 121),Z6982,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7422 u64 64),(R u65 Z27 65)⟩,⟨Z879,(R (R Z4370 u32 32) u96 96),Z879,Z879⟩,⟨(R u79 Z1598 79),(R Z5397 u112 112),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6168 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3603,(R Z7631 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z4506,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z5575,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6450,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3797,Z7834,(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z4684 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5665 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2925 57),(R (R Z6690 u46 46) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4190,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1409,(R Z5224 u103 103),Z1409,Z1409⟩,⟨Z2259,(R Z5814 u124 124),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7031 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3446,(R (R Z7479 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,(R (R (R Z4426 u32 32) u96 96) u103 103),Z926,Z926⟩,⟨Z1726,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1726,Z1726⟩,⟨Z2613,Z6242,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3671,Z7707,Z291⟩,⟨Z1101,(R Z4550 u103 103),Z1101,Z1101⟩,⟨(R Z1919 u103 103),(R (R (R Z5603 u32 32) u96 96) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6515,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z519 u15 15),Z3858,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1299,Z4732,Z1299,Z1299⟩,⟨(R Z2161 u46 46),Z5707,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z6760 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4258,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1453,(R Z5259 u103 103),Z1453,Z1453⟩,⟨Z2310,Z5862,Z2310,Z2310⟩,⟨(R Z3205 u110 110),(R Z7144 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3527,Z7526,(R u4 Z156 4)⟩,⟨Z969,(R (R (R Z4443 u32 32) u96 96) u112 112),Z969,Z969⟩,⟨Z1762,(R Z5485 u124 124),Z1762,Z1762⟩,⟨Z2675,Z6326,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z352 4),Z3715,Z7745,(R u4 Z352 4)⟩,⟨Z1143,(R Z4594 u112 112),Z1143,Z1143⟩,⟨(R Z1975 u110 110),(R (R (R Z5622 u32 32) u96 96) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6581,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3880,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,(R (R Z5122 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2195,(R (R Z5744 u103 103) u124 124),Z2195,Z2195⟩,⟨(R u121 Z2978 121),(R (R Z6852 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4280,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨Z2404,Z6010,Z2404,Z2404⟩,⟨Z3256,(R Z7226 u64 64),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R (R Z7288 u46 46) u110 110),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5357,Z1568,Z1568⟩,⟨(R (R Z2477 u46 46) u64 64),Z6110,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3581,Z7586,(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R (R Z4468 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R Z5534 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6406,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3762,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u65 Z418 65)⟩,⟨Z1183,(R Z4651 u112 112),Z1183,Z1183⟩,⟨(R Z2055 u56 56),(R (R Z5646 u32 32) u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2907 120),Z6662,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4142,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1375,Z5171,Z1375,Z1375⟩,⟨Z2237,Z5782,Z2237,Z2237⟩,⟨(R u121 Z3040 121),(R Z6991 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7438,(R u65 Z31 65)⟩,⟨Z888,(R Z4378 u103 103),Z888,Z888⟩,⟨(R u1 Z1668 1),(R Z5409 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2574,Z6182,Z2574,Z2574⟩⟩,⟨⟨Z228,Z3620,Z7675,Z228⟩,⟨(R u117 Z1065 117),(R Z4518 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6474,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3803,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z4692,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z5670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4202 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z5236 u32 32) u96 96) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,(R Z5822 u112 112),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3472,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z4430 u32 32) u96 96),Z940,Z940⟩,⟨Z1736,(R Z5451 u124 124),Z1736,Z1736⟩,⟨Z2635,Z6270,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z315 79),Z3683,(R Z7717 u64 64),(R u79 Z315 79)⟩,⟨Z1116,Z4560,Z1116,Z1116⟩,⟨Z1937,(R (R Z5608 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z6522,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3862,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1310,(R Z5077 u103 103),Z1310,Z1310⟩,⟨Z2177,(R Z5719 u103 103),Z2177,Z2177⟩,⟨Z2946,(R Z6792 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4263 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1471,Z5268,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z5954,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3209 u110 110),(R (R Z7163 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3538,(R (R Z7535 u46 46) u110 110),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R (R Z4447 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,Z5494,Z1771,Z1771⟩,⟨(R Z2692 u56 56),Z6342,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3721,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 Z366 68)⟩,⟨Z1158,Z4602,Z1158,Z1158⟩,⟨Z1983,(R (R Z5626 u32 32) u96 96),Z1983,Z1983⟩,⟨(R u117 Z2847 117),(R Z6597 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5130,Z1340,Z1340⟩,⟨Z2207,Z5755,Z2207,Z2207⟩,⟨(R u121 Z2982 121),(R (R Z6874 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4294,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1518,(R Z5333 u112 112),Z1518,Z1518⟩,⟨Z2412,Z6030,Z2412,Z2412⟩,⟨Z3261,(R (R Z7244 u46 46) u110 110),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7329,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4348,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,(R Z5371 u103 103),Z1590,Z1590⟩,⟨Z2507,Z6130,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z187 1),Z3587,(R Z7604 u64 64),(R u1 Z187 1)⟩,⟨(R u53 Z1027 53),Z4478,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5544 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6426,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3778,(R (R Z7823 u46 46) u110 110),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R Z4666 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5654 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u120 Z2911 120),(R (R Z6673 u46 46) u110 110),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4154,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1390,(R (R Z5195 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2241,Z5794,Z2241,Z2241⟩,⟨Z3061,Z7017,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z35,Z3424,Z7455,Z35⟩,⟨Z905,Z4386,Z905,Z905⟩,⟨(R u65 Z1694 65),(R (R Z5431 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2584,Z6210,Z2584,Z2584⟩⟩,⟨⟨(R u78 Z262 78),Z3633,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z262 78)⟩,⟨Z1076,(R (R Z4526 u103 103) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3830,(R (R Z7844 u46 46) u110 110),(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),Z4704,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5684 u124 124),Z2136,Z2136⟩,⟨(R u121 Z2933 121),(R Z6710 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4220,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5830,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3158,(R Z7094 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,Z7504,(R u68 (R u65 Z117 65) 68)⟩,⟨Z952,(R (R Z4434 u32 32) u96 96),Z952,Z952⟩,⟨Z1744,(R Z5466 u112 112),Z1744,Z1744⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z335 4),Z3691,(R Z7722 u64 64),(R u4 Z335 4)⟩,⟨Z1126,Z4572,Z1126,Z1126⟩,⟨(R Z1949 u46 46),(R (R Z5612 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,Z6542,Z2806,Z2806⟩⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,⟨Z1315,(R Z5104 u103 103),Z1315,Z1315⟩,⟨(R Z2184 u110 110),(R Z5724 u103 103),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2950 57),(R Z6817 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4267,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1476,(R Z5282 u124 124),Z1476,Z1476⟩,⟨(R Z2342 u110 110),Z5970,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7171 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,(R Z7551 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R (R Z4452 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R (R Z5509 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u120 Z2704 120),Z6358,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3729,Z7782,(R u68 Z373 68)⟩,⟨Z1164,Z4614,Z1164,Z1164⟩,⟨Z1990,(R (R Z5631 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u120 Z2893 120),Z6617,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3914,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,(R (R Z5141 u103 103) u112 112),Z1346,Z1346⟩,⟨Z2214,Z5760,Z2214,Z2214⟩,⟨(R u57 Z3002 57),(R Z6883 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4310,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1533,(R (R Z5342 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2426 u15 15),Z6046,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3317,(R (R Z7261 u46 46) u110 110),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R (R Z7388 u46 46) u110 110),(R u65 Z23 65)⟩,⟨Z859,Z4362,Z859,Z859⟩,⟨Z1594,Z5381,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6154 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3594,Z7624,(R u65 Z207 65)⟩,⟨(R u53 Z1036 53),Z4494,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),Z5557,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6438,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z3784,(R (R (R Z7829 u46 46) u64 64) u110 110),Z440⟩,⟨(R u120 Z1224 120),(R Z4672 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2095 57),(R (R Z5660 u103 103) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4170,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1394,(R Z5211 u103 103),Z1394,Z1394⟩,⟨Z2247,(R Z5801 u112 112),Z2247,Z2247⟩,⟨(R Z3075 u64 64),(R Z7026 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3430,(R (R Z7464 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,Z4420,Z914,Z914⟩,⟨Z1706,(R (R Z5435 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2608,Z6226,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z269 78),Z3642,(R Z7696 u64 64),(R u78 Z269 78)⟩,⟨Z1090,(R Z4534 u103 103),Z1090,Z1090⟩,⟨(R u117 Z1905 117),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),Z6506,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3839,(R (R Z7849 u46 46) u110 110),(R Z514 u15 15)⟩,⟨Z1282,(R Z4727 u124 124),Z1282,Z1282⟩,⟨Z2151,(R Z5695 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z6730 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4242 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5245 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5846 u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7124 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3500,Z7517,(R u4 Z152 4)⟩,⟨Z964,(R (R Z4439 u32 32) u96 96),Z964,Z964⟩,⟨Z1752,Z5476,Z1752,Z1752⟩,⟨Z2666,Z6310,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3708,(R (R Z7728 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1134,Z4586,Z1134,Z1134⟩,⟨(R Z1971 u110 110),(R (R Z5617 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2820 53),Z6558,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3876,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1327,(R (R Z5118 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2188 u110 110),(R Z5731 u103 103),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2954 57),Z6836,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4272 u103 103),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1496,(R Z5296 u112 112),Z1496,Z1496⟩,⟨Z2347,Z5990,Z2347,Z2347⟩,⟨Z3243,(R (R Z7211 u46 46) u110 110),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3564,(R (R Z7562 u46 46) u110 110),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1813 u103 103),(R (R Z5513 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3738,(R Z7790 u64 64),Z387⟩,⟨Z1174,(R Z4622 u112 112),Z1174,Z1174⟩,⟨Z2003,(R (R (R Z5636 u32 32) u96 96) u112 112),Z2003,Z2003⟩,⟨(R u120 Z2899 120),Z6634,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4122,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,Z5148,Z1358,Z1358⟩,⟨Z2221,(R Z5769 u112 112),Z2221,Z2221⟩,⟨(R u57 Z3012 57),(R Z6931 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,(R (R Z4318 u32 32) u96 96),Z758,Z758⟩,⟨(R u78 Z1543 78),(R (R Z5346 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u79 Z2446 79),Z6066,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3325,Z7273,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R Z7283 u46 46) u110 110),(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4329,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1553,(R Z5352 u103 103),Z1553,Z1553⟩,⟨Z2472,Z6094,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z174 68),Z3574,Z7582,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R (R Z4465 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5519 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2727 53),Z6394,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3758,(R (R Z7808 u46 46) u110 110),(R u1 Z398 1)⟩,⟨Z1180,Z4644,Z1180,Z1180⟩,⟨Z2039,(R (R Z5642 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u120 Z2904 120),(R Z6652 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4137 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1372,Z5163,Z1372,Z1372⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R u121 Z3037 121),Z6985,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7428,(R u65 Z28 65)⟩,⟨Z882,(R (R Z4371 u32 32) u96 96),Z882,Z882⟩,⟨(R u79 Z1599 79),(R Z5401 u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2560,Z6170,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z218 65),Z3606,Z7649,(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z4510,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6458,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z464,Z3799,(R Z7836 u64 64),Z464⟩,⟨(R u57 Z1248 57),Z4686,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5666,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),(R (R Z6694 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4192,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1410,Z5227,Z1410,Z1410⟩,⟨Z2261,(R Z5815 u124 124),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3469,(R Z7482 u64 64),Z88⟩,⟨Z928,(R (R (R Z4427 u32 32) u96 96) u103 103),Z928,Z928⟩,⟨Z1729,(R (R Z5441 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2621,Z6250,Z2621,Z2621⟩⟩,⟨⟨(R Z302 u15 15),Z3675,(R (R Z7708 u46 46) u110 110),(R Z302 u15 15)⟩,⟨Z1102,(R Z4552 u103 103),Z1102,Z1102⟩,⟨Z1924,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6517 u46 46) u110 110),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u79 Z525 79),Z3859,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1300,(R (R Z5060 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2162 u46 46),(R Z5708 u103 103),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6763 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4260,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1459,(R Z5260 u103 103),Z1459,Z1459⟩,⟨(R Z2316 u46 46),(R Z5866 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3206,(R (R Z7148 u46 46) u110 110),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,(R (R Z7527 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z970,(R (R (R Z4444 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨Z1763,Z5487,Z1763,Z1763⟩,⟨Z2680,Z6330,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z353 4),Z3716,(R (R Z7755 u46 46) u110 110),(R u4 Z353 4)⟩,⟨Z1146,(R Z4596 u112 112),Z1146,Z1146⟩,⟨(R Z1976 u110 110),(R (R Z5623 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6582,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z3881,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1337,Z1337⟩,⟨Z2196,(R Z5746 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2979 121),Z6864,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4282,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1505,Z5326,Z1505,Z1505⟩,⟨Z2406,(R (R Z6014 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3258,(R (R Z7234 u46 46) u110 110),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4340,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1571,Z5362,Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z6114,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3583,(R Z7587 u64 64),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R Z4470 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z5536 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3763,(R Z7817 u64 64),(R u65 Z421 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4652 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2056 u56 56),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2908 120),Z6666,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4146 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1378,(R Z5176 u112 112),Z1378,Z1378⟩,⟨Z2238,(R Z5786 u124 124),Z2238,Z2238⟩,⟨(R u121 Z3041 121),Z7004,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7439,(R u65 Z32 65)⟩,⟨Z895,(R Z4379 u103 103),Z895,Z895⟩,⟨Z1680,Z5411,Z1680,Z1680⟩,⟨Z2576,Z6186,Z2576,Z2576⟩⟩,⟨⟨(R Z249 u14 14),Z3621,(R Z7677 u64 64),(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),(R Z4520 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z6478 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3806,(R Z7841 u64 64),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),(R Z4700 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z5677 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6702,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4204 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1422,(R (R Z5237 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2268,Z5823,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7083,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3473,Z7490,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R (R Z4431 u32 32) u96 96),Z941,Z941⟩,⟨Z1739,(R Z5456 u103 103),Z1739,Z1739⟩,⟨Z2639,Z6274,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z321 79),Z3684,Z7718,(R u79 Z321 79)⟩,⟨Z1123,(R Z4562 u112 112),Z1123,Z1123⟩,⟨Z1940,(R (R Z5609 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u117 Z2787 117),Z6526,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3863,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1311,(R Z5081 u112 112),Z1311,Z1311⟩,⟨Z2178,(R Z5720 u103 103),Z2178,Z2178⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4264 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1472,(R Z5274 u124 124),Z1472,Z1472⟩,⟨Z2321,Z5958,Z2321,Z2321⟩,⟨Z3211,(R Z7166 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,(R Z7538 u64 64),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R (R Z4448 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1777,(R Z5500 u124 124),Z1777,Z1777⟩,⟨(R u120 Z2693 120),(R Z6346 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3722,Z7766,(R u68 Z367 68)⟩,⟨Z1160,Z4604,Z1160,Z1160⟩,⟨Z1984,(R (R Z5627 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u120 Z2890 120),(R Z6600 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1341,(R Z5131 u112 112),Z1341,Z1341⟩,⟨Z2210,Z5756,Z2210,Z2210⟩,⟨Z2999,(R Z6877 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z751 79),Z4296,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5339,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2413,Z6034,Z2413,Z2413⟩,⟨Z3263,(R Z7247 u64 64),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z7350,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1591 79),(R Z5372 u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3589,Z7615,(R u1 Z193 1)⟩,⟨(R u53 Z1030 53),Z4484,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1836 4),(R Z5548 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6430,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3780,Z7824,(R u65 Z428 65)⟩,⟨(R u120 Z1215 120),(R Z4668 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2083,(R Z5655 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z6674 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4156,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,(R Z5201 u112 112),Z1391,Z1391⟩,⟨Z2242,Z5795,Z2242,Z2242⟩,⟨Z3072,(R (R Z7018 u46 46) u110 110),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3425,Z7456,(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,Z4390,Z908,Z908⟩,⟨(R u65 Z1698 65),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6214,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z263 78),Z3635,Z7690,(R u78 Z263 78)⟩,⟨Z1081,(R (R Z4528 u103 103) u112 112),Z1081,Z1081⟩,⟨(R u53 Z1885 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6497,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3833,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u78 Z485 78)⟩,⟨(R u121 Z1277 121),Z4706,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2138,(R Z5687 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2934 121),(R Z6712 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4222,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5241 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2290 u112 112),(R Z5835 u124 124),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7096,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z7509,(R u68 (R u65 Z118 65) 68)⟩,⟨Z954,(R (R Z4435 u32 32) u96 96),Z954,Z954⟩,⟨Z1746,Z5468,Z1746,Z1746⟩,⟨Z2662,Z6298,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z339 4),Z3692,(R (R Z7723 u46 46) u110 110),(R u4 Z339 4)⟩,⟨Z1127,(R Z4578 u124 124),Z1127,Z1127⟩,⟨Z1954,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6546,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z546,Z3873,Z546,Z546⟩,⟨Z1320,(R (R Z5115 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2185 u110 110),(R Z5726 u103 103),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2951 57),Z6826,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4268,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1484,Z5283,Z1484,Z1484⟩,⟨(R Z2344 u110 110),Z5974,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7187 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3548,(R Z7556 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1790,Z1790⟩,⟨(R u120 Z2705 120),Z6362,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3733,Z7784,(R u68 Z377 68)⟩,⟨Z1166,Z4616,Z1166,Z1166⟩,⟨Z1995,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1995,Z1995⟩,⟨(R u120 Z2895 120),Z6622,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3922 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,(R Z5142 u103 103),Z1347,Z1347⟩,⟨Z2215,(R Z5761 u112 112),Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R (R Z6897 u46 46) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4312,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u78 Z1534 78),(R (R Z5343 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2439,Z6050,Z2439,Z2439⟩,⟨Z3319,(R Z7264 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R Z7391 u64 64),(R u65 Z24 65)⟩,⟨Z864,Z4364,Z864,Z864⟩,⟨(R u79 Z1595 79),(R Z5387 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6158,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R Z7626 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),Z4496,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5564,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6442,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z450,Z3786,(R Z7831 u64 64),Z450⟩,⟨(R Z1229 u96 96),Z4674,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2100 57),(R Z5661 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R Z6685 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4172,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,Z5214,Z1398,Z1398⟩,⟨Z2248,Z5802,Z2248,Z2248⟩,⟨Z3076,(R (R Z7027 u46 46) u110 110),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3441,(R Z7473 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,(R (R Z4422 u32 32) u96 96),Z915,Z915⟩,⟨Z1712,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1712,Z1712⟩,⟨Z2609,(R Z6230 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u78 Z274 78),Z3645,Z7699,(R u78 Z274 78)⟩,⟨Z1093,(R (R Z4542 u103 103) u124 124),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3840,(R (R (R Z7850 u46 46) u64 64) u110 110),(R Z515 u15 15)⟩,⟨Z1288,Z4729,Z1288,Z1288⟩,⟨(R Z2157 u46 46),(R Z5699 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z6734,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4248,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1447,(R (R Z5246 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5851 u112 112) u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3183 u46 46),(R Z7127 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3501,(R (R Z7518 u46 46) u110 110),(R u4 Z153 4)⟩,⟨Z966,(R (R Z4440 u32 32) u96 96),Z966,Z966⟩,⟨Z1755,(R Z5478 u124 124),Z1755,Z1755⟩,⟨Z2668,Z6314,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3710,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u4 Z346 4)⟩,⟨Z1135,Z4588,Z1135,Z1135⟩,⟨(R Z1972 u110 110),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2821 53),Z6562,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3877,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,(R (R Z5119 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2189,(R (R Z5736 u103 103) u112 112),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z6838 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4274,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1497,(R (R Z5314 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3244,(R Z7214 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3566,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R Z4461 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1814 u103 103),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2723 53),Z6378,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R (R Z7791 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1176,(R Z4624 u112 112),Z1176,Z1176⟩,⟨Z2030,(R (R (R Z5637 u32 32) u96 96) u112 112),Z2030,Z2030⟩,⟨(R u120 Z2900 120),(R (R Z6638 u46 46) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z592 68),Z4124,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,Z5151,Z1363,Z1363⟩,⟨Z2222,(R Z5772 u112 112),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z6945 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4320 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1544,(R (R Z5347 u32 32) u96 96),Z1544,Z1544⟩,⟨(R (R Z2448 u103 103) u112 112),Z6074,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3331,(R (R Z7274 u46 46) u110 110),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R Z7286 u64 64),(R u1 Z11 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4330,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1564,Z5355,Z1564,Z1564⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6098 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z175,Z3575,(R (R Z7584 u46 46) u110 110),Z175⟩,⟨(R u68 Z1012 68),(R (R Z4466 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5520 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6398 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3759,Z7810,(R u1 Z405 1)⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨Z2052,(R (R (R Z5644 u32 32) u96 96) u124 124),Z2052,Z2052⟩,⟨(R u120 Z2905 120),Z6654,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4138 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1373,(R Z5165 u112 112),Z1373,Z1373⟩,⟨Z2233,(R Z5780 u124 124),Z2233,Z2233⟩,⟨(R u121 Z3038 121),Z6986,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7429,(R u65 Z29 65)⟩,⟨Z885,(R (R Z4372 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1601 u96 96),(R Z5402 u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2572,Z6174,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z219 65),Z3611,(R (R Z7656 u46 46) u110 110),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R Z4514 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z5588 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6466,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3800,(R (R Z7837 u46 46) u110 110),(R Z466 u14 14)⟩,⟨(R u57 Z1254 57),Z4688,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z5667,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4196,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1415 u32 32),(R Z5232 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R Z5817 u112 112),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3470,(R (R Z7483 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R (R (R Z4428 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨Z1734,(R (R Z5442 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2623,Z6254,Z2623,Z2623⟩⟩,⟨⟨(R Z303 u15 15),Z3677,Z7712,(R Z303 u15 15)⟩,⟨Z1113,Z4554,Z1113,Z1113⟩,⟨Z1928,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1928,Z1928⟩,⟨(R u117 Z2784 117),(R (R Z6518 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3860,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1302,(R (R Z5075 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2166,(R (R Z5714 u103 103) u124 124),Z2166,Z2166⟩,⟨(R u121 Z2944 121),(R Z6778 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4261 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1469,(R (R Z5265 u103 103) u124 124),Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z5868,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3207 u110 110),Z7153,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,Z7528,(R u68 Z159 68)⟩,⟨(R u4 Z973 4),(R (R Z4445 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R Z5492 u112 112),Z1765,Z1765⟩,⟨Z2681,(R (R Z6334 u46 46) u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z361 68),Z3718,(R (R Z7759 u46 46) u110 110),(R u68 Z361 68)⟩,⟨Z1151,Z4598,Z1151,Z1151⟩,⟨Z1981,(R (R Z5624 u32 32) u96 96),Z1981,Z1981⟩,⟨(R u117 Z2843 117),(R (R Z6586 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3882,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R (R Z5125 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2198,(R Z5752 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2980 121),(R Z6868 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4284,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1507,(R (R Z5327 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2407,Z6018,Z2407,Z2407⟩,⟨Z3259,Z7238,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7291 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4344 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5366 u103 103) u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2479 u64 64),Z6118,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3585,Z7599,(R u1 Z182 1)⟩,⟨Z1018,(R Z4472 u103 103),Z1018,Z1018⟩,⟨(R u4 Z1831 4),(R (R Z5539 u103 103) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3775,(R (R Z7819 u46 46) u110 110),(R u65 Z422 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4654 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2068 120),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2909 120),(R Z6669 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4150,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1388,(R Z5177 u112 112),Z1388,Z1388⟩,⟨Z2239,(R Z5787 u124 124),Z2239,Z2239⟩,⟨(R Z3050 u124 124),(R (R Z7005 u46 46) u110 110),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,Z7441,(R u65 Z33 65)⟩,⟨Z897,Z4382,Z897,Z897⟩,⟨(R u65 Z1689 65),(R Z5416 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6190,Z2581,Z2581⟩⟩,⟨⟨(R Z250 u14 14),Z3629,Z7679,(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),(R Z4522 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z5592 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6482,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z476,Z3808,(R Z7842 u64 64),Z476⟩,⟨(R u121 Z1271 121),Z4702,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5680 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z6705 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4210 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1423,(R (R Z5238 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2270,(R Z5825 u124 124),Z2270,Z2270⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7090,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3475,(R Z7500 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,(R (R Z4432 u32 32) u96 96),Z942,Z942⟩,⟨Z1741,(R Z5458 u103 103),Z1741,Z1741⟩,⟨Z2649,(R (R Z6278 u46 46) u110 110),Z2649,Z2649⟩⟩,⟨⟨(R Z330 u103 103),Z3689,(R (R Z7719 u46 46) u110 110),(R Z330 u103 103)⟩,⟨Z1124,Z4566,Z1124,Z1124⟩,⟨(R Z1945 u46 46),(R (R (R Z5610 u32 32) u96 96) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),(R Z6529 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z535,Z3864,Z535,Z535⟩,⟨Z1312,(R (R Z5089 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2182,(R (R Z5722 u103 103) u124 124),Z2182,Z2182⟩,⟨(R u57 Z2948 57),Z6795,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4265,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1473,Z5276,Z1473,Z1473⟩,⟨Z2334,Z5962,Z2334,Z2334⟩,⟨(R Z3232 u64 64),(R (R Z7167 u46 46) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3545,(R (R Z7542 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R (R Z4449 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z5502,Z1782,Z1782⟩,⟨(R u120 Z2698 120),Z6350,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3725,(R (R Z7778 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1161,(R Z4610 u124 124),Z1161,Z1161⟩,⟨Z1985,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1985,Z1985⟩,⟨(R u120 Z2891 120),Z6602,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1342,Z5132,Z1342,Z1342⟩,⟨Z2212,(R Z5758 u124 124),Z2212,Z2212⟩,⟨(R u57 Z3000 57),(R (R Z6878 u46 46) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4302 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1531,(R (R Z5340 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2415,Z6038,Z2415,Z2415⟩,⟨(R u120 Z3292 120),(R (R Z7253 u46 46) u110 110),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R Z7352 u64 64),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4352,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1592,Z5376,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6146,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3591,(R Z7617 u64 64),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R Z4486 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z5551,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R (R Z6434 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3782,(R Z7826 u64 64),(R u65 Z431 65)⟩,⟨(R u120 Z1218 120),(R Z4670 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2086 57),(R (R Z5656 u103 103) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6677,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4158,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,Z5207,Z1392,Z1392⟩,⟨Z2243,(R Z5796 u112 112),Z2243,Z2243⟩,⟨(R Z3073 u64 64),(R Z7021 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3427,(R (R Z7457 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,Z4398,Z911,Z911⟩,⟨(R u65 Z1700 65),(R (R Z5433 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R (R Z6218 u46 46) u110 110),Z2602,Z2602⟩⟩,⟨⟨Z264,Z3639,(R (R Z7693 u46 46) u110 110),Z264⟩,⟨Z1087,(R Z4530 u103 103),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z6498,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z490,Z3835,(R Z7847 u64 64),Z490⟩,⟨(R u121 Z1279 121),(R Z4722 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R Z5691 u112 112),Z2140,Z2140⟩,⟨(R u121 Z2935 121),Z6726,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4230,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1444 u124 124),(R (R Z5242 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5841 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R Z3180 u64 64),Z7104,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,Z7514,(R u4 Z144 4)⟩,⟨Z958,(R (R Z4436 u32 32) u96 96),Z958,Z958⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨Z2663,Z6302,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z340 4),Z3696,Z7724,(R u4 Z340 4)⟩,⟨Z1128,(R Z4579 u124 124),Z1128,Z1128⟩,⟨Z1957,(R (R Z5615 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z6550,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3874,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1325,Z1325⟩,⟨Z2186,(R (R Z5729 u103 103) u124 124),Z2186,Z2186⟩,⟨(R u57 Z2952 57),Z6829,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4270 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1487,(R Z5285 u112 112),Z1487,Z1487⟩,⟨(R Z2345 u110 110),Z5978,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3237,(R Z7201 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3550,(R Z7560 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1799,(R (R Z5511 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2716 u124 124),Z6366,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3735,(R Z7786 u64 64),(R u68 Z378 68)⟩,⟨Z1167,Z4618,Z1167,Z1167⟩,⟨Z1998,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1998,Z1998⟩,⟨(R u120 Z2896 120),(R Z6626 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3950,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1348,(R Z5146 u103 103),Z1348,Z1348⟩,⟨Z2216,(R Z5765 u124 124),Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R (R Z6913 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4314,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1535,(R (R Z5344 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u79 Z2440 79),Z6054,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3321,(R (R Z7268 u46 46) u110 110),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u65 Z25 65)⟩,⟨Z869,Z4368,Z869,Z869⟩,⟨(R u79 Z1596 79),Z5389,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6162,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R (R Z7627 u46 46) u110 110),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R Z4502 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R Z5570 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R Z6446 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z456,Z3787,(R Z7832 u64 64),Z456⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5663,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R Z6686 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4178 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨Z2249,(R Z5804 u124 124),Z2249,Z2249⟩,⟨(R Z3077 u64 64),Z7028,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3443,(R (R Z7475 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,(R (R Z4424 u32 32) u96 96),Z916,Z916⟩,⟨Z1718,(R (R Z5437 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2610,(R Z6232 u64 64),Z2610,Z2610⟩⟩,⟨⟨Z277,Z3649,(R (R Z7701 u46 46) u110 110),Z277⟩,⟨Z1097,(R (R Z4544 u103 103) u124 124),Z1097,Z1097⟩,⟨(R u117 Z1914 117),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6513,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z517,Z3841,(R (R (R Z7851 u46 46) u64 64) u110 110),Z517⟩,⟨Z1289,Z4730,Z1289,Z1289⟩,⟨(R Z2159 u46 46),Z5701,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),(R (R Z6744 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4250,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1448,(R Z5247 u103 103),Z1448,Z1448⟩,⟨Z2295,(R Z5852 u112 112),Z2295,Z2295⟩,⟨Z3197,(R Z7136 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3503,Z7519,(R u4 Z154 4)⟩,⟨Z967,(R (R (R Z4441 u32 32) u96 96) u112 112),Z967,Z967⟩,⟨Z1760,Z5479,Z1760,Z1760⟩,⟨Z2670,Z6318,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),Z3712,(R Z7731 u64 64),(R u4 Z347 4)⟩,⟨Z1137,Z4590,Z1137,Z1137⟩,⟨Z1973,(R (R Z5619 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z6574,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3878,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1331,Z1331⟩,⟨Z2193,(R (R Z5737 u103 103) u112 112),Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R (R Z6844 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4276,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1498,Z5318,Z1498,Z1498⟩,⟨Z2402,Z6002,Z2402,Z2402⟩,⟨Z3246,Z7221,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3568,(R Z7566 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z4462 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5515 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6382,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u1 Z392 1)⟩,⟨Z1177,Z4632,Z1177,Z1177⟩,⟨Z2032,(R (R Z5638 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u120 Z2901 120),Z6642,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,⟨Z1364,Z5152,Z1364,Z1364⟩,⟨Z2224,(R Z5773 u112 112),Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R (R Z6967 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4322,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2459,Z6078,Z2459,Z2459⟩,⟨Z3337,(R Z7277 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R (R Z7287 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4336,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1566,(R Z5356 u112 112),Z1566,Z1566⟩,⟨(R Z2476 u46 46),Z6106,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3577,Z7585,(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R (R Z4467 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R Z5532 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6402,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3760,(R Z7811 u64 64),(R u65 Z415 65)⟩,⟨Z1182,(R Z4650 u112 112),Z1182,Z1182⟩,⟨(R Z2053 u56 56),(R (R Z5645 u32 32) u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2906 120),(R (R Z6658 u46 46) u110 110),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4140 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1374,(R Z5169 u124 124),Z1374,Z1374⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨(R u121 Z3039 121),Z6989,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7431,(R u65 Z30 65)⟩,⟨Z887,Z4374,Z887,Z887⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,Z6178,Z2573,Z2573⟩⟩,⟨⟨Z225,Z3613,Z7673,Z225⟩,⟨(R u117 Z1064 117),(R Z4516 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z6470,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3801,(R (R Z7838 u46 46) u110 110),(R u78 Z467 78)⟩,⟨(R u121 Z1265 121),Z4690,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5669 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4198,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1419 u32 32),(R (R Z5235 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2266,(R Z5821 u112 112),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3471,(R (R Z7484 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R (R Z4429 u32 32) u96 96),Z938,Z938⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨Z2634,Z6266,Z2634,Z2634⟩⟩,⟨⟨(R Z306 u15 15),Z3682,Z7715,(R Z306 u15 15)⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1931,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1931,Z1931⟩,⟨(R u117 Z2785 117),(R (R Z6519 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z529,Z3861,Z529,Z529⟩,⟨Z1305,Z5076,Z1305,Z1305⟩,⟨Z2171,(R Z5717 u103 103),Z2171,Z2171⟩,⟨(R u121 Z2945 121),(R (R Z6789 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4262 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1470,(R Z5266 u103 103),Z1470,Z1470⟩,⟨(R Z2319 u46 46),(R Z5872 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3208 u110 110),(R (R Z7159 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R Z7530 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R (R Z4446 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R Z5493 u112 112),Z1770,Z1770⟩,⟨(R Z2689 u56 56),Z6338,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3719,(R (R Z7763 u46 46) u110 110),(R u68 Z365 68)⟩,⟨Z1157,Z4600,Z1157,Z1157⟩,⟨Z1982,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z6590,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3883,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,(R (R Z5126 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2206,Z5753,Z2206,Z2206⟩,⟨(R u121 Z2981 121),(R Z6873 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4290,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1509,(R Z5329 u103 103),Z1509,Z1509⟩,⟨Z2409,Z6022,Z2409,Z2409⟩,⟨Z3260,Z7242,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R Z7292 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4346,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5368 u103 103),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6126,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3586,(R (R Z7601 u46 46) u110 110),(R u1 Z186 1)⟩,⟨Z1023,Z4476,Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z5542,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6422,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3776,(R Z7822 u64 64),(R u65 Z424 65)⟩,⟨Z1211,(R Z4656 u112 112),Z1211,Z1211⟩,⟨(R u120 Z2072 120),(R (R Z5652 u32 32) u96 96),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2910 120),(R Z6672 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4152,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨Z2240,(R Z5793 u124 124),Z2240,Z2240⟩,⟨Z3060,(R Z7008 u64 64),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R Z7443 u64 64),(R u65 Z34 65)⟩,⟨Z899,Z4384,Z899,Z899⟩,⟨(R u65 Z1692 65),(R (R Z5418 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩⟩,⟨⟨(R Z254 u14 14),Z3632,(R (R Z7682 u46 46) u110 110),(R Z254 u14 14)⟩,⟨Z1070,(R Z4524 u103 103),Z1070,Z1070⟩,⟨(R u53 Z1874 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6486,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3823,(R (R Z7843 u46 46) u110 110),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),Z4703,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5681,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z6706 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4214,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u96 96),(R (R Z5239 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2272,Z5826,Z2272,Z2272⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7091 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨Z948,(R (R Z4433 u32 32) u96 96),Z948,Z948⟩,⟨Z1743,(R (R Z5461 u103 103) u124 124),Z1743,Z1743⟩,⟨Z2660,Z6286,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3690,Z7720,Z334⟩,⟨Z1125,Z4570,Z1125,Z1125⟩,⟨(R Z1948 u46 46),(R (R Z5611 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),(R Z6530 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3866,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1313,(R (R Z5102 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2183 u110 110),(R Z5723 u103 103),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2949 57),Z6803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4266,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1475,Z5277,Z1475,Z1475⟩,⟨Z2336,Z5966,Z2336,Z2336⟩,⟨(R Z3233 u64 64),(R (R (R Z7169 u46 46) u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,Z7547,(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R (R Z4450 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R Z5507 u124 124),Z1787,Z1787⟩,⟨(R u120 Z2699 120),Z6354,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3726,(R Z7781 u64 64),(R u68 Z372 68)⟩,⟨Z1163,(R Z4612 u124 124),Z1163,Z1163⟩,⟨Z1986,(R (R Z5630 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u120 Z2892 120),(R (R Z6614 u46 46) u110 110),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3907,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1344,(R Z5135 u124 124),Z1344,Z1344⟩,⟨Z2213,Z5759,Z2213,Z2213⟩,⟨(R u57 Z3001 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4306,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u78 Z1532 78),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2418,Z6042,Z2418,Z2418⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7259,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R Z7369 u64 64),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4360 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1593 79),(R Z5379 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6150,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3593,(R Z7622 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1033 53),(R Z4488 u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1838 4),(R Z5556 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6437,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,Z3783,(R (R Z7827 u46 46) u110 110),Z436⟩,⟨(R u120 Z1221 120),(R Z4671 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2089 57),(R Z5657 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z6678,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4166,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1393,(R (R Z5209 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2245,(R Z5797 u112 112),Z2245,Z2245⟩,⟨(R Z3074 u64 64),(R (R Z7023 u46 46) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3428,Z7458,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,Z4418,Z913,Z913⟩,⟨(R u65 Z1703 65),(R (R Z5434 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z6222,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z268 78),Z3641,Z7694,(R u78 Z268 78)⟩,⟨Z1088,(R Z4531 u103 103),Z1088,Z1088⟩,⟨(R u117 Z1903 117),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z6501,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,Z3837,(R Z7848 u64 64),Z493⟩,⟨(R u121 Z1280 121),(R Z4724 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z5692 u112 112),Z2145,Z2145⟩,⟨(R u121 Z2936 121),(R (R Z6727 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4236,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z5845 u112 112),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7114 u46 46) u110 110),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3498,Z7516,(R u4 Z150 4)⟩,⟨Z961,(R (R Z4438 u32 32) u96 96),Z961,Z961⟩,⟨Z1750,Z5473,Z1750,Z1750⟩,⟨Z2665,Z6306,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3707,(R (R Z7727 u46 46) u110 110),(R u4 Z341 4)⟩,⟨Z1129,Z4584,Z1129,Z1129⟩,⟨Z1963,(R (R Z5616 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R (R Z6554 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3875,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1326,(R (R Z5117 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2187 u110 110),(R Z5730 u103 103),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2953 57),(R (R Z6835 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4271 u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1495,Z5290,Z1495,Z1495⟩,⟨(R Z2346 u110 110),Z5982,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3242,Z7204,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3563,(R (R Z7561 u46 46) u110 110),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R (R Z5512 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z6370,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3737,Z7788,(R u68 Z379 68)⟩,⟨Z1172,Z4620,Z1172,Z1172⟩,⟨Z2001,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z2001,Z2001⟩,⟨(R u120 Z2897 120),Z6630,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3962 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R Z5147 u103 103),Z1349,Z1349⟩,⟨Z2220,(R Z5768 u112 112),Z2220,Z2220⟩,⟨(R u57 Z3011 57),(R Z6916 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4317 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u78 Z1536 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u79 Z2443 79),Z6058,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3323,(R Z7271 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,Z7420,(R u65 Z26 65)⟩,⟨Z873,(R (R Z4369 u32 32) u96 96),Z873,Z873⟩,⟨Z1597,(R Z5390 u112 112),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3599,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R Z4504 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5571 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z6448 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3789,(R (R Z7833 u46 46) u110 110),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z4682 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z5664,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),(R (R Z6689 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4182,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1404,(R (R Z5222 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2254,Z5809,Z2254,Z2254⟩,⟨(R Z3078 u64 64),(R Z7030 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3445,(R Z7478 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R (R (R Z4425 u32 32) u96 96) u103 103),Z917,Z917⟩,⟨Z1724,(R (R Z5438 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2611,Z6238,Z2611,Z2611⟩⟩,⟨⟨Z281,Z3651,(R Z7704 u64 64),Z281⟩,⟨Z1098,(R Z4546 u103 103),Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6514,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z518 u15 15),Z3854,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1291,Z4731,Z1291,Z1291⟩,⟨Z2160,(R Z5705 u124 124),Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z6747 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4254,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1450,Z5252,Z1450,Z1450⟩,⟨Z2308,(R Z5860 u124 124),Z2308,Z2308⟩,⟨Z3199,(R (R Z7141 u46 46) u110 110),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3505,(R Z7521 u64 64),(R u4 Z155 4)⟩,⟨Z968,(R (R (R Z4442 u32 32) u96 96) u112 112),Z968,Z968⟩,⟨Z1761,(R Z5481 u112 112),Z1761,Z1761⟩,⟨Z2674,Z6322,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z351 4),Z3713,(R (R Z7744 u46 46) u110 110),(R u4 Z351 4)⟩,⟨Z1141,Z4592,Z1141,Z1141⟩,⟨(R Z1974 u110 110),(R (R Z5620 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6578,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3879,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,(R (R Z5121 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2194,(R Z5741 u103 103),Z2194,Z2194⟩,⟨(R u121 Z2977 121),Z6845,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4278,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,(R Z5320 u112 112),Z1499,Z1499⟩,⟨Z2403,Z6006,Z2403,Z2403⟩,⟨Z3247,(R (R Z7223 u46 46) u110 110),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3569,(R (R Z7574 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4463 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1816 u103 103),(R (R Z5516 u32 32) u96 96),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),(R (R Z6386 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3750,Z7798,(R u1 Z395 1)⟩,⟨Z1178,(R Z4638 u124 124),Z1178,Z1178⟩,⟨Z2034,(R (R (R Z5640 u32 32) u96 96) u124 124),Z2034,Z2034⟩,⟨(R u120 Z2902 120),Z6646,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨Z1367,(R Z5154 u124 124),Z1367,Z1367⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R (R Z6978 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4326 u103 103),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1546 78),(R (R Z5350 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2461,Z6082,Z2461,Z2461⟩,⟨Z3341,(R (R Z7279 u46 46) u110 110),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38549 ok38549)
