import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s16568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138546787074092) (lf 90117) (lf 90117)) (node (lf 12148170899) (lf 1022424877082640398) (lf 12148170899) (lf 12148170899)) (lf 123709890961569) (lf 3391835)) (node (node (lf 11476770955) (lf 1035926877187293236) (lf 11476770955) (lf 11476770955)) (node (lf 918844288368394372) (lf 124807723745348) (lf 918844288368394372) (lf 918844288368394372)) (lf 1663147) (lf 126452897726492)) (node (node (lf 3825410069) (lf 1135032458745249846) (lf 3825410069) (lf 3825410069)) (node (lf 52232104501263) (lf 738671708118220820) (lf 52232104501263) (lf 52232104501263)) (lf 16980549813) (lf 1135030260460388448)) (node (node (lf 12013838499) (lf 9298122896727891165262) (lf 12013838499) (lf 12013838499)) (lf 1008925627905540248) (lf 3326223) (lf 136347495383068))) (node (node (node (lf 1335431) (lf 1117015860944044076) (lf 1335431) (lf 1335431)) (node (lf 9002839869819446395028) (lf 1022401787874983958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 107598678076773038304280612) (lf 3441003)) (node (node (lf 1187857) (lf 1026919677798547508) (lf 1187857) (lf 1187857)) (node (lf 1646665) (lf 1022439175700070488) (lf 1646665) (lf 1646665)) (lf 8523735119) (lf 125353251864620)) (node (node (lf 50031738724379) (lf 963883575726948410) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698602707) (lf 990879889286758426) (lf 14698602707) (lf 14698602707)) (lf 136356019618006) (lf 5637505052)) (node (node (lf 56628540203047) (lf 1135026961187029076) (lf 56628540203047) (lf 56628540203047)) (lf 9224371956933029609626) (lf 3227943) (lf 125351037141020))) (node (node (node (lf 122887) (lf 1135006070465789998) (lf 122887) (lf 122887)) (node (lf 136901614280857) (lf 1130504672277626912) (lf 136901614280857) (lf 136901614280857)) (lf 1908841) (lf 3416479)) (node (node (lf 1543675923) (lf 9150593965840568942644) (lf 1543675923) (lf 1543675923)) (node (lf 1044953874296258756) (lf 720652911562194956) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 974931) (lf 1116991672560844852)) (node (node (lf 10805797007) (lf 117656200593466) (lf 10805797007) (lf 10805797007)) (node (lf 103367511432038939215151126) (lf 882793493264105504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507) (lf 136347495284764)) (node (node (lf 11342766245) (lf 9298276023513268551766) (lf 11342766245) (lf 11342766245)) (lf 69825498701915) (lf 3440955) (lf 1135032458745249820))) (node (node (node (lf 1187973) (lf 1135026961187029038) (lf 1187973) (lf 1187973)) (node (lf 1515697) (lf 124809335046180) (lf 1515697) (lf 1515697)) (lf 909411) (lf 9060139036)) (node (node (lf 98966046916740) (lf 138546787074102) (lf 98966046916740) (lf 98966046916740)) (node (lf 12249124496039062568972) (lf 7305631307199385174030) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056371) (lf 8926511162)) (node (node (lf 999887088542466190) (lf 9150548943038434689100) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 66526426882133) (lf 882795692287361060) (lf 66526426882133) (lf 66526426882133)) (lf 8523817057) (lf 113254932594716)) (node (node (lf 3020201997) (lf 1135032458879664228) (lf 3020201997) (lf 3020201997)) (lf 14967070927) (lf 3260753) (lf 1135006070465789996)))) (node (node (node (node (lf 155659) (lf 1135019264605519916) (lf 155659) (lf 155659)) (node (lf 3825639445) (lf 1022401787740766228) (lf 3825639445) (lf 3825639445)) (lf 123709958095008) (lf 3539291)) (node (node (lf 42334217805837) (lf 918833285667848244) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630279) (lf 1044959921273897028) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 8926511132)) (node (node (lf 5973155865) (lf 126452293746742) (lf 5973155865) (lf 5973155865)) (node (lf 1071970524325265550) (lf 990899680093700116) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147495) (lf 1135033558995271782)) (node (node (lf 1351717) (lf 9298140911126400680014) (lf 1351717) (lf 1351717)) (lf 1117015867454455960) (lf 3162391) (lf 1026932871938015260))) (node (node (node (lf 1335443) (lf 1135032458745249836) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 137998776270870) (lf 31339772698647) (lf 31339772698647)) (lf 9003074085041039229092) (lf 3482023)) (node (node (lf 5435957263) (lf 8043744285419708792884) (lf 5435957263) (lf 5435957263)) (node (lf 5436416069) (lf 127558584336488) (lf 5436416069) (lf 5436416069)) (lf 1958095) (lf 138547525812268)) (node (node (lf 14698111115) (lf 1135020364117164090) (lf 14698111115) (lf 14698111115)) (node (lf 14698569875) (lf 8191246166121964421146) (lf 14698569875) (lf 14698569875)) (lf 8120901689) (lf 136347495268380)) (node (node (lf 1035920284480454790) (lf 125352782102612) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139103322218715) (lf 3457327) (lf 8456405020))) (node (node (node (lf 1171591) (lf 113254932627502) (lf 1171591) (lf 1171591)) (node (lf 3959840795) (lf 1022435873407041568) (lf 3959840795) (lf 3959840795)) (lf 13282196222757367775272) (lf 3441023)) (node (node (lf 10403094675) (lf 9298185932829023305780) (lf 10403094675) (lf 10403094675)) (node (lf 6107553867) (lf 7231871351402665394188) (lf 6107553867) (lf 6107553867)) (lf 111830139851395718072385586) (lf 138547525812278)) (node (node (lf 1319063) (lf 119855223881786) (lf 1319063) (lf 1319063)) (node (lf 135804653084887) (lf 990900780410650656) (lf 135804653084887) (lf 135804653084887)) (lf 2056411) (lf 98959939239964)) (node (node (lf 11879653541) (lf 1008926171754922074) (lf 11879653541) (lf 11879653541)) (lf 52232909938767) (lf 3350935) (lf 126452293746716))) (node (node (node (lf 1253521) (lf 1135043453861691438) (lf 1253521) (lf 1253521)) (node (lf 12349472928) (lf 137999850012710) (lf 12349472928) (lf 12349472928)) (lf 811051) (lf 9060171804)) (node (node (lf 84023517546404981246148614) (lf 112158642372662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1062970472097464516) (lf 8191075022739054264334) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056518695862450) (lf 1117005965339246599)) (node (node (lf 1297089471455625232) (lf 1035940072937799756) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 66526426865689) (lf 999917870841004112) (lf 66526426865689) (lf 66526426865689)) (lf 3416479) (lf 123151745204252)) (node (node (lf 11142328842871013425166) (lf 1022401787203895308) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 53332690018385) (lf 3473749) (lf 125351036895276)))) (node (node (node (node (lf 548883) (lf 136347495596076) (lf 548883) (lf 548883)) (node (lf 101716973740181) (lf 1022408384810631188) (lf 101716973740181) (lf 101716973740181)) (lf 843875) (lf 3457381)) (node (node (lf 112159649513604) (lf 9298077846437966217268) (lf 112159649513604) (lf 112159649513604)) (node (lf 127007486173379) (lf 1130525565549002822) (lf 127007486173379) (lf 127007486173379)) (lf 2072813) (lf 98965106622508)) (node (node (lf 10805780629) (lf 927853678659469370) (lf 10805780629) (lf 10805780629)) (node (lf 53331750412365) (lf 999880487445594132) (lf 53331750412365) (lf 53331750412365)) (lf 8523800663) (lf 138547391611004)) (node (node (lf 125906229436579) (lf 9150621001731984375886) (lf 125906229436579) (lf 125906229436579)) (lf 12765696389844702937114) (lf 3195163) (lf 112158642372636))) (node (node (node (lf 106501) (lf 126452293746732) (lf 106501) (lf 106501)) (node (lf 11511025036863824265240) (lf 1022405086678351898) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108203214782563847118798886) (lf 3473779)) (node (node (lf 5436088337) (lf 963869284760207412) (lf 5436088337) (lf 5436088337)) (node (lf 7047094345) (lf 666609716033650700) (lf 7047094345) (lf 7047094345)) (lf 15973843176) (lf 138547391594542)) (node (node (lf 2214830107) (lf 125351037141050) (lf 2214830107) (lf 2214830107)) (node (lf 12544308436063486623764) (lf 7231862355198526914592) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 136904835801273) (lf 3892690972)) (node (node (lf 1384489) (lf 136347898544212) (lf 1384489) (lf 1384489)) (lf 123160135155916) (lf 3408183) (lf 1135024762163740700))) (node (node (node (lf 598033) (lf 138546787074094) (lf 598033) (lf 598033)) (node (lf 8389091381) (lf 1022408385884373028) (lf 8389091381) (lf 8389091381)) (lf 15638257865) (lf 3277185)) (node (node (lf 7748434236364146507923) (lf 1035926878798266420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893198019) (lf 999920072951316492) (lf 13893198019) (lf 13893198019)) (lf 2007251) (lf 8926167098)) (node (node (lf 1826977) (lf 1135032458745249850) (lf 1826977) (lf 1826977)) (node (lf 9076798002144061571270) (lf 999887084515360800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105000128748) (lf 981883680853491740)) (node (node (lf 15637815465) (lf 1117012562812010586) (lf 15637815465) (lf 15637815465)) (lf 123710025195735) (lf 3342663) (lf 136347495284780))) (node (node (node (lf 1646745) (lf 1135006070465806388) (lf 1646745) (lf 1646745)) (node (lf 14161584323) (lf 1022424879364341808) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 113258757996572)) (node (node (lf 14429642899) (lf 113258154016822) (lf 14429642899) (lf 14429642899)) (node (lf 8707854107422429315212) (lf 990876590349172756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566549) (lf 136347495596039)) (node (node (lf 1319057) (lf 981897974504915022) (lf 1319057) (lf 1319057)) (lf 123709622509769) (lf 3227913) (lf 112155286781980)) (node (node (lf 1369121227708629008) (lf 1022424876948422668) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 6510338081) (lf 3424599) (lf 113254932627500)))) (node (node (node (node (lf 1335429) (lf 1135024762163740716) (lf 1335429) (lf 1335429)) (node (lf 134702591025301) (lf 1130512368053829652) (lf 134702591025301) (lf 134702591025301)) (lf 1859747) (lf 3457383)) (node (node (lf 9961593089371192508422) (lf 927840487741177908) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8486430125394151096454) (lf 138003608223824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484301) (lf 112159112134700)) (node (node (lf 14563942553) (lf 1117004865827602490) (lf 14563942553) (lf 14563942553)) (node (lf 12396644407632368042000) (lf 7969714098252183502870) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986667575) (lf 3624239132)) (node (node (lf 1026919682161262724) (lf 1008923970718318676) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 121510733439131) (lf 3277089) (lf 1026933971449659420))) (node (node (node (lf 1155205) (lf 98959670804526) (lf 1155205) (lf 1155205)) (node (lf 12416622761) (lf 1022424877887946778) (lf 12416622761) (lf 12416622761)) (lf 9076870068535266394278) (lf 3449251)) (node (node (lf 10805715085) (lf 9298140896832749518900) (lf 10805715085) (lf 10805715085)) (node (lf 15638012103) (lf 6789095450437302304780) (lf 15638012103) (lf 15638012103)) (lf 15973810352) (lf 927840488210939956)) (node (node (lf 18143888187405) (lf 981902372551442490) (lf 18143888187405) (lf 18143888187405)) (node (lf 52232775720983) (lf 792721500716531744) (lf 52232775720983) (lf 52232775720983)) (lf 1121531562716496056) (lf 119852807602204)) (node (node (lf 3825541157) (lf 9298140915524447191126) (lf 3825541157) (lf 3825541157)) (lf 138553499295948) (lf 3178809) (lf 119855223881756))) (node (node (node (lf 1187975) (lf 113258154016814) (lf 1187975) (lf 1187975)) (node (lf 3557138461) (lf 1130511269615927332) (lf 3557138461) (lf 3557138461)) (lf 15638241481) (lf 98964972404764)) (node (node (lf 83418980732527781374738436) (lf 113254932627510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1679437) (lf 8191020979543525720078) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 136348368306234)) (node (node (lf 1826971) (lf 136347898544186) (lf 1826971) (lf 1826971)) (node (lf 9076798002144061472918) (lf 999920074293493792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523735135) (lf 1116991671687872540)) (node (node (lf 3959808043) (lf 1117015861346893920) (lf 3959808043) (lf 3959808043)) (lf 15101321431) (lf 3359055) (lf 963869282075574316))) (node (node (node (lf 1812045835) (lf 963869282075623476) (lf 1812045835) (lf 1812045835)) (node (lf 97926090784102505085681668) (lf 138001057972280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056431) (lf 119855693643804)) (node (node (lf 2214797335) (lf 1135026961187029046) (lf 2214797335) (lf 2214797335)) (node (lf 52232238784583) (lf 7969714097152671875092) (lf 52232238784583) (lf 52232238784583)) (lf 16980582645) (lf 1135024762902249558)) (node (node (lf 15100813457) (lf 8043744299713359953998) (lf 15100813457) (lf 15100813457)) (lf 136903762043033) (lf 3326221) (lf 119852807700508)) (node (node (lf 3691421747) (lf 1022405085873045518) (lf 3691421747) (lf 3691421747)) (lf 6510223393) (lf 3227993) (lf 123151745237036))))) (node (node (node (node (node (lf 155653) (lf 8456192044) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 124804099866638) (lf 1482805) (lf 1482805)) (lf 123709958095064) (lf 3440987)) (node (node (lf 13624254603) (lf 1116991671687921716) (lf 13624254603) (lf 13624254603)) (node (lf 1026930679425286276) (lf 1022435875822960708) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9224444023323630321834) (lf 136348502523932)) (node (node (lf 5972893717) (lf 125352782102582) (lf 5972893717) (lf 5972893717)) (node (lf 100949364644900102929465414) (lf 7231871355800711905300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443547829) (lf 1135032459349426276)) (node (node (lf 11476983971) (lf 963883578411368526) (lf 11476983971) (lf 11476983971)) (lf 1117015867454570648) (lf 3178773) (lf 138546787074076))) (node (node (node (lf 1204363) (lf 1135030259721961516) (lf 1204363) (lf 1204363)) (node (lf 1098977826827436180) (lf 1130491477466808342) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 107598678076771388835266596) (lf 3457387)) (node (node (lf 1140973581) (lf 1116991671688134708) (lf 1140973581) (lf 1140973581)) (node (lf 4899528773) (lf 999917872787210328) (lf 4899528773) (lf 4899528773)) (lf 8523735087) (lf 126452763508780)) (node (node (lf 10404224881745549475850) (lf 981897974504865850) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14430134467) (lf 990883187821690906) (lf 14430134467) (lf 14430134467)) (lf 2039929) (lf 119852807585820)) (node (node (lf 88858040197222780681601030) (lf 119855223881812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9224362949183415074970) (lf 3260711) (lf 126450682986524))) (node (node (node (lf 188423) (lf 98964502642734) (lf 188423) (lf 188423)) (node (lf 16711622825) (lf 1022424878290599968) (lf 16711622825) (lf 16711622825)) (lf 66527500755045) (lf 3359103)) (node (node (lf 1812111379) (lf 9298167918430513791028) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (lf 974899) (lf 1135006071070359604)) (node (node (lf 1319067) (lf 1026940568519524410) (lf 1319067) (lf 1319067)) (node (lf 122610110882003) (lf 990899680899006496) (lf 122610110882003) (lf 122610110882003)) (lf 1007707) (lf 138546786975772)) (node (node (lf 11879653543) (lf 1117010363788755030) (lf 11879653543) (lf 11879653543)) (lf 53332690001999) (lf 3473723) (lf 125352782102556))) (node (node (node (lf 1253509) (lf 1135030259721961518) (lf 1253509) (lf 1253509)) (node (lf 1515681) (lf 1022424878693253158) (lf 1515681) (lf 1515681)) (lf 909387) (lf 3892543493)) (node (node (lf 98966248267908) (lf 8456192054) (lf 98966248267908) (lf 98966248267908)) (node (lf 121509793849485) (lf 720654011073822734) (lf 121509793849485) (lf 121509793849485)) (lf 1859795) (lf 9060728890)) (node (node (lf 1318945) (lf 9298140910026889052236) (lf 1318945) (lf 1318945)) (node (lf 66526963769431) (lf 7969876235535350530084) (lf 66526963769431) (lf 66526963769431)) (lf 8389599329) (lf 5637586972)) (node (node (lf 26941189316623) (lf 1135033558391292006) (lf 26941189316623) (lf 26941189316623)) (lf 14967038159) (lf 3375445) (lf 98964502642732)))) (node (node (node (node (lf 286731) (lf 112158642372652) (lf 286731) (lf 286731)) (node (lf 31339638464533) (lf 1022405086275698708) (lf 31339638464533) (lf 31339638464533)) (lf 123709958062240) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 8265060178308352278580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56630687948871) (lf 124807857963078) (lf 56630687948871) (lf 56630687948871)) (lf 7315693613) (lf 9060728860)) (node (node (lf 10268893333) (lf 1135043453861691446) (lf 10268893333) (lf 10268893333)) (node (lf 1071978770998050958) (lf 8191237155624174780436) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147479) (lf 1135043454465704056)) (node (node (lf 55528894341157) (lf 981897976920883278) (lf 55528894341157) (lf 55528894341157)) (lf 1794139) (lf 3227927) (lf 1035940071326973980))) (node (node (node (lf 1597587) (lf 125352782102572) (lf 1597587) (lf 1597587)) (node (lf 11437512781245968695334) (lf 1022435872735952918) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 9003074083391570215076) (lf 3359091)) (node (node (lf 2214731789) (lf 8265105214304626065460) (lf 2214731789) (lf 2214731789)) (node (lf 5973286981) (lf 5682263784414951669772) (lf 5973286981) (lf 5973286981)) (lf 16040911055) (lf 8926511148)) (node (node (lf 119857170497674) (lf 113258154016826) (lf 119857170497674) (lf 119857170497674)) (node (lf 46734814781461) (lf 972862187813601306) (lf 46734814781461) (lf 46734814781461)) (lf 66527500640313) (lf 138546786959388)) (node (node (lf 1035920284480454790) (lf 1117019159478976596) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139103053766861) (lf 3506479) (lf 981902372551442460))) (node (node (node (lf 1237127) (lf 5637619758) (lf 1237127) (lf 1237127)) (node (lf 11585104749883086422042) (lf 124809335013408) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15638257893) (lf 3473791)) (node (node (lf 12013707411) (lf 1026919679543509044) (lf 12013707411) (lf 12013707411)) (node (lf 13893214411) (lf 972854491232206860) (lf 13893214411) (lf 13893214411)) (lf 2023669) (lf 8926511158)) (node (node (lf 14966595735) (lf 1117015860944044090) (lf 14966595735) (lf 14966595735)) (node (lf 135804250415303) (lf 8191246169420499304480) (lf 135804250415303) (lf 135804250415303)) (lf 2072701) (lf 918833285130780700)) (node (node (lf 12416524453) (lf 9298185953719744233562) (lf 12416524453) (lf 12416524453)) (lf 69825364451415) (lf 3547567) (lf 1135043453861691420))) (node (node (node (lf 1384593) (lf 136347898544174) (lf 1384593) (lf 1384593)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 112159112134684)) (node (node (lf 10256777044238889312262) (lf 981897974504865846) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 990904631520952460) (lf 6125057700878335901710) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007157) (lf 1135020364721520718)) (node (node (lf 10625756950164750401552) (lf 9298276018015710412876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103971162662587912732344344) (lf 999920078051590232) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3514795) (lf 136347495350300)) (node (node (lf 11142328842320922066958) (lf 1022405085738827788) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 6510338137) (lf 3490133) (lf 138546787041324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787287084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 1022418280415428628) (lf 99517816152213) (lf 99517816152213)) (lf 1876195) (lf 3506533)) (node (node (lf 112159850864772) (lf 8043708256622689763380) (lf 112159850864772) (lf 112159850864772)) (node (lf 127008023044291) (lf 124809065988176) (lf 127008023044291) (lf 127008023044291)) (lf 1941709) (lf 8925921324)) (node (node (lf 12416393365) (lf 112155823800378) (lf 12416393365) (lf 12416393365)) (node (lf 44535523155985) (lf 999920073488187412) (lf 44535523155985) (lf 44535523155985)) (lf 8523800631) (lf 138547525828732)) (node (node (lf 810740302977712260) (lf 9298276019115222040654) (lf 810740302977712260) (lf 810740302977712260)) (lf 12765696388194831515674) (lf 3277083) (lf 113255335444508))) (node (node (node (lf 172037) (lf 1135043453861691436) (lf 172037) (lf 172037)) (node (lf 94300641405253634983526424) (lf 1022407285701640218) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 108203214782563297027211302) (lf 3506547)) (node (node (lf 5436219409) (lf 8265123228703135580212) (lf 5436219409) (lf 5436219409)) (node (lf 7047159881) (lf 990873291277369356) (lf 7047159881) (lf 7047159881)) (lf 130857723297968) (lf 98964972453940)) (node (node (lf 15944730714125) (lf 136347495596090) (lf 15944730714125) (lf 15944730714125)) (node (lf 12544308434414017740820) (lf 738678305187987488) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1121531563521933528) (lf 112155286683676)) (node (node (lf 2751782949) (lf 138546921832532) (lf 2751782949) (lf 2751782949)) (lf 138553499295962) (lf 3424567) (lf 117656200593436))) (node (node (node (lf 598041) (lf 8456192046) (lf 598041) (lf 598041)) (node (lf 3959791645) (lf 747687706351681572) (lf 3959791645) (lf 3959791645)) (lf 15638257833) (lf 8925839388)) (node (node (lf 1220629) (lf 9298276004821570879540) (lf 1220629) (lf 1220629)) (node (lf 14698537163) (lf 6051198666989325418510) (lf 14698537163) (lf 14698537163)) (lf 2007219) (lf 123154228576314)) (node (node (lf 10403111055) (lf 125352782102586) (lf 10403111055) (lf 10403111055)) (node (lf 8191327264458147414166) (lf 1044923081460154400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105000128732) (lf 1008905279020367900)) (node (node (lf 15637881001) (lf 1135026961321525338) (lf 15637881001) (lf 15637881001)) (lf 123710025195727) (lf 3375437) (lf 138546786975788))) (node (node (node (lf 1646761) (lf 98964502659124) (lf 1646761) (lf 1646761)) (node (lf 8338874188302428700867) (lf 124806381568048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056429) (lf 8926167068)) (node (node (lf 963853893275631750) (lf 136347495596086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1062970472097415308) (lf 6051252713483388846100) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7852564565) (lf 138547391594580)) (node (node (lf 15100813457) (lf 1117005965339295822) (lf 15100813457) (lf 15100813457)) (lf 136904298930391) (lf 3260681) (lf 113254932627484)) (node (node (lf 1450153) (lf 1130511268005314572) (lf 1450153) (lf 1450153)) (lf 6510288977) (lf 3473751) (lf 5637619756)))) (node (node (node (node (lf 1597573) (lf 117656200593452) (lf 1597573) (lf 1597573)) (node (lf 828761849185206420) (lf 137998642053140) (lf 828761849185206420) (lf 828761849185206420)) (lf 1876069) (lf 3309929)) (node (node (lf 13892722831) (lf 963869282075836468) (lf 13892722831) (lf 13892722831)) (node (lf 8486466154191170060422) (lf 127558583386192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735143) (lf 8926167084)) (node (node (lf 14564139161) (lf 1135019264605519930) (lf 14564139161) (lf 14564139161)) (node (lf 5839167571) (lf 6789122479731647971354) (lf 5839167571) (lf 5839167571)) (lf 16712130791) (lf 3892674588)) (node (node (lf 1026919682362613892) (lf 1117010363385823316) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 121510733373595) (lf 3195173) (lf 1117005965339246620))) (node (node (node (lf 1220741) (lf 98959939239982) (lf 1220741) (lf 1220741)) (node (lf 12416622745) (lf 124809334964250) (lf 12416622745) (lf 12416622745)) (lf 8781695141208057757862) (lf 3473785)) (node (node (lf 11879456909) (lf 981883683269722164) (lf 11879456909) (lf 11879456909)) (node (lf 14564270277) (lf 7969687071156861091852) (lf 14564270277) (lf 14564270277)) (lf 15839592624) (lf 98964972666932)) (node (node (lf 2214830101) (lf 1026938369496236090) (lf 2214830101) (lf 2214830101)) (node (lf 48934106488855) (lf 7969786161343779700768) (lf 48934106488855) (lf 48934106488855)) (lf 1121530463204868280) (lf 123151745138716)) (node (node (lf 7046766629) (lf 981902374967394390) (lf 7046766629) (lf 7046766629)) (lf 1826911) (lf 3227961) (lf 1135030259721961500))) (node (node (node (lf 1253511) (lf 136347495596078) (lf 1253511) (lf 1253511)) (node (lf 8389042221) (lf 1130512369127571492) (lf 8389042221) (lf 8389042221)) (lf 16712016073) (lf 98959536390151)) (node (node (lf 810731505810817156) (lf 5637619766) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 44535388872717) (lf 5682272792713718054926) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 136348502523962)) (node (node (lf 1237135) (lf 138546921832506) (lf 1237135) (lf 1237135)) (node (lf 9076798001593970114710) (lf 7231871364596804927524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529118) (lf 1135006070465789980)) (node (node (lf 11476942986) (lf 1135030259856408672) (lf 11476942986) (lf 11476942986)) (lf 15101321423) (lf 3457359) (lf 981883680853491756))) (node (node (node (lf 1812062219) (lf 981883680853540916) (lf 1812062219) (lf 1812062219)) (node (lf 125907571876035) (lf 124809335210040) (lf 125907571876035) (lf 125907571876035)) (lf 1958091) (lf 123154362794012)) (node (node (lf 3825410071) (lf 1135030259721961526) (lf 3825410071) (lf 3825410071)) (node (lf 44535523106831) (lf 990879888884105236) (lf 44535523106831) (lf 44535523106831)) (lf 16712114405) (lf 1135026961791287386)) (node (node (lf 2617548835) (lf 8265105228598277226574) (lf 2617548835) (lf 2617548835)) (lf 136904298930377) (lf 3162383) (lf 123151745237020)) (node (node (lf 3959857203) (lf 1130491476929937422) (lf 3959857203) (lf 3959857203)) (lf 123710025212121) (lf 3277145) (lf 125351036928044))))) (node (node (node (node (node (lf 286725) (lf 981896874993221676) (lf 286725) (lf 286725)) (node (lf 3557187605) (lf 124809334865934) (lf 3557187605) (lf 3557187605)) (lf 1013431976714764448) (lf 3473755)) (node (node (lf 10403045515) (lf 1135006070465839156) (lf 10403045515) (lf 10403045515)) (node (lf 1026932878448541828) (lf 124809335308356) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941613) (lf 138547391594524)) (node (node (lf 3825475609) (lf 1117019159478976566) (lf 3825475609) (lf 3825475609)) (node (lf 122609439662223) (lf 7305658332095684329492) (lf 122609439662223) (lf 122609439662223)) (lf 2023543) (lf 1135032459483644004)) (node (node (lf 12013887651) (lf 8265123242996786741326) (lf 12013887651) (lf 12013887651)) (lf 1117012018962432152) (lf 3195157) (lf 8456192028))) (node (node (node (lf 1335435) (lf 123153758814252) (lf 1335435) (lf 1335435)) (node (lf 1098979476296204436) (lf 1022424877619511318) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 128108474179749) (lf 3506539)) (node (node (lf 2214731791) (lf 1135006070466052148) (lf 2214731791) (lf 2214731791)) (node (lf 5436416071) (lf 124809469722718) (lf 5436416071) (lf 5436416071)) (lf 7449731119) (lf 136348368306220)) (node (node (lf 10404368996933625331722) (lf 1026933971449659450) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14430134419) (lf 990888685379911706) (lf 14430134419) (lf 14430134419)) (lf 8121032793) (lf 123151745122332)) (node (node (lf 127004935774371) (lf 1117018059967332436) (lf 127004935774371) (lf 127004935774371)) (lf 9224371956382669815962) (lf 3408175) (lf 136347495596060))) (node (node (node (lf 319495) (lf 113254932594734) (lf 319495) (lf 319495)) (node (lf 16711622809) (lf 1130511269347491872) (lf 16711622809) (lf 16711622809)) (lf 57731273498697) (lf 3383707)) (node (node (lf 1812127763) (lf 1008905281033994292) (lf 1812127763) (lf 1812127763)) (node (lf 5302231115) (lf 990879888347234316) (lf 5302231115) (lf 5302231115)) (lf 811091) (lf 98964973010996)) (node (node (lf 14966595739) (lf 1117012562409111610) (lf 14966595739) (lf 14966595739)) (node (lf 119311441748119) (lf 891800692518862880) (lf 119311441748119) (lf 119311441748119)) (lf 1007675) (lf 8456093724)) (node (node (lf 12416524455) (lf 1135024762298269782) (lf 12416524455) (lf 12416524455)) (lf 69825498701911) (lf 3506491) (lf 1117019159478976540))) (node (node (node (lf 1384581) (lf 123153758814254) (lf 1384581) (lf 1384581)) (node (lf 1450145) (lf 1022425978204897318) (lf 1450145) (lf 1450145)) (lf 909355) (lf 8925954076)) (node (node (lf 10256632912558071889926) (lf 963882476215304246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 121509793800333) (lf 7969714093854136991758) (lf 121509793800333) (lf 121509793800333)) (lf 1859763) (lf 1135019265209892940)) (node (node (lf 1297054836503805968) (lf 1026932873683042380) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 66526963769429) (lf 972878680488017976) (lf 66526963769429) (lf 66526963769429)) (lf 211114555015264) (lf 117653515976732)) (node (node (lf 11142328842871013457958) (lf 1135043453995942008) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 1008928926708973774) (lf 3391829) (lf 3892756524)))) (node (node (node (node (lf 548875) (lf 1135020364117164076) (lf 548875) (lf 548875)) (node (lf 3557072917) (lf 1130491477332590612) (lf 3557072917) (lf 3557072917)) (lf 123709823844512) (lf 3514795)) (node (node (lf 79174300680324) (lf 8412634130898297126964) (lf 79174300680324) (lf 79174300680324)) (node (lf 98530627489893313900199942) (lf 1022435875957178438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315497005) (lf 8925855788)) (node (node (lf 10805780631) (lf 136347898544182) (lf 10805780631) (lf 10805780631)) (node (lf 1071978770998018190) (lf 8191246162823429537812) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447) (lf 1135043454599921784)) (node (node (lf 88253503491431971867082756) (lf 1008919574685155406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12765696389844703002698) (lf 3277079) (lf 1117004865827602460))) (node (node (node (lf 1597603) (lf 1117019159478976556) (lf 1597603) (lf 1597603)) (node (lf 1515577) (lf 124809334931478) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3391859)) (node (node (lf 5435957261) (lf 9150548929844295155764) (lf 5435957261) (lf 5435957261)) (node (lf 7047028805) (lf 5903624713299868942348) (lf 7047028805) (lf 7047028805)) (lf 16040927409) (lf 98964972404782)) (node (node (lf 18143888236565) (lf 117653516222522) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933972254741) (lf 999920073890840602) (lf 48933972254741) (lf 48933972254741)) (lf 113643491687329514818043960) (lf 8456077340)) (node (node (lf 126455112851590) (lf 126452293746772) (lf 126455112851590) (lf 126455112851590)) (lf 139103322218701) (lf 3211569) (lf 1008923970718318620))) (node (node (node (lf 1368199) (lf 123151745237038) (lf 1368199) (lf 1368199)) (node (lf 3959857197) (lf 138003474546720) (lf 3959857197) (lf 3959857197)) (lf 136904835916005) (lf 3506559)) (node (node (lf 14161191059) (lf 9150620987438333214772) (lf 14161191059) (lf 14161191059)) (node (lf 13758980291) (lf 999876089399083020) (lf 13758980291) (lf 13758980291)) (lf 2056437) (lf 112159112134714)) (node (node (lf 1319055) (lf 1135030259721961530) (lf 1319055) (lf 1319055)) (node (lf 119311441649815) (lf 972865486348484640) (lf 119311441649815) (lf 119311441649815)) (lf 139104664527069) (lf 98961684070428)) (node (node (lf 15637749925) (lf 9298194960918998990938) (lf 15637749925) (lf 15637749925)) (lf 69825364451407) (lf 3227973) (lf 136347898544156))) (node (node (node (lf 1646737) (lf 138546921832494) (lf 1646737) (lf 1646737)) (node (lf 13356277955) (lf 124809335062566) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 112159246352412)) (node (node (lf 118207768879251) (lf 1117005965339246646) (lf 118207768879251) (lf 118207768879251)) (node (lf 1062962225558880396) (lf 5903651739295679725588) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131109) (lf 1135020364855738446)) (node (node (lf 1319065) (lf 1117004866230616140) (lf 1319065) (lf 1319065)) (lf 103972048137830297584074776) (lf 3383707) (lf 138546787041308)) (node (node (lf 1450033) (lf 1022408384273760268) (lf 1450033) (lf 1450033)) (lf 6510338129) (lf 3359063) (lf 8456159276)))) (node (node (node (node (lf 1138821) (lf 8456405036) (lf 1138821) (lf 1138821)) (node (lf 101716973625493) (lf 1022424877485293588) (lf 101716973625493) (lf 101716973625493)) (lf 1892579) (lf 3408231)) (node (node (lf 1171471) (lf 9150512901047276126260) (lf 1171471) (lf 1171471)) (node (lf 127008023109831) (lf 15235514448) (lf 127008023109831) (lf 127008023109831)) (lf 16980484325) (lf 8925954092)) (node (node (lf 14563877013) (lf 963882476215304250) (lf 14563877013) (lf 14563877013)) (node (lf 12396576851988690042896) (lf 990876590483390486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986798679) (lf 3087368220)) (node (node (lf 1026913085091496068) (lf 1117005965742243918) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 104576584825607806998102042) (lf 3178785) (lf 963883575726948380))) (node (node (node (lf 303109) (lf 136347898544172) (lf 303109) (lf 303109)) (node (lf 11511308765289750265880) (lf 1022408385213284378) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 131407277777095) (lf 3252619)) (node (node (lf 9731956877) (lf 8412697181293080428596) (lf 9731956877) (lf 9731956877)) (node (lf 13490512069) (lf 8191020978444014092300) (lf 13490512069) (lf 13490512069)) (lf 130857723297968) (lf 98965106671668)) (node (node (lf 1946378261) (lf 138546787287098) (lf 1946378261) (lf 1946378261)) (node (lf 1761367) (lf 7969732118148251156512) (lf 1761367) (lf 1761367)) (lf 1121531563521933496) (lf 113254932529180)) (node (node (lf 3288670247) (lf 8265123247394833252438) (lf 3288670247) (lf 3288670247)) (lf 1135030266232520908) (lf 3473719) (lf 1117012562409111580))) (node (node (node (lf 79791760605869320014184452) (lf 1117005965339246638) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8389091373) (lf 1022418281489170468) (lf 8389091373) (lf 8389091373)) (lf 136904835915945) (lf 8925855772)) (node (node (lf 46732801187861) (lf 1116991672091082804) (lf 46732801187861) (lf 46732801187861)) (node (lf 14698504387) (lf 7231790287708884205582) (lf 14698504387) (lf 14698504387)) (lf 2056439) (lf 125353251864634)) (node (node (lf 1269911) (lf 1135033558256894010) (lf 1269911) (lf 1269911)) (node (lf 9076798002144061571222) (lf 990910676015448096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105000063196) (lf 1026919677798285340)) (node (node (lf 3154485291) (lf 9298194964217533874272) (lf 3154485291) (lf 3154485291)) (lf 15101321435) (lf 3457357) (lf 98959670804524))) (node (node (node (lf 7379454317793767374980) (lf 918833285130829876) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1613893) (lf 124809335144496) (lf 1613893) (lf 1613893)) (lf 1941707) (lf 9060384796)) (node (node (lf 1253401) (lf 138546787287094) (lf 1253401) (lf 1253401)) (node (lf 1695823) (lf 6789122476433113088020) (lf 1695823) (lf 1695823)) (lf 7852564533) (lf 138547525812308)) (node (node (lf 1843361) (lf 1135020364117213262) (lf 1843361) (lf 1843361)) (lf 123709622509721) (lf 3293449) (lf 5637619740)) (node (node (lf 1450129) (lf 124803965648908) (lf 1450129) (lf 1450129)) (lf 53332287299617) (lf 3178841) (lf 117653516009516)))) (node (node (node (node (lf 1138823) (lf 1135026961187029036) (lf 1138823) (lf 1138823)) (node (lf 1098979476296319140) (lf 1022435872601735188) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57731139018789) (lf 3359083)) (node (node (lf 13892706443) (lf 981883680853753908) (lf 13892706443) (lf 13892706443)) (node (lf 8486466157489772093574) (lf 124809335472216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927759) (lf 119855693643820)) (node (node (lf 7969822190145161576596) (lf 112158642372666) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6107603027) (lf 720660608143589402) (lf 6107603027) (lf 6107603027)) (lf 16712130775) (lf 112155286667292)) (node (node (lf 1368103) (lf 1135024762163740756) (lf 1368103) (lf 1368103)) (lf 9224371956933029675210) (lf 3309861) (lf 1135020364117164060))) (node (node (node (lf 1351813) (lf 98961684070446) (lf 1351813) (lf 1351813)) (node (lf 16711622837) (lf 138003474497562) (lf 16711622837) (lf 16711622837)) (lf 9076843046387410583718) (lf 3187075)) (node (node (lf 11879587985) (lf 8412724202890844700724) (lf 11879587985) (lf 11879587985)) (node (lf 15638012101) (lf 990876589812301836) (lf 15638012101) (lf 15638012101)) (lf 958515) (lf 981883683739484212)) (node (node (lf 2214830093) (lf 1117010363385823290) (lf 2214830093) (lf 2214830093)) (node (lf 52232641372183) (lf 828750297735561248) (lf 52232641372183) (lf 52232641372183)) (lf 2056315) (lf 125351036829724)) (node (node (lf 3825606697) (lf 9298167937122211463254) (lf 3825606697) (lf 3825606697)) (lf 53332690034775) (lf 3277113) (lf 123153758814236))) (node (node (node (lf 1384583) (lf 138546787287086) (lf 1384583) (lf 1384583)) (node (lf 8389042205) (lf 137999715794980) (lf 8389042205) (lf 8389042205)) (lf 16712016041) (lf 98965106622492)) (node (node (lf 83572884127876) (lf 117653516009526) (lf 83572884127876) (lf 83572884127876)) (node (lf 12249124497688531386436) (lf 5903633721598635327502) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056419) (lf 138547391594554)) (node (node (lf 1826967) (lf 1117004865827668044) (lf 1826967) (lf 1826967)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 8523849849) (lf 98964502642716)) (node (node (lf 3288703013) (lf 1035953267077333092) (lf 3288703013) (lf 3288703013)) (lf 122610245099727) (lf 3211601) (lf 1008905279020367916))) (node (node (node (lf 9597722763) (lf 1008905279020417076) (lf 9597722763) (lf 9597722763)) (node (lf 125907840311491) (lf 138003474743352) (lf 125907840311491) (lf 125907840311491)) (lf 1859787) (lf 125353251864604)) (node (node (lf 5972893719) (lf 123153758814262) (lf 5972893719) (lf 5972893719)) (node (lf 52232238784527) (lf 8191075026037589147668) (lf 52232238784527) (lf 52232238784527)) (lf 16712114357) (lf 1135026961925505114)) (node (node (lf 11208532131) (lf 8412679181188222074958) (lf 11208532131) (lf 11208532131)) (lf 136904298930329) (lf 3244303) (lf 125351036928028)) (node (node (lf 3959873587) (lf 1022408384407977998) (lf 3959873587) (lf 3959873587)) (lf 123710025212065) (lf 3342681) (lf 126450682773548))))) (node (node (node (node (node (lf 155655) (lf 1117004865827602476) (lf 155655) (lf 155655)) (node (lf 3825639461) (lf 1130525561790906382) (lf 3825639461) (lf 3825639461)) (lf 1013431976714764448) (lf 3490139)) (node (node (lf 13624369291) (lf 98964502691892) (lf 13624369291) (lf 13624369291)) (node (lf 1026932878649892996) (lf 1022439174357893188) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8389501029) (lf 138547525812252)) (node (node (lf 5972959257) (lf 1135033558256894006) (lf 5972959257) (lf 5972959257)) (node (lf 1071978770998051014) (lf 8191183112428646236180) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8523817079) (lf 1135033558861054054)) (node (node (lf 8338730055520019054755) (lf 9150566958536455831630) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9150593986187843141784) (lf 3277077) (lf 112155823800348))) (node (node (node (lf 1597579) (lf 1117018059967332396) (lf 1597579) (lf 1597579)) (node (lf 31339772796951) (lf 1022425977131155478) (lf 31339772796951) (lf 31339772796951)) (lf 9003074085041039229124) (lf 3285391)) (node (node (lf 3288473615) (lf 98964502904884) (lf 3288473615) (lf 3288473615)) (node (lf 7047028807) (lf 138003609256030) (lf 7047028807) (lf 7047028807)) (lf 1958119) (lf 138547391594540)) (node (node (lf 14698111123) (lf 1117005965339246650) (lf 14698111123) (lf 14698111123)) (node (lf 14698569923) (lf 990893083426488346) (lf 14698569923) (lf 14698569923)) (lf 8121032761) (lf 125351036813340)) (node (node (lf 92370185240710) (lf 1135032458745249876) (lf 92370185240710) (lf 92370185240710)) (lf 123709890977997) (lf 3440943) (lf 138546787287068))) (node (node (node (lf 581639) (lf 138546787041326) (lf 581639) (lf 581639)) (node (lf 1116994424494424216) (lf 124805307826208) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 57731273498665) (lf 3408255)) (node (node (lf 10134659219) (lf 9150611980239078457396) (lf 10134659219) (lf 10134659219)) (node (lf 6107537483) (lf 8191075021639542636556) (lf 6107537483) (lf 6107537483)) (lf 679987) (lf 138547391594550)) (node (node (lf 10805764239) (lf 1135026961187029050) (lf 10805764239) (lf 10805764239)) (node (lf 122610110881991) (lf 7969885240535582031904) (lf 122610110881991) (lf 122610110881991)) (lf 2072827) (lf 98959670804508)) (node (node (lf 15637749927) (lf 9298167939321234718810) (lf 15637749927) (lf 15637749927)) (lf 69825498701903) (lf 3522875) (lf 1135033558256893980))) (node (node (node (lf 1646725) (lf 1135033558256893998) (lf 1646725) (lf 1646725)) (node (lf 12416589985) (lf 124805710479398) (lf 12416589985) (lf 12416589985)) (lf 811083) (lf 3892543495)) (node (node (lf 10256777027746147745798) (lf 1135019264605519926) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 130306960629901) (lf 990879888481452046) (lf 130306960629901) (lf 130306960629901)) (lf 1728691) (lf 1117005965339246597)) (node (node (lf 10625756950164750401552) (lf 9150621000632472748108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 66526426865737) (lf 120960775290960) (lf 66526426865737) (lf 66526426865737)) (lf 3293443) (lf 119852807667740)) (node (node (lf 11142328842871013457934) (lf 1022395190134030348) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1843297) (lf 3424597) (lf 119852807667756)))) (node (node (node (node (lf 286739) (lf 119852807913516) (lf 286739) (lf 286739)) (node (lf 101716973740197) (lf 1022407285298987028) (lf 101716973740197) (lf 101716973740197)) (lf 827491) (lf 3375461)) (node (node (lf 918813498284261508) (lf 9150503893848021368884) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127007486189767) (lf 1022439174492110918) (lf 127007486189767) (lf 127007486189767)) (lf 1941733) (lf 98964972404780)) (node (node (lf 14563877015) (lf 138546921832502) (lf 14563877015) (lf 14563877015)) (node (lf 8781650092016033906830) (lf 972858889278717972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800679) (lf 136348368355448)) (node (node (lf 88255274414891845003001860) (lf 9150611994532729618510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12765696389844703002650) (lf 3326231) (lf 1135019264605519900))) (node (node (node (lf 7158066364012550996100) (lf 1135033558256893996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279119913) (lf 1022439171270885398) (lf 66524279119913) (lf 66524279119913)) (lf 108203214782563847118798918) (lf 3424627)) (node (node (lf 3288604689) (lf 9298122882434240004148) (lf 3288604689) (lf 3288604689)) (node (lf 5973352521) (lf 7231790286609372577804) (lf 5973352521) (lf 5973352521)) (lf 15906709681) (lf 8925954094)) (node (node (lf 18143888236557) (lf 119852807913530) (lf 18143888236557) (lf 18143888236557)) (node (lf 12544308436063486623812) (lf 6789140497428692369440) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136905641238745) (lf 98959536537628)) (node (node (lf 126455045701766) (lf 1135043453861691476) (lf 126455045701766) (lf 126455045701766)) (lf 1135030266232520908) (lf 3260721) (lf 1117010363385823260))) (node (node (node (lf 1630343) (lf 136347495383086) (lf 1630343) (lf 1630343)) (node (lf 3959857181) (lf 1130525562998865952) (lf 3959857181) (lf 3959857181)) (lf 16712016103) (lf 3539327)) (node (node (lf 10403111059) (lf 9298194940028278063156) (lf 10403111059) (lf 10403111059)) (node (lf 14698520779) (lf 8191327223218675843084) (lf 14698520779) (lf 14698520779)) (lf 2007267) (lf 112155286781959)) (node (node (lf 14966595727) (lf 123153758814266) (lf 14966595727) (lf 14966595727)) (node (lf 135804250415255) (lf 120957017128992) (lf 135804250415255) (lf 135804250415255)) (lf 1139548161054703836) (lf 963869282075574300)) (node (node (lf 12416589993) (lf 9298276025712291807322) (lf 12416589993) (lf 12416589993)) (lf 69825364418639) (lf 3342661) (lf 138546921832476))) (node (node (node (lf 1384601) (lf 1116991671687888948) (lf 1384601) (lf 1384601)) (node (lf 13624713411) (lf 1022439172344627238) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 113258623778844)) (node (node (lf 14429659287) (lf 1135020364117164086) (lf 14429659287) (lf 14429659287)) (node (lf 1062970472097464460) (lf 693635711844433940) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121131093) (lf 113258758389838)) (node (node (lf 15100813465) (lf 963883575726997582) (lf 15100813465) (lf 15100813465)) (lf 103972048137830297449857048) (lf 3211529) (lf 8456159260)) (node (node (lf 1369121227842846736) (lf 1022413881831981068) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 53332689952801) (lf 3408215) (lf 112155286781996)))) (node (node (node (node (lf 1204357) (lf 1117010363385823276) (lf 1204357) (lf 1204357)) (node (lf 134702591025317) (lf 1130511268542185492) (lf 134702591025317) (lf 134702591025317)) (lf 1859779) (lf 3424615)) (node (node (lf 9961448974183116652550) (lf 9298086853637220974644) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7896134315035445444742) (lf 16846127184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676941) (lf 9060171820)) (node (node (lf 12416458905) (lf 981896874993221690) (lf 12416458905) (lf 12416458905)) (node (lf 12396644407632502259728) (lf 720658409120333846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647) (lf 98959536521244)) (node (node (lf 8412526037914533249156) (lf 1135020364251758670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 122610379350171) (lf 3244321) (lf 981897974504865820))) (node (node (node (lf 565253) (lf 138546921832492) (lf 565253) (lf 565253)) (node (lf 11511308765289616048152) (lf 1022418280818081818) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076870068535266394310) (lf 3424633)) (node (node (lf 11879456911) (lf 9150566944242804670516) (lf 11879456911) (lf 11879456911)) (node (lf 14564270279) (lf 5903651734897633214476) (lf 14564270279) (lf 14564270279)) (lf 15973843120) (lf 918833288956182580)) (node (node (lf 1946378253) (lf 8456405050) (lf 1946378253) (lf 1946378253)) (node (lf 52232775721031) (lf 747685504442744864) (lf 52232775721031) (lf 52232775721031)) (lf 1121531563521802424) (lf 5637521436)) (node (node (lf 3825541159) (lf 9150566962934502342742) (lf 3825541159) (lf 3825541159)) (lf 138553297944780) (lf 3506487) (lf 1135026961187029020))) (node (node (node (lf 1106053) (lf 1135020364117164078) (lf 1106053) (lf 1106053)) (node (lf 8389091357) (lf 1022424878559035428) (lf 8389091357) (lf 8389091357)) (lf 16712016101) (lf 9060073500)) (node (node (lf 83417800140907063963435012) (lf 1135006070600597556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14698504331) (lf 666610815545278478) (lf 14698504331) (lf 14698504331)) (lf 2023651) (lf 125353386082362)) (node (node (lf 1269903) (lf 1135043453861691450) (lf 1269903) (lf 1269903)) (node (lf 9076770979996205891734) (lf 8191327234213792120864) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800687) (lf 1035926877187244060)) (node (node (lf 3959791659) (lf 9298276029010826690656) (lf 3959791659) (lf 3959791659)) (lf 123710025162959) (lf 3490125) (lf 98959939239980))) (node (node (node (lf 1006739467) (lf 927840484519788596) (lf 1006739467) (lf 1006739467)) (node (lf 55531042086981) (lf 1022424879901212728) (lf 55531042086981) (lf 55531042086981)) (lf 1958115) (lf 117656804573212)) (node (node (lf 1677910037) (lf 1135024762163740726) (lf 1677910037) (lf 1677910037)) (node (lf 44535523139599) (lf 720657309608706068) (lf 44535523139599) (lf 44535523139599)) (lf 7852433461) (lf 1135024762768031830)) (node (node (lf 15100813465) (lf 113258154065998) (lf 15100813465) (lf 15100813465)) (lf 136903762043081) (lf 3195149) (lf 117653516009500)) (node (node (lf 1466419) (lf 124809334849548) (lf 1466419) (lf 1466419)) (lf 6510288929) (lf 3211609) (lf 119852807700524)))) (node (node (node (node (lf 1204359) (lf 119855223881772) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319124) (lf 124809334915092) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 107598678076773038304280644) (lf 3391851)) (node (node (lf 927820697673220230) (lf 1008905279020630068) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8486466157489704943750) (lf 999917871176597592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449927727) (lf 123151745122311)) (node (node (lf 1269787) (lf 113255335444538) (lf 1269787) (lf 1269787)) (node (lf 6107619411) (lf 7969714100451206758426) (lf 6107619411) (lf 6107619411)) (lf 16577781975) (lf 113254932512796)) (node (node (lf 30239724216359) (lf 117656200593492) (lf 30239724216359) (lf 30239724216359)) (lf 9224371956933029675162) (lf 3162407) (lf 113258154016796))) (node (node (node (lf 1613957) (lf 1116991671687872558) (lf 1613957) (lf 1613957)) (node (lf 136901614280873) (lf 1130494776672829472) (lf 136901614280873) (lf 136901614280873)) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 1204243) (lf 8486511179185817124916) (lf 1204243) (lf 1204243)) (node (lf 15638143177) (lf 6789122472035066576908) (lf 15638143177) (lf 15638143177)) (lf 974947) (lf 1026919680013271092)) (node (node (lf 1946329101) (lf 1135024762163740730) (lf 1946329101) (lf 1946329101)) (node (lf 103367511432038939215151174) (lf 7969822190140798730272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1024123) (lf 126450682675228)) (node (node (lf 7046897705) (lf 1008923972731666518) (lf 7046897705) (lf 7046897705)) (lf 53332690034767) (lf 3391803) (lf 1117018059967332380))) (node (node (node (lf 1646727) (lf 1135024762163740718) (lf 1646727) (lf 1646727)) (node (lf 8388976669) (lf 1022435873675477028) (lf 8388976669) (lf 8388976669)) (lf 9150634525732254580904) (lf 8925921308)) (node (node (lf 810731505810817156) (lf 136347495383094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12249124497688531386380) (lf 990876589946519566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056403) (lf 138547525812282)) (node (node (lf 1826959) (lf 112158642438220) (lf 1826959) (lf 1826959)) (node (lf 53332287348821) (lf 8560036937906308562980) (lf 53332287348821) (lf 53332287348821)) (lf 8523849825) (lf 3892756508)) (node (node (lf 26941055082509) (lf 9298276031209849946212) (lf 26941055082509) (lf 26941055082509)) (lf 14967070935) (lf 3244369) (lf 1116991671687872556))) (node (node (node (lf 10403029131) (lf 1026919677798334516) (lf 10403029131) (lf 10403029131)) (node (lf 125907840344261) (lf 1022425980218163268) (lf 125907840344261) (lf 125907840344261)) (lf 2056395) (lf 125353386082332)) (node (node (lf 2214797333) (lf 1117018059967332406) (lf 2214797333) (lf 2214797333)) (node (lf 43435743043599) (lf 6125057704176870785044) (lf 43435743043599) (lf 43435743043599)) (lf 16980549861) (lf 1135030260326170720)) (node (node (lf 11476967587) (lf 9150548944137946316878) (lf 11476967587) (lf 11476967587)) (lf 1117015867454570696) (lf 3260687) (lf 126450682773532)) (node (node (lf 12148170915) (lf 1022413881966198798) (lf 12148170915) (lf 12148170915)) (lf 123710025179297) (lf 3359067) (lf 136347495383084))))))
set_option maxRecDepth 524288 in
private def p16568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ba2b8c6350ae2015218bc3170b332f3c02a441b8d6a1b5c5eb80b7004211e425b844f08ba110446484d5099a148c0fa8bc7171e03d429b835d06f20df408a841b0b3215241d98a7c8837106c27084cd043e066a2ccc54909c21334110898507f202c42dd869f062e1784313859902d11a7e15282a914b62f3452c45bb8836103c2a485bb054a0aa434f820b1156231445988bf063e126c1e585f28d3f285c50c826d050516ee0dc8035062e177c31a85bb0ae208dc02a818b0d3d1ad617a86d717ae02dc0108479096e113c20d88c90a92135423f84cd03ea2f1c5c7853706f20df414e83e510e21ad454c82fb140e027c013807d05060bb437c469797b61a5c29b49898bea162631e8588930b0ecc54b46ed86fa01d235ac54913091a5e08b80bc804311e401084b68d23190431684c88043117420d8261004213842668195043a1a4434b825b0d691a4612882550d2117de0b3836f8dda162a06cc36f01b217dc2c2c63f0b0917e62fc86350b2e05a24c2c3e510e22a424c1c2510ff126063f1825110050dbe155836e82d7165c0b5487190e225ee4bd83bd077e0f044c1497b92f626341e489be92f70f2c1e6897a90e3152443889c912f326141e789b490e31524380870993760f0c4c54701878a0f1c4bc40b788f202dc25b46f9875e2a9a2d9c6390b6518be31c862f09911bd631a85f88af718f42bd46ed8c6a165a297c52f179226e2297c3cb079e262205bc0b709aa13341308536860b18642e140b797ae117418288c90e262f6c29789db016e0eec22789e30a92274c1ae84410dae103c23f847913660c740fa807506f227141f2886d093e17cc14486f48be7145419f85f3085d02de2a489d308fe11e452783bf077a265c4e2830706160de405b8b968a5f2324182871306fa2f1a182cbd7089e117422086d7081e23242a4847f08f20c141be83730a5e1be45e385110a7a11fc23c8049009e1c24184849b0ab62f0437645778c7e15da37cc6f9178d14be1dd852f07960f3437c898100ea180605b830a8a5f0eec37e89b900ea0f3c05b830b13110c165eb845d1192152423f84790a5e271c37e830507760f1c1e2898913720c2c1bc80b700e914be5eb844f119214bc4ea860106f226f41e5850f093625340f6853d1046218c0eb8ba1034223ea300c701178d14be5eb844f078211e423f853d0c020c1646486d708362f5c22e8bdb149e0c14227854908fe11e40d4802d17ba0f9414d86f4860b11745ed8531089e15242918bdd07ca2dbc182815d053600b41368bc701ea0454270852f10e20fe452089fb144628fc5068a45036e0104054822900660aa45cf487189c2133410f8a79145229a452e8a1b041a08a44384bdd86f22f1a527ca9907f2293a5edc119017b02f403a4b6f88fe11e418386f582be0c22300c3c10092013c38483090936143c37682c90ab6191c320860116de1bd25ebc47917ae12ca5ecc25504a21a3a5ebc4cd09aa098429a46d788f21b5c5e9c4570961232623c870588b612c236bc6d704c211e425b46d797a6133426a853508b61b5c382824f04a21f0236bc4790dae12da382c4e108f21334464821f00762f5c3828bc7096d2f5e12a8bd584ae1c9a464c8c904ae1d525e9cbd508ae2f4a5eac4d5099a14cc08d853497a72f4c12284d5099a14dc1be811509c2133410f8bd504a2096c3fd4bd59196157c45e4bd389c213542668951048a14dc08a821f11920934414497d87960f344be4bd18bc60cc236bc6d70daa2f1a5e7c5710c6a177a5e6c26d05352f06325861917812f2e08d807497930f344c04bc783ea07cc03a45f18c7217c25e2c5cb0b8d16d62da86198c5218625e1c295086d176632285d8974f10445d34bc1851610ba16fc48d01120b7a5dfc08904ee0b825dec5990ae715cc02a4bbb892612c25dcc62308d92ede1d4855309a20e722ffc6450bfd2ed625484b0973b01545ce823687071244241437f892215421acc37f00e20e0a1a9c35909b20d4a219c4110865187620a8419035115b62b6861d08d9181e1ec840a8ad715ac3034bb38c8218025d8c2d705aa00ba5c1cb830c012ea65d48648975f105c20c802e975b0c841ef83a48bab18a42ea4b7d875a2df22b4c41108da187c2b485a50c2a191c0f584330602156a5d5c4310b4f169c5d4c6390c2d2dce5b9846c974f0a2c21945f38c3218a42f94ba18ab62e840f24ba588da18143148622974707640fe824a8b5318a42d44ba18b5218a43254b9f846a01545cec5bd0ae7189c2b94225807a07040be81968437086c2698224973701340e181a697330c841cf40cb819a032c2744349807613f4071434386860d24274400d89560b2c2414001801a000419682788a5f117c0cb852f043d036e064811301b52e5e02782b900e9023601c808c8b3718fc2cd4b93809a2e4a5cac1c1009a05f40d54b938356006403a4b918a8e125427f8550971f090c1228074971b031c0704b8b80d20e025c4c5d708da15ac3124b8786360d7c19f4b85824e04a40174b838ad2191a16fc311058a0b7a194c32907492dde20784f509162dda5c0c413084d2dfe2a482cf07452df624c855496f708f410f427d84fa00ba5bcc6470b7f19042df4b778316108a5bac46d0c8e2dce320861e96e3150c5b7c31d0719190e322864286530c9c194802e96db0f0c162828b0605) (ReplayFast.packedGroup 6 0x17642e944238912108a511c2c705c1189603480dc89eb128c31242958956147c14a84368843062c27a8420943711ac1254a198a021542211c2770845285e28f84e8931b12ac4c64a0d8a062e02503c5e50bdd27ee03e802e848713ec12149f38a36271a4eac361065d271e27e823d0a6d16d60d084310b6a08aa315c4a50c5505965de8164937f15c42be407380e601bc1c449bd89fa2dea4ddc0b905d922fe0e281ac8b330c6c45f43158b320c524dac081011918fe167863e93670e9c204498d852a0c1a138c2710501262e27b862e887b02dc20f42438a361134299853506ba090c19f8289086e10f423781a702fa10a214bc26d052d2616244835f09e60c6c13b832f05ba17542f444ed89da0c7c1b086368df30eb437c48c9838e069a45fc361067d22ce24a84ff0a9d22ae15b82b90a6509fe24b827f170121c634886468c6f09dc31b471180560a62383c4430c67122431946378c6e189a381c3ad08111bfe3238bb30c4d1be624c854e8def11d42a746f3883e1bb619785eb0c251bae24c83ab0a9d1b96188860c8daf12642a846d189321552322c347070d190618f82c7071918fe1d3839c8c7b07240cd463985920e3231bc32f0c6b173c301463384ee107a318c1d9049518ae0ea861a8c5309b414d4627858e2dc2312c541174117ce20885f28653152419441e9882207a2310c549176d183624e8b6c835315040d440018556000220fc40f083d035e01980d6831f00d40c7418d806a063213cc03704f1022e018808a81d3010c07440e78086039a075c04301d5039602180e4812f010404b4099808202620d1c04503450a36023828c8bcb19042f245758c8a15d22f6c6450bd9168e31385a28b5f189c2d7457f8c4e15fa2e6c6350b99168631a85a08b1718d42c545eb8c1a17aa2ebc60d0bad186e3148bb88bcf18e431b45cf8c72179a2e4c5c90b9d17f62e485fc8ba317242e8460b8c16186a2cec60b0b39164631f85908b3f18f42cf44c98c6613222e5c631099115d631584c888db1894236456f8c4211b202ac57500a9159e2b780548027159c00945c78b8e172c327853c8497151412543918a860e421cac54307290e362a1838c871f150c1c743938a860e4a210c40f0841108e20784228d8f124c21640218a8e00821bfc54706fd1b0e05d808c8d6b151c5be46b18a922eb234fc5491731036e01d80da8d3701fc04641a7809a069a0d5c04d035506be02681ae8537013c14d429f809e0a7a14cc04f05310a5e0278296853b013c14e41ad809a06b20cac03d03290e862a483a0873f15241cf43a58a920e921cec54907390e8e2a483a28aa7151c2a94091807202420c3c419030d09ce20b827281c300ec07040dd8076037204fc049013d10fe20a843e8c3b00ec5c640f3809603ca047c039011d024e01c809281bf00ec06f40e38076038a214c413085110f620a843c8877105421d4439882a10e221bc415086d064e01e8192833700f40cd4197807a065a0ccc03d03310a0601f8280850b00fc1424283807e0a0a143c03f050d10ae209842a8aab151c2aa45518a8e15422a7c5470a9d106e247841a864b013430e432386460c940174057820600dc02b462d899e135c29946238a3a12a420a844f178514ee28e835509a214da29cc539099614ea30fc37b0dd9185e0968139157918561be840a8c2312a42edc2cb061516ee589813915a115a65888ad905f62c3200dc03b007a109c00d44318822127c28b8430803715a400d4431834210c22b4cbd90d66096c34a44d5882a13522adc2c916e10c36254830c89ab113c28d855a86570cac0ce81ed03c910b625484b68657113c17fc4a7096506a618f83cb071d036631485da80af0cb406c401b8036113c3838441007e106c381840f0076015c00c803d00ca1ac40d4849f05fe1b1c28b81a114a62d6c57f84310c2a19043168427089e1c1c3638517007e106c381840f0d8613d40fc84c906561bca17fc03b007a0bfc3618427847a086a17fc03f08360bfc38141e9893e145c0d08bab03d1006e01e801b084e105438380570032019435881a914a206843634427803600fc20d8703099e135c29a86a7031608f436142ff83161a9a00dc6c7084e132c02b801900ca006c26a870680371c4427e86c3007e106c38184b10d620184032806300ce10b45c9801500ae006c01e84a90dd60a6404f86a703aa122c0c582fe8ab7129c21c44278e22109c5da86ea8a7b15042ad4427884e0f1c1e786ff0dee14741b98532884f00fc20d870300ae006403286a7084e1c1c28d84d5894e069c21c44278916005417a805700c2027c358801900ca10b40d486c700ce006c17a8057085a0a6428781d50942150401e81a105fe07745d042ff8a1e12842a081a115d62d7417f85688837104c27d8457084d02de31486108043008401c803f17ae113c22086d70a9214f423f8479096e0bb405b841b085f1b4412a869a8837106c36682550d31106e01d8039007a00fc27084cd04ee27cc50b8a5903c20834111868e816f07b420786fb0e221b7438386e50a1e126c24482c70d4e1ac40eb846d0c42188c30f86390c52190430b864b0b4a10bc2ad81e705120f3404a83090dd500865eb845d0dae23242a484d508f2133405b84b700421a5c20d81f5178e2e3c29b837d0b7517861ed840a8b770ecc526442f8936)) (q (ReplayFast.packedGroup 6 0xd6262cc31d18b10a0601f803d085506460c88280877f0efc2ad4637863a18da62bc31b18ad0cbe2e7832e941b123c5064c6784da2e02632c47d09d1139e0ff84e698c71164274413382662b1221bc51b086d2dbe1ae8b6e8b47129430d4579824215e221fc04d009e10fa2c6c1a30b4616322bcc31d0af11676208859c96df034c1984a2396de288a630c32f18bf17ac2644b5b87a22d6a4eac31b13a931762e0839308ce18ba62dc31d024231662348c508b3b145431740138b3a004a62bc361066111a62a286030c1218bc5e28469049515e61648392850315e421482bd050116c620885b098ab123430d4a69822629a2629c2c9072909f6281827c8b6306842d84c51863a0b1c1c944978176024a13ec497170209f42144191832200ba627c0810d850a4e0278293005d27464e889950792270a626c543063a1a4213ec19104f9266e283851113350ad624984a90596184418381c1056a0bb2625c07f01212c4e2658b1298931e944ae8089102123ce283851311e52ec622081ed0971139e273820117620e92623c32705aa0e72622c4a907a60c2a621c44308610cae19584d48e730c8439c46218aaa11d43104c418a82128c0ec861b0b86181412584c7072530ae44e82c711112bfe22d8afe8bef03142fb40ed80c603b256cc1d315b118de2798636980304046004c098152302252cc1b314b1172615f85c897330f645cc417387b605ca60ec1d31839300e1698c029743123c5d04c07839206525f7c1c303552e8e2a28ba2838301f4603417d838205f25e0c11114d10ad615a8bc0816b02d45f74297856a0a5a010c473004111661008c2a84ff116413f4c3f82420e4261ecb830a7930ee15f83889797073c5e545b18d2216c41154219822608640654c39832628340ca4c3789f610a261ac4a9096a11d41854287857a0a1a619cc1f01b930c605d869a985f14c41344c2d8aa20ee2615c1ff005d30a616282dc984f134426c8536954f01b45534c25889e14e21d1c2550ef50bae17582ef092e2f02066c11101ba29a406683a29847129c21b4145874605141ce45f38516110c2f9426f850209b41378306811701dc051808a981301ec604416581f20592610c3970765307e011808c983b046c298824686df0dbc0b44283857a0a0a60dc2b90535306608d8531057e0e1260bc0b9011909b613682b50501305615d8380982702b416d808a8bef03e42fb80e6982307345cb434981922ffa00bc017003e01d200ec015003a01d210bc34901b9032e06580dc841f085c10784e8981f01a4036838882cb010c0b243498692032a606c1d308bd302e255843881030204041848298130bec04c4c07816a0232602c48f1769300e1f0839c9803030c10580d697ff045406e4b8b80da2e2a5fec1b302f6063a5fac07b012d086610c8aa0955704ec0988aaa93d304f409889e894ab02145d74a1397ea29541068a1297f702945014a9b9416040c5244a0994122a241548a9a94b3083452c4a1d820e03fc50e452b8ae614ac2de8236884b104c20c842497f302cc0538a0297ef042c06380dc97eb08241038a0e97e700dc01a8a5694130ac41568a8093eb04ec0988a088f1702ac05889f48f131e2c221878897e300cc01b8a14839708540e54bef80fa027a1a3c2b7068d2fb6521812d14712fae09680c300ad2fa608880e297cf032407041cb882610640e54be581f2039a5f1c7a308861e825f0c2bf08bd2f7e04d830a9793292c54a83f51539182e5e4860a97bb11ac1c94197882610640e6819697af18d419846f3891209dc3794bcf87f22a025e6c413082e0a0a305ca4707e6292202ac60b00a90d1e20a8417068e0a6a5e4c3f707f22a4a32cc6590cba01d232ac6550cae01d2550c11301c52a3e4fb8139143d22ae26b84cf1155072e0e5819692f325ec4bc4a2f951e2a8419d8a2e9787133c2a74bc184da0a0a5dec2d3061507160e281aa877b0c7c1de4bb981760bb25dbc2cf074e0e825d6c4b904ce14e25d5c4a7089e12c225dcbc7097312ec23784b8971b13e41bf4b5b86420d420b5c57102d50c0e1628302801b1054006473f859e1ac239ec2d3060d1ce61e8863e8e671d0c20fc731173e0dfc280872f03f6151427f873d0e6e1ad43998277091213e43a08b8d081e2d6c2a683a90e720c742ba860f0e7e107a5cfc4910aa91cfe2208443173e1cfa5d0c44b173f129c2584b9982de0dd42054b938a4a0cba5c6c5070e892df630d85ca82e705cc2054b7b816e18125b8c41f05ba2dbe2eb8612833707340cd4b6d83f215d25adcb6d16de1d0c24a8b5a96df13c439b4b6d8e7a13cc39b4b5b96b628643974b5d893228625adc4f70e6d05f60be81a69627136c10e4aff88ba006c03a40ed8052008c07683228ba3032c57545818ba21602179c2f308ea0baa575c11101b90006000808a95b314c415f845f08561726298848f08bd15e6281842a84f309e42e48578954f01a41c34a9981ca003c0d14a9788de11ec1774a918a02153a53ec6190b9529e60c0819694d3032406e408f80fe023a52ec2d307c20e92212c1c9032d0a1e212828694b70c7c18d89a0877b142c1b183bd067d0c8e191835483cf07640f34629856a18a252cc17b0319294e08a80e2949f103c4384a4586be035418d8330948302e40494a3f816a024a514c4a30a79183618882df0c1a) (ReplayFast.packedGroup 6 0xa0c5dd47db87aa1b42234c46903d2093c3c7c24d0e5911a6234878f03d2095c3ae46d1859e12641d5854e88d311a43c781e911ae1b4445d44698f1e07a428681fd08d21d723c7c78f0ac61d4c0f481750fb6258c12b87b88fb714340fe84690f8307a43dec2550e591e3e0f48b5d0ea31f3c3a5c253106d1cae0e6821a8df3093441b44958a021be2140c49505011c9e625809105ae1ac2390c2c518511c7650b84b8872b16fc5d983948dff0d8c4ce45db89423152181c3110605004e01a801317f90e5650d83948b93103c24485b38a8a128c0ec861a88d30484234456f87b61022234c54509de0c743de442d8dfe14f220fc6f7079a2e0a14bc40b04d210b425c8475131a074c2e441e98ac21d4c20f855d08d20a5c2b784930e8616cc25486c7176a07b422083db0bb602540f482b508961f1a2d9c1d90946157420f87b70a1a07f42a289cd0f3a192c3248647059218642d98c890f8e2e843e0872b081e122c5b9456f883e0a5c2b781750c9f0f6c2e5c3b7081115be2ae841f08d20a5c3db878f0a1a27343ce8647079a2ecc31387a6852f11a420f855d0ac20e2c14b87a688d3094c20f855d0a1a07f438e85cb024215bc35386a9102613bc18e8c5908d220240d481750d8e285c40c456f8e3a172c090841f0aba14340fe856f1746217442b84ef063a11a42bc456f8b9604842e585c50ade15ac327471d84a6107c2ae856107160a5c409464f898a31fa2e5c41f0aba158414b89a08adf107c2ae850d0b822f14327856f13421bdc4ba456f883e158428681fd0a8a13bc14b831d0c5d107e63e85610ea6107c2b785cb049e1c822e5cb9f07521ad45c8874d113a30ac44488a1024212242078c41107915be12682530e99107e1bf84eb0d6a2e4428681fd0a8a107c2b7824f0e4e103c2e5831d16da183c2f18b930e39172e5cf83a90e4515be5cf83a906fe13ac35a8b910a8a15bc2078a0d0ea20c7431785cb0992180c05b85eb17ba2e4c3a54751973e0ea43ed456f8eaa22d462d888c883f2e7c1d486b517220934129874b0eaa1d442b7841e941b1704317831d0fb518861d4862093b72f1432785c50ad60c7c1e5853d08c60e524e6c79d0dee1eda4dcc491085926ce0ba896387aa26ca21ec5cb0a4a10f245cc4a917751bde25083cd0a790e861cf83a109a21bda430c3a907aa05d4204463b89420f3c29e45b5894621822cec15718890a5e2ae82970b3a093c085c10b0e55167608587e08aeb074c25c44e780d601a4123429783fa0a5c2a0850d0ea613bc31d85b507aa05d44d984e70fa62064404872b0aea0c6c1b08825082220a44178503091e129c225896289cf05d41ea89b303fa14340f981f51172139c12983610636150427786850d0e1e3c2058075104a0afc15d8a0d0f81139e1ea8175136608ec129805b00c622e41b085410a1a13bc3a1878f0816045418d81fd104a1f04281821f1742139c3e3811f0b3a321245cc2530f6116d63a981fd0df608b41ea817508120e9c2da875308120e9c11681fd117118ee14b87530c7626e40ba86a90d4e285a4dcc25302ea1a143438a168c771d4c39c83d103fa1bec11689b902ea16d628684ef0fa6202425c840b08820d742da852d105e18ec2538c6d016e18cc41449b98ea61bec116873907a207f40ba88b984a61434277878f0e8612e4205844106ba16d429687c70c76129c63680b70c661f02430c4a110ad1bee0ba8268852f0a5c21dc55d128d0a5e14b855d1172093c3db42978ea615742a086fb0f6e26e44308575081e10444e589cd091e140c2258c050852129c5c0817d052e10ea4b1c42902fa319a37ec41114fa10c237dc1750dfa1bec1ec8861142e317428684ef04d2276c11689630926102c25b835d094e14b44e6863b0c3210c262ec4410971285e1ec8b9908160dc45e349db8a1a13bc134822d081612e41ae852d0c7602dc30c86330862272c22589cc904b103c13b8c60816b02d40b0410b84a609343ad40f3821603ca0c8c48f0a0606423dec46918ba2f723a9c7bd0ea620923dec753129e1ef412b89da918b105450b47538ea623141278c80918b1d4c64584911432231443e475399161dec2488a190ea532061298c8b092228643ee475399021d4a2a7cc870a9d322e2ae8c8a8aeb07f428684ef063618bc2e08ba3026a15d2645c94d19161eea5c9c4ef172532362538c6c98af13bc62b4c71881e31c2633c48f0896319a50bc321142d321e268839c98cf319c21d4c83879a320a34fc321074a321c34f4c898a1a3222645c253104532260d084310a4e08aa182cba3060a10c2643c2cf077132162e08ba298db123c6364bdd82422f741254c55858a3152641c4a10a7a191c5d98c728e0f13bc38341ad838e06b2640c24d0e4931fe233839298fb14041bf48c584b21fe2412c491143223144124bd18a1615d6277831b06c215d45e8456f89120b1c207854109de128c0ec856f0ada149430786328c6b0cc431a838c972709dc5c9863298f71294162856c8b470b242d14c79891e2e02219c49b086531de24b84b698eb0f7c34f419185020642462c7bd04b2231245ec27711791b461d586d098e70f342ad4b83970618e2638cc4d0c8d31be15d838898db112c25a4c6b85960bb255bc13f156d2db62868b6c98532e24614456f858e0c74207848904ee0cbc2b74c698686))) (q (q (ReplayFast.packedGroup 6 0x11dc25848e392aa238c46b49559302096c12a888692970afc2f348f180da01ac2f348eb882a10645f748e988ee11c425b48e789ae133c29b434d882a105c1a6829a91c727840c58836918b02741854325838e0c922cec415082e1672460c4130832301a440ca61083a2a12438c0cf14a9208641083f907ee2d9a410cb5507e62d3a1a9c3d906a51c863a985c08e170f1c302426f857a09ba22ec45b08ba01d221cc4f708711c2618f841e8e0f0adc1834437889e10da328c03d182118fe06a8b08872b0f2c18f89db072a092c32384650a7918de18f8c52893b145424e42d78206152423e82d718c518be2a48c650749189e287853c8be70c744c545e7882a104c22f45c192961704410446d881e1224162846c8bb70b242364391839a06521c7c5ff0c860e441c78463098214f224ec49d174d170e03f802e8b830934460825502060dfc4eb44c7898e13042e386308b7f15944ec835f138516ce4bd87088b5f12742f945a585960c1a2cec2b905310f1e20783c68a0305fc0ed422789260b3c1d382e88207089c28081030b3a243a2d0c31d0de51676081822711c609543f64103820616ec11385010b33256c3c2855984be200a296c5bb11e10206040808c8a07142c2cc443d92b610f448742cd88ea11ec25842b18b7623a2113c1030a0214b42ae832f020616fc2b087530562134411383bb0c7e15642ae8541059a103c280859d12361e0c4288489058a140c400459d844e0ac426883bb0c7e16fc0818541059a14040f4840f0eda239c4238489058a07642b685d3177e1faa296c2b109a2040c2b0875314ba0b4c2ce450383aa2e245df443b91d607a4491434183d223e2158c1030aba040c113834107821d4c1e682b103d20eec281850111de05d4462434182060ac40f4850111f10ac611381030a0216940ba843b079a157449482b10c9d089e081855d044e14042d78102852b07a447a4227852a040c44682270206140426885a111f207a44a34295852a040c446822702061404158832f91de07a44944295863a040c283841e844f040c2ae81030a02089c42381e910a1089e2df81030a0e0b3428084eb09460a541b0831b044e07a4473853d04ee0cbc32442278b7e0a5418d810306c2128c2838541059a103c28084eb0996238429e864b0c9217042f885e70c5e0d042cc8227051214b42208c230efd0a5628082cd020616fc2d9893f0a020b3408185bf0a0e128c29e864b0b820a544aa45c18c3202dc621870711cd0a562df85011236040c28384a30a7a192c05b8541059a103c280863308820a54400892903aa176a2d9c4a30a0e103c0f488e711ee14f4244864b016e16cc3838633058a241c220829511dd16fe08185010aba16be47a81e91269169644681028acb0d943a944fd8c4e18dc3028525016e18ca1e3c48b0c550c4e25084a310910b861698c4485bb094c3f542b18a060f6c15a41f184be1ffa081c10309fa07c439482570ffd07c608184fd04aa097c3c041e783b2168a081c50109fa279427e850112ae140427e890b0a0213f44b189af0e161c34166850309a207f40f3899303e227041f182b1063a273c52e811f0496170c05b82b512d6040c319817508821c72158c1fd0a26140427e88690a820b3420784eb09a218bc2e08ba3023e29744e781210f9507c60fe85130a0213f443484a30a8226bc166840f09d6134418d862f0b8219245d1853d023e0f2c52e89ce83cf07f428985410a0213f44d782cd081e13ac0f389c1063621c431d41e78a26140427e88690946258c2a089af059a103c27582b10a7a1bdc1e389cf13ae159439c865112d61f2c2d7827709120b1463d8b730c1e174c39082e10b4a108c319831305fa02240dd81f103cd0ac60fe8513081e192c32385bf189a2e8c4e7811f0d620b0c16785c912d5040e1dc8c0280ab0b1c18e848904ee150420788810c4e18dc3028603016e175430d85cf0c660b8416e849b066606ec15880ad020601524b1c50109fa20cc0eb895692070d7c4e0488984ae1f32166c503111213f4166882704be1efa462c56f056a0eda450c2d30749227616783a4895f12bc241431785520c5a444c2cd0a06157444442cd8a0614044f0850309fa14044ef82cd111b15843a942cd8a02140c27e89df134e2544166890083530f2c61e81a89113240c2dd895288930c44162898480ab015422448818c4e2dec211485d860e20f615b829a9027123c5e947fd95fe14d23bfc77f107a204c2a887fd0a020964440483d8922204a40fc4f90aa1204e4aa877f04be1ff22d0c3d50c7d13360ba8373081510e61df80d5063a2f5a0e1c1f909ee1a420c1c025005204aa006c4ab0996133421c800d0386060c0d3458b8b16168454c480b8c6609dc5114809863e0f2431c47c1892612da076c05b01d918ee288863a8f231524462442389e6108a219c50f08651e3e2498c6a8c6713cc3194421891610823a8cb9700ea0124186472b84721caa2ddc43d04ae1f0421ec1e90ea207a42488a19087a11a612782530fc510f60f4849114321e3c3ae42cd83d21d4443082cc85e716ec5ac42cd859a095c0f487bd059b07a416687b904a6207a166c31d08d207a428681fd0a8a10f416682f3049e094c3f18c7d106d10f640582530f210bce3e78b910f850b36277840f104a09dc244843c85070bbc1798a97059a) (ReplayFast.packedGroup 6 0x404028898917c9040620a8417066a0cec60d8a7e81ff03fc5218101179e1702080c0ff148603a4007810114fe0f7c1ac8a830aca001450a8bf7144a0cec5e78998820303a4007847708e20f7415c84b081ff054400740f9882610543c440f7800a2fdc50a40e9950a0ecc06bc471099e1542069c0b9011a008c57540c1826228e2059c4711785003e0078a84810b0124042400f801e2a045438005142a135c27184e5099e0fbc1f48a4315060d24059400f800a28540078a4301822f0451c40c1800a285426b84e309ca133c08f80b38c5e02ca05fc0c502b6039a059c47d08e22bac1d8802305da26ec046400f800a2854007809981f201de5fb8a24801f2a1c54080b1000a28540b485950b2e162437a800f15062ffc029c005142a02fc0638a2502b62f92007ca81150e001450a82af00a2056c00780c7144901461b5856506d9003e5438005142a00ec23b847d082a105c19a815b066e289453f804b053e23145d7400794d229da002c8e9000e0014007813f13e1003e1328007000a30c45f6400780a629dc0de81b9034500160298a770202001451280c1001e035c0288006801f014c03b8a76800f03040218a8100a629dc0808033082a105c2c185870b1215cc1508a09054a29fc14d833501d208a41928a62800b2a040298a770202034c01984e5082a133c0258099016616f42c380f7000e280402085670b3603fc52b82210416300406b8a39017e003c0c6818f02a627c40ef8a710eae001411989550885054e20c84170072170a07fc477082611c420c88c1072212d2003c0b30b0e012c0298a770202104c20c800714ae00f44388a390186035c1018198800f02cc2c380ff14e22a0407b80990096014c53b81010066082c60080d71472001c00788710ace00e42cd89f103be063207fc05314ee230452b8c0102a628e207bc0a9016228040a38a42816701440198a810132014c53b81010ae60114531805314ee104c059822514ae082c32d40b381a6139420a84cf172a088204cc2a1055e0a944c68a8280ef080c105807714ad022e0a18a4280ef104c20c819880a723a402980b31402073c4f8807701ee07145318051008a08d45408577006603fc460813914ae022c0d985710b2e15f404c831102cd073e20c8413180e295c07b8585041a1b0c03f8a39018604d406b80ff00a502ce47181c514c603dc2cd81cf14ae02cc4f841cf839e104c20c81948167078452c4051950202cc05480ad00a229c20ddc1bb151103de0e28a6303de289407b82310066011411a856704c208dc53842358542104c20a8235150107be0f7826114e107be0f78237815e0a9a0f7ca63036a08dc2d681ee854f098c521423794c6098453881e3131508d61578a09150614c46064231836606d40d1ca57118229c20adc335082a105c19c833d150620f453f405384ce290a002ca1511d6298c2728415099e08b400288c10342295c110820b0ead0016118800500a6149c0db8413083208d42dc859f034605ec6038a5680a7041407d8a43144a031c5754005800a06dc0228413083208a4512894f02b605545218a011472301c082899d17ea2fcc4df405193e2238c5004005845a135c2098415099e149c11b8a2504520014544853511fe11144824005845a08c411b8a250452149c02980510542135c23b847d099e179c29b811515022614152820314fe00142ce83470c0108de15084d7099e0a9a118c22d09ae133c46082310452289411b82a1054f0a9c54485e70a6e0d3454082a514fd08de4608231045228941328a43133a285452b820b02022fc40db80450ae616f42938236933b02944c5c15b1401110e2218a88854f0a844c582a7131b0d3453f4231942a04040db8a5702f6082c0d1859f0b7208c24c2c1b7084a295c0bd81a30b3e16e44c2898d142a0404118498d884a295c4c281b702f6068c2cf85b90c3a289407d8527046526161018425040e295a293c52712ab148c2f382bf0a522a0a002ca81036e011411985b90b7a167c0d1800502f615cc52b8a09054a00f40e48b9714fd253e11481491449149e2938a8891c701f436148d1814a02bc4ff430f89ae133c29a8537022a1172064c8e9061e133c2388551121e104c4c284e5083207cc3f6819504b6087443940858076106420b8085019200ba444c4e50ffb104c20c84cf0df7301c10e46f98df20974127895a8df31f3c12887848ddf25544ad86f911ad0c3e18784cf08e21bbc429825704a6154441b46ef8f0a1ef426784710aa21f3a328ca35144208a451b430f861e26142728471099e19442a8895b118208744aa46518dc6261426b8471099e154437d826912b6253c0b681710ac61ff44ac430f89ae133c4c288890a6a14dc15f8415083206bc238855111a209a408c814d02e2054418781a113c6095c3e4430f88ee11f44c689fd14de00f432881cd14ca0c3c03a83010ddd234626784710aa2261420a8419035e139420988c1043a23440d088e314a1234620a8831049a2342444c5bb11112636528898509ca104c267821d11c5222623884cf0aa222244f2498b855a0acc54141c5882a10640e243dd882a105c14d83dd05311a5e0e984d7099e1a5c474498588ee11c413084b69303260441b872d04ae200a4c0c98112b6097c3c2498184aa094c3e74975803a02324b5c2bf0bcf07442f3496388e2)) (q (ReplayFast.packedGroup 6 0xf608182610436087c0e48181032900e625384510961005601c8015019900ee01d83f307ee2bda01dcb0f07f22be201cc0eb002a034200dc491096d005600d80150d4e006c00a86dd04a61a1200cc4a907a61cf200ac01518fa1a3c329824f0d29005609280c30032018c00a8c7d04b21afa00ac1250032018c00a8c7d04b21aea00ac1250032018c01c803f18fa00543c7803c802b31f400a82590d71005663e84a30a8200543028c730076039c01ec2590d6d00ee63e803a802b31f4245840f03aa02dc30d85a3002a039c01dc2590d79005600a8061013e00ec01e81070d6e03f40c58b0105ee0432031c1d50186150401c803f0cfa19ac339840f0916039c3c786790cde168c3028c72803304940ea84a30186151c2a0806300c2005400c806500ce1234099867d0ce6124463e840f04ee19640018b770c1e15b463d82c30cde12a40ed84828267094c63e82590d650496031806100ca019c63e86ad0d1a096432a412384ee18fa086c03b007a00fc569841d15a9006e00d842e81d3129c21b401b80361a4c12f865e8037006c2ae855f01d2048c09282550219049601d803d084e2f62091c0650032069c01c803f0db21b4c20d84d5044e1b543bf86cd04ee068434a8ac901121992074c68d04aa1aba00dc12300361af412d869c8037048c00d81f903fa1aca00dc31d0aba048c28984f10a96150401f80e90d5a1b04251841b00361afc2428493081e1adc34782c703aa2df2074c55d04b61a9412d831d00ca00640d3851309e2152c2a0803b007e106c00d84930d321a3407486a104ee06842d882091605048e075810d04aa157436c410d8d4a07a434a41078cd6035435b4101820603fe11e853481fb108431986b681ef12345df405589e60152075c03b007a109a074c4d50d45039e24c8039007e0b3c1d582f081cb083459740d395f604cc59040d18d561a2412c86c4819b1b2c38785bb0dc1030e27f8280817b294c08180ca814707a43b640a18a2e1bf2037c7850e3601bc3c081030e9213e412d878280df01bc2ae87828117313c3e0406f973e13e43c080a109f21e043ba84ff0efa0ea41d687790ee201bc1dd84fc80df13fc1d683a90ef2153427c878100de1dd43be8771176a1e143b983cd09f901be27c87810eea13fc3be84eb08821e14037835d0146022a037c441017a1344265806f06a102f627c87810eea13fc3be84eb0eee0c6c1b086f30ee20eb4050c77b0ac21e12037c44109fe1df420784f90f02040c3a4877509d60a24037877706360d8428586f30ee20eb41d5877b0ef20ef42a185ef0bca1a44102833080df13fc27c82b90a9a1e043ba86690cca1344265806f06aa1e14050845f086a12dc2b087530816043405e40a189f21e1422087810362022c27f877d09f21e04331866709d60ea41d687790ee20c74163848904ee18cc3798b711016183c309836906ce02b42ff85eb0ace0e4c199859100f2030c091406f888213fc3be84f909d60d74050806f1876028e1d483ad0ef216843b840a189f213fc15c854d0f02117c21a8785096e07d43328b9706ea022e2b0877a80fb0ee444e83b280a3014413280a280a30144051808b007201f406840518146022c05080cd183e044427284130832133c02880df0df60342066c0a301160334028826701a32fe44ff80a914e5028e04580850145033604580a1183d028e52380a9038227e2028c0390832105c028408b8116028c0568085148e0534501408b810a27ac04589e7014e09944f7408b810a05344f540858f16022c4718084817f09ac14640af8b1a0392045c08b03822342023c1c5008d029651d812d143d02660988a3a811702bc05589ee808f011c0228a64810b02c45fd407d8832105c024807d005e138c27281470282034203bc68303d21982029ca130cb9003e23b84710bce12da003c70112f100165178005066e0ce45134005951a0cf4515400380062f3415e896280072a140028a1517ee001c51c800f0006290c2008a8307fa2a1c51280fd017e163c2fe80e904c629da003c08b0007001450a805314720d245418003055e2a02001c005142a014c51c83490132001450a808514020294541847708e203dc51280d3000a28540428a01000e17d403b85890006039a003c005142a03a400340778082105420c85f50bf615ec2c4857301d6039c0d880090356025c0cf8a6280a702640078005142a014c1fd8a8115060abc05880cd01d229dc03b8005142a072c5f98a57001e0f9c09885f702ca04040dd40e995062a04157800f07ce001450a847708e214a41b68bf7144a034e08084b0819b003c1f385f880a72a1c02981630816003a029c099001e0f9c0028a1517fe2a0402980b106dd026600280991429030626b84e30096013c1ab4051809227ea007c00f082a105c074838b01822a141cb8a3900a2290c06683e1029e052c14f8a01144a29fc03d80c5024a164c2bf8c091501033600783df01d101460028a1500ee0334541800f01d203041ef805107ba29fc19d87ad07ea2a02028c2a1019a2a0c00780e9150a0e5c51c8415082e2a041fa805107c20a7c16040cd801e03a40028a15022a0f7c1c080ff08ee11c438240c1800a28540608a4301a6003c07480cd072e28e409b89f0819b001450a80c1148603a423e80cc81832a14074800f072e0302028c107018a) (ReplayFast.packedGroup 6 0x1d82198cb8d07650cae34f83b286531cfc1d9417d917e05f2191c4a917bd0ade15b8322844f105411343258952169210fc373043d058e26c816284e31ca438d81e90e3109b6138826d06b50c8e23e8477061501de03b868a85030c8c1408797079e1eaa191c7b30f720f243cf430f93a20c3c1e683cb12fd0c3e4c383cf136d0c2620b841508fa11dc42e41b183622bec0988af0836304ec0d841ff826228f20bec17d035e07fc0a542a3986209aa0b5c23d04d102c6001816b01620a8c54542d1806e00d45b0422984520b42030c0bb00c10bde013883c85e32e341dc40d385ee034a005c0fb001508a609882f0843711c423e82e8832b05040ca821a836304d459040f383620502063c0c701e5002e114800a80db01b4034838485ff0e641d942f78c2e2bc40978ab280af2bdc09f8ac08023015c0088ab715d90bc609e8abc85a32b1409b8b20858327a452542b7868e0b0214ec105173909ae14e826b15f50a7609e813b156509ae09f8ac4840f0adc14e4193881e10444ee40e581ca2bcc1038af480672d445718301168900c6019803700622aba062c19314f20bda03dc2b70c89004e5a08ae3162e2cf458e8b5316662d1459b807b018a081c20e826b00250a6e18682d1053502c601b80b105e10bde20c84e885e30aa40b5420980860bc2072c20901c909f61f8827c85e3010456e42b3837e0aca16bc10308de11e4107842a837b07fc10081b1037a09ca159c2b30a550b5621d8986859711c423e82ec817f0bec6048581017d025e5618137163d015e09e8aaa802304d409b8aac8017078c005400980ae0cb40048011012d0476077811c85870dcc30342c188fa11dc18442bd82320e020b4c12102d10abe1d483a0854f2b8c59b81e316710a8659583f9163d04760b6811c852f0fcc59a429385262cfc1f98b3c85270fe41fb8b64815702ac55880b1155902ae05680ab15ed0a361ab83e30b39013602681c700e90a0e09f813d15f90a061e583cd0f2909f61fc83f716d109e611e8b13043601944e34167914e20541268936803b0f7c1d8400792f6001a00bc01d002e04aa003c00702ce2722125c7fb0fd2092c41581e9171a209a125cbd5105108ce0b68171041506560ff819482f705ec301417782f205dc119820b06f6079a119c17902ee082c5d6420585aa0812116c259100508ae13b86ed084506d614480e8815f112c63c409798260b6c13c400b836a162c2be80970012002c05741f9822a30520e1c513007e15ac1e08541063a0e3423184670a7a070c323403f8abe00fa0cec51b089a13ec29a403f83f200fc0ce8850807f067412581f90782193411984a30a7a144c2888907007e24fc31188ee807f13542a082c902fa23d401f83bf12021c2c3f5419d849607e41e0864d046616ac2a0819d0946076429e84bf0a26144448388f70656188c24285db11dd06760fc864d0782067429e8513108d0676250846104960a0426a819d089e146c0fc85b70a82155c13e8847063e07f411584c9045a13ac29a428183f20f0432682330b8a241c289853d08ca08c43e3424b8ac207e42af890b078219342b081f90abe144c29e84a310d108c60fe8121049507e6248855504622e340fc83c10c9a158442d84a311e614f2118c561046207e42af89ae846307e4118855f11e908c61e0864d04660e2c289853d0dee128c118427f8a3603a422782890a660d7419f42318abe0f9c118427d90ae188c42f4231875e219c22788b910ad07e61f3838b076612442a8810309d62e34118827d063a0f042b081f884fb2e342b088de846312442a88103171a08c42b08121046908de1f383b2846b1ca43ac824d0f0108c6118856107ce0e2c11a855f046e255c05e83ae846f08c42b08b8d18fa220c3c082590ffd07e632685410a2614f423084a3099207e441f423584620f04326877f0467126c313423187820e3c2f185c504621194251849b0942092c25e81f703f6157c2b0823310ce2e3463e88cc8467158418e83e7071608cc1d78869089e08d445c889684671584119423593e62dbc4de423389222e342a88103107d08c61e0864d0b8a0f9c1c5853d0986141c125863103ae0ecc5c687d0844f151c2538382844b068c25b42238122024c0118624844303ac27b831b18bd087627d8457097209fc0d1837d0439087e28e8b5a843b091429c4015802a0c3a106c0150d2d082e00a845c840b005416b41ef802a1c720f3c0150975077e00a8750839f005450b41c9802a2e120dec015052506ee00a827c8363005422c41ab802a0c8a0d4c0150c3d068e00a8bc6833f00541944199802a2e5a017c015005d01d600a8074831f128c0b2418b8342062a0c6c7f1101a095c38f418b893a2ea431d416f82de18520c0c3d7052d05ee2a185f282d314441ca416787ce16ca0b2c511035101162a181e680270114009416389be01920adc4a3098d054e27789d4829f0b2c5ef40bf854602fa0a5c1030439051e08182228283040c10f413389e62092009c17b002504962498282821b005415f81d117b5041e43f82590ef903f646a883504b21f32075c4f71489039e2378475061101de03b866881a32d4457482fb16950336314878e8187040c11040bd89262eaa04fc45305fd019e00a8b8e80cb045405e4063804e00ac0954061802a01d45e581d10a6900fe2478457186d)))) (q (q (q (ReplayFast.packedGroup 6 0x48c43b406785920b1c488402d803200b42114055849e229a016c02d00aa31f4127884280ab2e341278c7d107e07a441c402d90c200b435a805503b2019c2528545171a01ac2bc856b049e2e44158846d18fa232a035cc7d049e22ea033c4911432093c44c405592ee267c4d1819d0ad6015435a895e80ab25dc25281d90a8a11b45c889a8805b1ad443084a303b215145c6824f04a62e44016806700aa0254283806b190631f4454406b80d6081c63e88b4812b2e3463e88b700d622b202acb8d0946076402a8507012a04841638c51085a25f42e48604812b31f44494055861e261c37486e700aa263a033c99b00ce203c090841f079a056a033c97104fe25ba016c8050242063c20e401982de00b4211816907b603340ba895b10a2128c1ed80670efe10244708801076e06840ea82e10032025414481eb0b4e10ca033c935123605d449f831b0a2215041ed84ab17421024205895110020edc1ae84f3026609641698067045607dc4428707070a062408d8115018501ae28883cb085900b6035816f005a0d041c7812108a6128c192816508a100b6211816902ea0b4c1ed834701360b8400c809d081620f40168157033d026e16983db068e12ac5de8307013a026c148828f034a00a40a78a3f08162ffc1ed8bbd02ae00420a7c3a7176e1a6c175406b884605a4035817507b610240a783b680d7108c0ba816908460b9c035829485cf108c0b483db08160b4c1a38323035108fe12782530fc10726081823e834b07240cf406785a605d4255851b087e0f6c185840b060e026c0d4837b0522019c22a82e7181606941f74341939e0d044e9432591ee243c42388f904ff04840c7416f82de095c2cc416f82d2108c12b83db02ea15bc06683b705c2026c14a827e829f12a41ed814f09260d1c0b78aff11710a561ed817508160d1c0b7820b07d5033619282b50c222e840e080cc847f08fc29b41e58a0e144449e4169884605a40f2829512b6251c49f89290c76191c5d98c7312690a560f2842302d20a5443689c5132e274c0ce81210c122f145d1890e852b0a5421a8437033a15ac326863a852b094c40e41e5884605a40f282570ab20a542228511063e157420f8926852b15744a241e58846095c2ac825702d2079449c892111ba144c20f831d1259079612b81690a220794384825f0fed079628883131246212446c831f079614f432586470b5218645d98641071a244423580bd0efe06842188bb103c9090e14a89ae840f09dc23685eb02a505a610381690e96256a0b4c9b3040e15040b4893f1252214448d8511079e0b14470818b126a18ec3bf831b0c9619242e785f10486255c0a98c5704ea09dc06a8951089a2212121c24312a20f1c400416982d2094c3f581e91065114e42381e910d111460f489c0865f0cbc4c9416982d210d6129881882d3093c129818d0fd61f4c3f0818b02d210d2103c9b304ae081c2ac444d820602ba103c20704ff097c2ae87fe840f1134103825f0fe9081e0ba853f0a2211441e782c508a60c6c31d86490be2097412f827f0efe0a2c103427f84fe040c3eb44539096236c0c5863b0efe192c25388130fe60f1c498445184be1fc2226c25f0fdd11162ae893c85630ac44b644438aba23b2217c1fb085d10f629689948877216442a81e9108910de129818c840f0f541038b4b026204ec5948b0d024e2ffc205443584a620ba103c207081510764b081e911c906761e4841c82d3040c2a084150a3608f44f9819d0a6a05a422a854900ca0652217c0d517a105a652d85190b6a14bc0b48929083e251a0b4ca5b0a3207f40b4853d1342272c2798a4e88571e3c31483248847108c1cc442785922e944044423971a1c8220ec1210c6d0fbe0e488a080f7045403d40a5814a292a141ca2916f218c209ccacd162204e45a840a785062b1c09d8ab48017029c00543eb89520d1c166870703cd0fa6081814109b614d2173c4d109b214d2040c2e701010af61b382bc8597000c13a82ca86cb0fa41b2890287d31bfc4d743dd87ba0d941af88ac87bb226c1b188a284fb09f41f443d387ee0f4a13ec27d07b90fa613e8b5707da2d321dec3bd106e158c41a43bd8ac2157c419417f82fe301a14dc29b077a30d214dc4a9061630d4227829a83c32b040f08b3287bb0fcc1f58b5087a70fcc58e43bf87f22caa1dec2b906190ebe5cf882107330e641d7825f04ae1fe21d7c82304a625321d1c8650aba218a1ccc7bb07461c9212dc3af0732096c4c143af918621f412a87dc8733208c126894c872b00dc01a8b308217042c3c143938a22144c3b242b38df2221c12b88d683b7042415941858a02076c0c2814a8723271c26d89bc871f10f44f2438b84be1f5a138c25504e10e2612a825b0e91028e3c180a30f950e0e2b088ac870316fc4cf836306be26c2120c55d0b8108fe120823e86df0dbc1f583f116a90dbe5b583f716b10dae1b587cc837b040c19081bc8107070404880830615028e05187ce86db0db42b185610f9d0db63e5855f0f990dae3c285bb0edd02fe5908b4915ce2d0c05f8b4e86d304546374367857e12e21a6ca9507f2292a1a3c049009e0c3219fc31d0c690cf623a847b096d08fe11f80748677157c33d42fd85fa0be4570433989f20e22194c329077106f60de8790866f11cc23f82ec86671e7c3cd877303d2) (ReplayFast.packedGroup 6 0xdfc04d401d815e0994057800d003a0f640b0804b039d00760578067092e003411480110c3a00740b04067801a1cfc05781f503da03c45c68b91173e1c8431e806b002226d41718081044e0fe4072809500da03f4466883f10de0fb428981d500cd01ae00680bd07760f8c044809504a6041c41d888710ee21ec189848b00d503c600680f102930ca40d840f1801a03c41948228815f0034134809b02da05d40a8814906fe02bc1b38338829f243c486856311f9027e04f81a68273053c09c8868829f15842b1886c828b0cf435841398abe21aa099c40706de1c82096c4b70972129c0d6412b84fa1c8204fc09f035d0496410872081ef0fe41fb812d165503d617f835481e3038c0708069183d03b628e80548017002c59340eb81da03ac55f40ed826204f455c40eb826e2c6a06cc5091211035639f8726819b14741ef8c75064205541aa40bd8c3a2f9c0b040af899613441aa400b962a2b7c592800b164500ce17e8032813702bc04d80f6816f10f449540958fae1f7c2dd87d480ff01fc0c181ab01e204aa045c37906ee01d2044c25901e9020e09b8ac081030204098813b15dd020658e813515ed015607180e114a603b2016c0bb0101003602a800d00590156044805501062e3409c88ac810702245c680550ac2022c0994055811202f402a8083012a2e3445b831f11aa144420f40958112020c02a8b8d003202f44518145171a223c22488c71742233430687de8107006402a806d8ac2221c2dd887280ab02245c68019017a0f9c006806d07ca0d6402a824f126602544a2405587860d8c2858a9f1546158409280b700a901b60448b8d003202f403681451742020c07585e90baa0354066856104b2201a06ac44905be092a066c965123a103c0664083971a059c2a084a10ac224cc4ae8811134a075c16f85d708d901b60448b8d00320f9c1ac80bd00da03540a780eb0bd21754041896705be20b2041c0eb0bd203642ea8561010625a20a7c9ab0ac226b2036c089003202f428a83c3051601b45c6824f1266158449b414581122e3400c83e706b2035205ec0890032003405e8b8d1132158444a40d587560b3c37584d1028a208205ec00d011200645c680bd01aa1584127892a81ab03ac2f18643132a14441e28a2910a902f65c689770ac225ca04ec17b0ab5022600c809d011222bc2af88b08113027400680190112235c44b814f01aa02f4467828b078a14444528b870be219245148840829f003404e8089112e006444888d709420f1406a87e105be174c2ec86e5060606d4467409d813a053c044824f127d022604482b2829f0064159855f029e093c00c83c50a22056c3bf828b02a5056e074828902a701b449a414f801a0064159855f049e24a2092c937129202561af84388113157c00c40838dca0b7c418406d81d6281c5c3400d80320254092800d070622c2006c019029e054c2b083c5001a22dc0368882801b0f9c1f0800d01060d641ee888f01122b3a0a9c469110d053e3ef85610fc504e612c8133902e158440d4125812a096400c80f581ea158412787fe813b006404e80d581aa157c2b088d2813b006412c83bc801b0f8404182d3095215242498611059610ac15a8483013a14042258c8d001a10a2091c2a5062903de12b838a81eb11a411640d591ae158c46a40cd8a8a25b4217895e816f07ec1104095971a006404a855f015f026c11f888481370964127825d100102565c682b281170964458408389520704308808280d70754164854300d613042628b750ded01ae16485430c72107c30284bf0c55019e0d084f48063124c177401980d60064033801900d600c43fa8c7d04b221e2033c80318fa0964443403188460064016806b07b60bd40ba8b8d0e06124425489b918fa2ed42b7840b18ee019c0f9826f057e30641d4835d14a6077c07a8031012a026c045825910f5026e3fb87f30fae0f2c16384ef01aa0cfa04ac9330ffe220c4a2808901aa0f2c55a40318062245c48986cf123221d41e580d5160e04e458580ab045e0c5a035c02d0032108c03583db02ea1c0c24884a918fa102c63b8a5308d231f4127808b04a61f62036c06d049e128c41f408b8796029a036c12102c901ae0358c7d171a01b42dd82530fcd01b612788b680d70f6c1d482d30922153a033c06d02e500b601680190846019c4958941126e01ac4a483c90ab6180c2e785f1171a256462b81530a06035413a828b110e1dfc0818495015e2474276895280d724dc1d483d5188e1b441d0855311660a1448e81270206254c0708123110d019e016801908462e34035808b00ce248449e82c9079a31cc2778605016e31f443c80d5067e14945c8893b08421fd2033c423003200b45c6806b01160c740f2841f124e1ad41b084ef0796019c19f80d518fa21da045c06b03ca24b4384891e80d701ac496893907520f5462386d10742154c4598285122a049c081893b01c2048c43c406b80d6151c1e7809b0636124404a83ad0fb622cc0598945024a250c1b085af0efe129c0454095879e31f404a8945122e21ec16280d518ae17a42f185d50bda140c145877f122e1fdc07b8ba1128502561d483d507422f9c04a409b925e0ea41ea83a10da2154c093810301c202560ba8c4b05e501ae48f892307520f5462383a10da2154c4598285024e2444081892501c2)) (q (ReplayFast.packedGroup 6 0x104c238841911d2301c012814b09620014007807101c5009600f88e90176044c619401f803e0564205401f804a11dc272841308e210644748c07028e009c2588005001e01c400f402789ca051c0028a130e921d1c2dd8758803f0744002824680270b2c004c40b07aa0eda002c009000609d410d80350092001415b8013003e19ec338866d06222a52004c009000a10040204005806a0304027804b0012004c00182750cee001402083fd0436009a020c035002619ec5c686870abe032200fc373003d00d6020800909ae133c01a88e9021a14d2020c4d7099e14dc26b84cf0a66002422d820c803f002400983ff0612010200aca7514da078c5024009808e020c27287fd0012016c00f80df008e109404180090026014a004c04709ae133c041853500120afc0468889084a005402a81150345015600182750436284c1a68054802b011c26b84cf010614d40e8844108e215440048013000609d423e8413082a10940498bb905da005457f808b1426043c47587550eae1d6c3a6874f0e8e13cc29f831b18621cbc32880a104921d22049c08d099e11c4616408d808e135c26780830a6a002415f837d0345020e130804680cf000c01b8a4b053a29ea02ac0030826227c45e888a808f11c423b84b3185e0022020c47d09c60e741408aa4804f000c2098026806b14c44b1400991ce00245c6823d0c16096a013c67f0cea09dc336400989ae133c29b80550c5a0f9c0468471103e1034205800900ce00d4001827508fa0bb40208013006e135c20a8417076e0f441cb8c1b008e02c404185230012019c00181c5004e06cc52f8a0f17d628ca046c62d03a623a412280bb08e211dc38289748107271c0cb400980ce004c29180031492291c0048a0a80cf000c15482ab1525010650e8a9a806b004c2918003010a02ac5248a47001300244f540278026148c00189ed14d6299c0048a108027004c00684e5047a26f426b84cf0a6a01ec1194013801a004c26b84cf01fd004e0338035000609d423e8471004e0bb440f83b900260b02013c041022a0afc26b847708e2133c03d8026810328fc15b4067808214c423b84e508e2003406188c1096d018626b84e30519015611e8aa08083135c4e3800c806b0f9c01a8373003100d600e840301ae00b40018275006a11f423882ed099e135c29b8533076e00ec060821f1156083201ac03506e600ee1f38018806b00741f384d709c6133c299853703a600b405c811703320d4400c402d803a102a013c061096d00964fa8a31026a282a00ec3e707b20062009c4d7099e0d245348536801705740ac808302b20154006810300160074016846f0aa20ca40ac801d00aa002c01684a903820104237800d0206154425684a7084605f424b86c303e6098416c82e5004e00941ac80f5053e30e4149803b006a020406d813100262d1c57280a901d90076006800b02b20074194810300cd0076211835904d202342498159001a040c11d84b7003a129c29080ca811b002c0068103011a0f7c1bf83b4811b108c0ac8055001a040c1bf8a3f04d2024404984b9004a2a9c01d88c90262007410a80bd01a60ef415381dd052d002e0ac80550362002c05d8c33022a0492005c0550382056404680bf09261c84096800a817f01540ac82230361002e005882080f7007c07b400b866a06c4006810300f60da41a180bf042204c400540838a8e15241d98082805b02ec01680928083010c020820902622b6a041c1ff149901b61b3838680ab020c13080fb001a040c1bf8159045203ac036821300aa0da46348337077101b600680fb0106056413080eb029608045ff805580da14a402a85c0810703f411480fb001a040c1bf83b90766124c16782ed06d2020a07ac0f50e4103f607d8a6904d103ee006810306fe0044610826a81ef016c06e40f5870203c62af836481db0bec0914035806e00d4168839507ea2d8a072c4ad095d036e0df81b703722d7a06cc14f0abe158448540d5848624d2040c105010103362b18958810303ec0848b1880ff2a3c525403b87a60a8200ec08100fe00ec1f9801c81071c8402ac06d00aa0f4c1f98082815f00441cb826a812f12dc25c84a708bd02361ac83ae80ff03dc01d406d812e04f40988aba80d70994008401d826a2c7a006c01d04c600740068261183a12e2006c08d0816007403580db001a01fc04680e502aa2e3406c826a80d7003403f806d00d60042036c07f001a023405780ed171a01b2057c07f00220074089824704c215d203fc08d08160034046801d015e1a6c02c84e70a3a0354066807e81ab2e340aa80d8815f003405781b101aa0cc4072c08d0255036628e80f481a72cec1f98b38811b05640a8808c817b04e41d185c0811b02340578010811b05440468b8d015e00341ec8148811b00341ec801d011a046c0398246811b0574006809b07b2019c26584d106ae003404d83d9003a02bc1ef81b1076212641f184e704c202340138088815f2a8400e40958a1a0362044c4b9096e0ae4253829880db0ca4069406b9732038a033c6d70aa2154c1d884750d6101561fc83f7159604bc1df401d803a00340a181590136015405781f303ea102c310837106ea005a02ac01d02b2026c5f38b8d028602bc3908b910c7a30c405383ed07e202240f08094803b00740e0800d029a057c00880550996) (ReplayFast.packedGroup 6 0x2134043855f10a1021e5c6884e80a30f9c02880190125014604d884e808f2fdc02880e301c20d5c0388710807300e425380ae805f023c25c840d03ea07cc025401b86420f4419e83a4801f0dd41b88049001e129c1b9801b005e011a033c55d0f09011e3c0872904aa1f2a00bc37506e201241eb86c7013e172a007c017008e0dd41b8804901620dcc0ba836b001e021c18e841f00ce1b1c04f864e810f1de42dd8766802f011c1b98017005f028c2ae836a802f0c841e8801706ea0dc40248373137231f41d482af0aa622cc623839d0996134c5f0819b0532120404381c706b6061c067802e808f0dcc3e2804707a218841b987cb0f020dcc12a8728808f0dcc3e6850f016610443c0837506e2012405887b5063a05d404a83b70ade011a04ac9b918fa1e6c3ac83cd012902ce1b987cd06ea0dc402480b10e721b1c3da8c830f3502c63d4837300f1027e02489b8802f005c04f4075802e01d2039c01700e5027600b809c810b005c0424083802e020a01bc017006d02be00b82248013005c004401f802e007a045c017011502b600b81bc814b005c079408f802e05da03dc017046501de00b810c80bf005c105405d802e0812002c0170009016e00b81e680b3005c0c8404f802e06ea025c0170351012600b81a2805f00bc00bc04b02ea016402d805d0092017c00b804b07ce01dc00c804b011e01dc027821f014a095c36d404b80f6012c21140a5811e157403dc077011e095c371404b8abe023a024c077009601240b0805b00b2017402f807b014a25d405740a580ee01ec025804902c20074047854b076606c2047c077014a2e3404786de814b02b40528712815b020403b40a58d921b7c0f4870c80ef02943438b8d00ed0296345833b02ea198402480ad0096058408f804f061a19c4345866900ee024c04d80a5079e19da056c0b107b20f6c33b86710d16013c05980ad0d0102ce330868b0316195a058c67b0abe1a2a056c0e90aba1a0a055c121060902a60068092814b07f42898282814300343ac409f86ea0dc40f3403f8a2600fc2b58c3f08d6118c2e3823081370f64266404d892612a402686c680eb0afc3958074804f026c013409d8012101204cc5bb0e8e093438c409583f60272049c74501261cec2af85610e862e343a040938e621ccc12a8714806b255c2b0895a804b00d4012408d82a20232047c25704a61aa2046c01d00162e34006823d02b209a424b83b904510216081851d047a271c29a83790415009e013810a81070dc41ba81a280e70fec004403780120df41bd81a3185e079a004c07300120ea401b87b90ece1de40f48b8d0f69020663e800c806f0024039807f171a01e418e85e1006e107c199407f971a0daa03cc7750ec607a43d24073801a31f400440678ec216ec3b940658b761fb2000c00101c9002e000800a80c3000416b4055800209e2029c00102c501460008064809b0004627404580020862021c001041d00ce0008216805b00042e8401f8a3a0722004c009074e00b400f87b7074e1de412a8722803f00b400f87cf0f4e010c20587cf0f96141c3d3831d0065010e18e82c308161ec4288803387b6107c3ce401f805a010c019840b063a01142ae83d9003e0f6c023c41f0f3501163de8784806700cc3d44043805a00242058043008a08741ec831d09e20eec1ed8393083e1dcc3b087350f3207f46388a28808b1e14249821d17561f0c0c987450f92121c0ec849f07b2150c3d983db084e1e7a021c3bb0f521dd4249821d17561e8439b87a3081e121c251850f0a7a192c02283db0f25010621d8848806f141c289876a806b095c0f840338aba1e92013c3890e36094438b402592ae094c419401f8a0e14443d740159736027a009c3bb0065003e2838094800b05d40f74003854606c2000c963001e000400180130232001400f896b057e01340598013001e001405e814d0029000e012800304ea003c10d4025801e2a740098003006e009c554802517d22fdc1018051145a010c0ed8a7b04ce23a2012c00f004a27dc54e8003143e0cb455480050a4a3122013c00f153a0004009800508e2009c50f8be917ee2a44064872101e2135c271806106a9009e007802513ee000c013800f153a000c196802513ee04fc3c340018002258a013c2db15290006007800304ea00d410d83e70026003c0018a9d055600944fb8a9505b602b418c85df0bba17342bb80270002304c50f8079178228ea013c00f004a27dc0098027178204dc51d4027801e27dc09f8a1e804b2904009c00f0026000c13a8041043600940028413001e01cc0298aa90e422a540018047004e03e413b831105b61e6404089f6808f009c002800308261e3413b87be804f00140128c0f001e009c5254041801e000c13a821b002601540128005001e01cc0298aa9181e292c0238027804e0d240204055801e004c012800500e6014c55484150826000c1568c0f04ea135c27184dd099e26ac4d28881088e031410180050de2003c52580850f4a009c0e5806680a700144a54047882610545f14041801e0262009c00f1792004c012c963004a00d6002847708e225ac25b4027801e0294047807e804b003c206401f800a23c2007c96311d20994474800512d6003c3058013800a1c82007c00f08e211dc00288e912d612c2007c0d702ea004c00f847709ca))) (q (q (ReplayFast.packedGroup 5 0x12e00d89468087006c1db403d83421dfa01ac409067a01dc166401b98fa00d2007c03d0f9d00161e88003013a0dc40078083001a006c09481270692010c26d851f0696026c001873904d2051c002833d181a0a1c025805880870f44001809d001e003402b8083003604a408183710e720c842a4826d00ba02b4002826900862b6202bc08302aa006a01fc05300f900d6006837f020601bc04c8034807b020403f403598fa2e3404082348007099400181430289000e0ba816d02e200d45c6803d001a000c21180b3171a01942af87b703861e9a01ec51d047a271c080808b00ea073401e403582ea015c39085610abe017c1b680b1006a00fc4e7405f98fa003400180790f6a070c3b5405786d6003463e8980809f01ec29c404980be12e201ec09515d5000e0068084800300f400082650006045402482bb057e0b3402780b9092d013e01e82650002000c1a48228807b00a4132803d003a002a01ec0010052099409940018002020411b80290e42099405e4001807a02ec03582610a9200341328029015e049c094839b020600f405d81f3030a05040ca80a502aa000426d805718f2013c00c827b04d900f624b82e505c607d44da80bb001a040c130803d028231e4270800080af029c1f883ed00ad02ee006826501760f9c05ec0090106006205dc0bb18fa099401480af017a0cac1ac40bd84ca00a4057826504fa0e6205dc26506920024014872106920994014827d015f01cc005402f811e026c0178c19017502a604d803a809b0084026408581521d6c042875d0e9207a43a340a98e92095438b40a185f20c0456b4085971a028202ac23d005209a4047807b02e214e404282bc80970c9c139402984ca07d40f9804b017a00a41784047815202ba01fc3c1007d00a6023826104ca07d40f9804b017a030405f802106620b3c02a80290a72115c0bf8000805304540fc8028817b07d40f980bd04ca09840258047018604540fc802914a5030e0f98261017e03065c68026817f065422b83e8817b099441081f503e6108c025c04b01770024206404784c207cc0fa808b0a72017c6128c270a3a021401080bb07c6011c08e40bb81de14ea05cc49305d102ce3b787690abe1db201ac0350abe0332058c0d911f6090447e40af8ebe1db412a8718815302a412b82dc81531f9412f88e08053106c014407780ee100a014c19501ba00a46038094813f07040a68228805b15241cf84d900590256100814a80cb02540328259049a1e12032c6ef100601945c68834812b00343ae40938382305c0b0408782ea0022039c3fd00e50146054805118fa2142028c0510aba214a028c85300a2) (ReplayFast.packedGroup 4 0x2c00e809d001600741f38019000e0dd406e8bf70046024a005c007003e031c005802102c200c41f2804d003e00840638161000e002c01883e50846125c254805718ee024407382f7104100c600382230a922dfc26c8053007d00860e080068017002c0e08160803f019c006851d0042007c0194007800e08a2016c01d0811001e003802d0062007401a402d80060124014c0670052013a003c22902ea000c033809f011a0994016829b000e2b4409b8b2c805b0034081808d0059017e1a9805306b50166007805f04be094c02c4069815e0114006406780ea22340124005800a003a02bc44f0971004e00980d0807b07a401e405580020602028c00104d101160b580018002003a01fc045184d00f601e8050805f05c40ba8265023200fa014c23d001900161f380050031003e017872d001e00a2017c02f005209c4037401f80e201a41bc801e805f0154013402980da108c02b8067006e00bc02b802904d2019e02b806d011e108a02bc78100ce015a036c7850abe015a007c255001d01260248179171501260ba804880370d2400d404984ca044401fc04900d9006e00d803e80eb006c4c040478036011a037c01b0145009600d8024804f006c013406b80360cba032c01b01a9017e00d818c80bb006c03e4059803624a202bc01b0f05)) (q (ReplayFast.packedGroup 3 0xd2401b806303060054000805b0072022422080190026011c03a8025027600f42b480a11609002e0ab80078022002c0068007000600bc1c880668023002c006804500cd002e006800701520074002803b0002000c0d8801100aa014404e8043016a08e41b8849305ca1f041a7834500c2025a003c0070016005c0434019808202dc03582d50032157449380ab13210066221806a802f011c003800b0802007401d8bf7000a005c5ff802b0002010c249808900be1414054802500b201d42ae81e900ca320c025400b80160034003801b00ba13644e380668017001c0a88068800f001c0058003005e00a2005c175000f) (ReplayFast.packedGroup 1 0x78003004e01140004003804e05d4001802f00ce08f4027400180ce001c01680050076010c039800b0c22124c5cc800906e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16568 : (runProg 6 (evenMask 217) (s16568,get4 s16568 0) p16568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h64 h78 h79 h86 h95 h96 h104 h106 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5113 u86 86) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1271 121),Z6070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2493,Z3735⟩,⟨⟨(R u65 Z207 65),(R Z5335 u93 93),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1760 u106 106),(R Z6606 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2751 117),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z5497 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1995,(R Z7089 u104 104),Z1995,Z1995⟩,(R u121 Z2979 121),Z4668⟩,⟨⟨(R u65 Z845 65),Z5723,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2290 u106 106),Z3390,(R (R Z4823 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5175 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1338,Z6170,Z1338,Z1338⟩,Z2582,Z3805⟩,⟨⟨Z334,(R Z5376 u106 106),Z334,Z334⟩,⟨Z1818,Z6678,Z1818,Z1818⟩,(R u53 Z2820 53),(R Z4166 u86 86)⟩,⟨⟨Z609,(R Z5533 u93 93),Z609,Z609⟩,⟨(R u121 Z2121 121),(R Z7303 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3050 u91 91) u127 127),(R (R (R Z4758 u78 78) u86 86) u106 106)⟩,⟨⟨Z935,(R Z5766 u106 106),Z935,Z935⟩,Z2345,Z3501,(R (R Z4862 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5206 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1436,Z6308,Z1436,Z1436⟩,Z2666,Z3875⟩,⟨⟨(R u1 Z389 1),Z5400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1865 u104 104),(R Z6787 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u57 Z2921 57),Z4302⟩,⟨⟨(R u79 Z733 79),(R (R Z5558 u93 93) u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z2212,(R Z7462 u104 104),Z2212,Z2212⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4781 u78 78) u87 87)⟩,⟨⟨(R u68 Z999 68),Z5814,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2404,Z3593,(R Z4892 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5290 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z6386 u46 46),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u53 Z2726 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5429 u91 91) u93 93),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1949 u46 46),Z6939,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2941 121),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u79 Z753 79),Z5677,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2245,(R Z7540 u104 104),Z2245,Z2245⟩,(R u64 Z3270 64),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨(R u30 Z1093 30),(R Z5862 u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u79 Z2442 79),Z3692,(R Z5086 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5136 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1300 30),Z6106,(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R (R Z2504 u104 104) u128 128),Z3741⟩,⟨⟨Z248,(R Z5353 u106 106),Z248,Z248⟩,⟨Z1765,Z6622,Z1765,Z1765⟩,(R u53 Z2759 53),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u4 Z566 4),(R (R Z5502 u91 91) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z2026 u104 104),(R Z7148 u46 46),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z3001 57),Z4704⟩,⟨⟨Z864,Z5730,Z864,Z864⟩,(R Z2294 u106 106),Z3422,(R Z4843 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5181 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,(R Z6212 u104 104),Z1349,Z1349⟩,Z2608,Z3830⟩,⟨⟨(R u4 Z341 4),Z5382,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1831 4),(R Z6694 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4184 u86 86)⟩,⟨⟨(R u79 Z640 79),(R Z5540 u93 93),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u121 Z2128 121),Z7380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3071 64),(R (R Z4765 u78 78) u86 86)⟩,⟨⟨(R Z966 u87 87),(R (R Z5778 u106 106) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,Z2377,Z3540,(R (R (R Z4867 u78 78) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5224 u87 87) u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1453 30),Z6330,(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R Z2691 u56 56),Z3883⟩,⟨⟨(R u65 Z418 65),Z5406,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u53 Z1885 53),Z6810,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2929 57),(R Z4364 u91 91)⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R Z5565 u93 93) u127 127),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z2221,(R Z7470 u46 46),Z2221,Z2221⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4785 u78 78) u93 93)⟩,⟨⟨(R u68 Z1008 68),(R Z5822 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2412,Z3613,(R (R Z4897 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5310 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6428 u104 104),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u53 Z2732 53),(R (R Z3996 u78 78) u93 93)⟩,⟨⟨Z517,(R (R Z5453 u91 91) u127 127),Z517,Z517⟩,⟨(R Z1971 u104 104),Z6943,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2945 121),Z4543⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5701 u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2258,(R Z7834 u104 104),Z2258,Z2258⟩,Z3331,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨(R Z1154 u31 31),Z5966,(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2459,Z3712,(R (R Z5096 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5154 u86 86) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1317,Z6118,Z1317,Z1317⟩,(R u57 (R u53 Z2518 53) 57),Z3780⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z5361,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1803,Z6644,Z1803,Z1803⟩,(R u120 (R u117 Z2781 117) 120),(R Z4128 u86 86)⟩,⟨⟨(R u68 Z583 68),(R Z5521 u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2032,(R Z7160 u104 104),Z2032,Z2032⟩,(R u57 Z3011 57),(R Z4730 u127 127)⟩,⟨⟨Z899,Z5744,Z899,Z899⟩,(R Z2319 u46 46),Z3443,(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5186 u86 86) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1415 u32 32),Z6234,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2635,Z3839⟩,⟨⟨(R u4 Z352 4),(R Z5389 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1837 4),(R Z6742 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z4246 u87 87)⟩,⟨⟨(R u30 Z655 30),(R (R Z5545 u93 93) u106 106),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z2159 u46 46),Z7403,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3098,(R (R (R Z4770 u78 78) u87 87) u93 93)⟩,⟨⟨Z970,(R (R Z5787 u106 106) u127 127),Z970,Z970⟩,(R (R Z2396 u78 78) u106 106),Z3574,(R Z4874 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5233 u87 87) u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1507 30),Z6350,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u120 Z2698 120),Z3890⟩,⟨⟨Z436,(R Z5411 u127 127),Z436,Z436⟩,⟨(R u117 Z1909 117),(R Z6878 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2933 121),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z5575 u93 93),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z2236,(R Z7476 u104 104),Z2236,Z2236⟩,(R (R Z3206 u94 94) u128 128),(R Z4791 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5836 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2428,Z3651,(R (R Z5070 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5325 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u65 Z1694 65),Z6462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),(R Z4008 u78 78)⟩,⟨⟨(R u79 Z532 79),(R (R Z5463 u91 91) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1975,(R Z7064 u46 46),Z1975,Z1975⟩,(R u57 Z2952 57),(R Z4579 u106 106)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5709 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2273,Z3353,(R (R Z4814 u78 78) u93 93)⟩,⟨⟨(R (R Z1208 u32 32) u56 56),Z5998,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u64 Z2464 64),Z3719,(R (R Z5104 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5163 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1330,Z6144,Z1330,Z1330⟩,(R u121 (R u117 Z2551 117) 121),Z3789⟩,⟨⟨(R Z303 u15 15),(R Z5372 u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1814,(R Z6664 u104 104),Z1814,Z1814⟩,(R u117 Z2787 117),(R Z4142 u86 86)⟩,⟨⟨(R u68 Z590 68),(R Z5529 u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z2056 u56 56),Z7197,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3015 57),(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R Z915 u86 86),(R Z5754 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2328,Z3472,(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5193 u87 87) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1431 96),Z6262,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2661,Z3861⟩,⟨⟨(R u68 Z371 68),Z5395,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u68 Z1854 68),Z6768,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R u120 (R Z2910 u104 104) 120) u128 128),Z4270⟩,⟨⟨Z663,(R Z5551 u93 93),Z663,Z663⟩,⟨Z2196,(R Z7428 u104 104),Z2196,Z2196⟩,(R Z3103 u128 128),(R (R Z4776 u78 78) u87 87)⟩,⟨⟨(R u4 Z984 4),Z5794,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2400 u78 78) u106 106),Z3581,(R (R Z4882 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5267 u87 87) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1517 30),Z6372,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u120 Z2704 120),(R Z3986 u78 78)⟩,⟨⟨Z462,(R (R Z5420 u91 91) u93 93),Z462,Z462⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R u121 Z2937 121),(R Z4410 u93 93)⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z5585 u93 93) u127 127),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨Z2240,(R Z7483 u46 46),Z2240,Z2240⟩,(R u64 Z3219 64),(R Z4796 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5851 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u79 Z2434 79),Z3680,(R Z5079 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5331 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1734,(R Z6512 u104 104),Z1734,Z1734⟩,(R u117 Z2743 117),(R Z4018 u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z5486 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1982,Z7077,Z1982,Z1982⟩,(R u121 Z2973 121),Z4616⟩,⟨⟨(R u96 Z804 96),Z5717,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2278,Z3380,(R (R Z4818 u78 78) u93 93)⟩,⟨⟨(R u57 Z1239 57),Z6042,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u64 Z2474 64),Z3727,(R (R Z5108 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5114 u86 86) u93 93) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R Z6078 u104 104),Z1288,Z1288⟩,(R (R Z2501 u104 104) u128 128),Z3737⟩,⟨⟨(R u65 Z208 65),(R Z5337 u93 93),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1762 u106 106),Z6610,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2752 117),(R Z4040 u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R Z5498 u91 91) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1998,Z7099,Z1998,Z1998⟩,(R u121 Z2981 121),Z4686⟩,⟨⟨(R u65 Z849 65),(R Z5724 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2291 u106 106),Z3412,(R (R Z4824 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5176 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1339 u94 94),Z6176,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2585,Z3806⟩,⟨⟨(R u4 Z335 4),(R Z5379 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u4 Z1822 4),Z6679,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2821 53),(R Z4170 u86 86)⟩,⟨⟨(R Z620 u15 15),(R Z5534 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u121 Z2123 121),(R Z7328 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3052,(R (R Z4760 u78 78) u86 86)⟩,⟨⟨Z938,(R (R Z5767 u106 106) u127 127),Z938,Z938⟩,Z2346,Z3503,(R (R Z4863 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5207 u87 87) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1438 96),Z6318,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2668,Z3880⟩,⟨⟨(R u1 Z392 1),Z5401,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,(R u57 Z2922 57),Z4306⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z5560 u93 93),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨Z2216,(R Z7464 u46 46),Z2216,Z2216⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4782 u78 78) u87 87)⟩,⟨⟨(R u68 Z1002 68),(R Z5815 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2406,Z3594,(R (R Z4893 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5296 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6418,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u53 Z2728 53),(R (R Z3993 u78 78) u93 93)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5430 u91 91) u93 93) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1959,(R Z6940 u104 104),Z1959,Z1959⟩,(R u121 Z2942 121),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z758,Z5685,Z758,Z758⟩,⟨Z2248,Z7541,Z2248,Z2248⟩,(R u64 Z3276 64),(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨Z1135,(R Z5868 u127 127),Z1135,Z1135⟩,(R u79 Z2445 79),Z3707,(R (R Z5087 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5137 u86 86) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1302,Z6110,Z1302,Z1302⟩,(R (R Z2505 u104 104) u128 128),Z3756⟩,⟨⟨Z250,Z5356,Z250,Z250⟩,⟨Z1782,(R Z6630 u104 104),Z1782,Z1782⟩,(R u53 Z2760 53),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z574 68),(R Z5506 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z2027 u104 104),Z7149,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u57 Z3002 57),Z4722⟩,⟨⟨Z882,(R Z5731 u127 127),Z882,Z882⟩,Z2295,Z3425,(R Z4844 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5182 u86 86) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u31 31),Z6214,(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2611,Z3833⟩,⟨⟨(R u4 Z345 4),Z5383,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1833 4),Z6732,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2844 117),(R (R Z4186 u86 86) u127 127)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5541 u93 93) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z2145,(R Z7383 u104 104),Z2145,Z2145⟩,Z3072,(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R Z967 u91 91),(R Z5780 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2382,Z3542,(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5225 u87 87) u93 93) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1473 u31 31),(R Z6334 u46 46),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u120 Z2693 120),Z3884⟩,⟨⟨(R u65 Z421 65),(R Z5407 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u117 Z1900 117),(R Z6869 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2930 121),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u79 Z738 79),(R Z5569 u93 93),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2223,Z7471,Z2223,Z2223⟩,Z3158,(R Z4787 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z5826,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2413,Z3620,(R Z4901 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5311 u87 87) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),(R Z4002 u78 78)⟩,⟨⟨(R Z518 u15 15),(R Z5456 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1972 u104 104),Z6946,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2946,Z4546⟩,⟨⟨(R Z784 u32 32),Z5705,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2264,(R Z7843 u46 46),Z2264,Z2264⟩,Z3337,(R (R Z4810 u78 78) u91 91)⟩,⟨⟨(R Z1155 u31 31),Z5970,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u64 Z2460 64),Z3713,(R (R Z5100 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5155 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,Z6126,Z1322,Z1322⟩,(R u121 (R u117 Z2538 117) 121),Z3782⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5365,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1805,(R Z6654 u104 104),Z1805,Z1805⟩,(R u120 (R u117 Z2782 117) 120),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z5522 u93 93) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2034,(R Z7167 u46 46),Z2034,Z2034⟩,(R u57 Z3012 57),(R Z4732 u127 127)⟩,⟨⟨(R Z911 u86 86),Z5750,(R Z911 u86 86),(R Z911 u86 86)⟩,(R Z2320 u46 46),Z3446,(R (R Z4849 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5190 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1418,Z6238,Z1418,Z1418⟩,Z2639,Z3840⟩,⟨⟨(R u4 Z353 4),Z5390,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1838 4),(R Z6744 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R u120 Z2907 120) u128 128),(R Z4258 u93 93)⟩,⟨⟨Z657,(R (R Z5548 u93 93) u106 106),Z657,Z657⟩,⟨(R Z2161 u46 46),(R Z7405 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3099 u128 128),(R (R Z4772 u78 78) u87 87)⟩,⟨⟨(R u4 Z973 4),(R (R Z5788 u106 106) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2397 u78 78) u106 106),Z3575,(R (R Z4875 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u30 Z1508 30),Z6351,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u120 Z2699 120),(R (R Z3978 u78 78) u86 86)⟩,⟨⟨Z440,Z5415,Z440,Z440⟩,⟨(R u117 Z1911 117),Z6887,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2934 121),(R Z4394 u93 93)⟩,⟨⟨(R u79 Z742 79),(R (R Z5576 u93 93) u127 127),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2237,(R Z7477 u104 104),Z2237,Z2237⟩,(R (R Z3207 u94 94) u128 128),(R Z4792 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z5837 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2429,Z3671,(R (R Z5071 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5326 u91 91) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1706,(R Z6470 u104 104),Z1706,Z1706⟩,(R u117 Z2739 117),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R Z543 u91 91),(R (R Z5470 u91 91) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1976 u104 104),Z7068,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2954 57),(R Z4582 u106 106)⟩,⟨⟨(R u79 Z793 79),(R Z5714 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2274,Z3355,(R (R Z4815 u78 78) u93 93)⟩,⟨⟨(R u120 (R u96 Z1226 96) 120),Z6000,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,(R u64 Z2471 64),Z3721,(R (R (R Z5105 u86 86) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5164 u86 86) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1335 u94 94),(R Z6148 u104 104),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2560,Z3799⟩,⟨⟨(R u79 Z316 79),(R Z5373 u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1815,(R Z6666 u104 104),Z1815,Z1815⟩,(R u53 Z2817 53),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u68 Z592 68),(R Z5530 u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u57 Z2086 57),Z7296,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3027 121),(R (R (R Z4754 u78 78) u86 86) u93 93)⟩,⟨⟨(R Z916 u86 86),(R Z5758 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,Z2330,Z3489,(R Z4856 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5194 u87 87) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1432 96),(R Z6278 u46 46),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2662,Z3862⟩,⟨⟨(R u68 Z372 68),(R Z5396 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1859 68),Z6774,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z4274 u106 106)⟩,⟨⟨(R u30 Z664 30),(R Z5553 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z2198,Z7429,Z2198,Z2198⟩,(R Z3104 u128 128),(R (R Z4777 u78 78) u87 87)⟩,⟨⟨(R u4 Z986 4),(R Z5795 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2401,Z3583,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5274 u87 87) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1518 30),Z6376,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u120 Z2709 120),(R Z3987 u78 78)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5421 u91 91) u93 93) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1937,Z6901,Z1937,Z1937⟩,(R u121 Z2938 121),(R Z4412 u93 93)⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z5586 u93 93) u127 127),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨Z2241,Z7493,Z2241,Z2241⟩,(R Z3237 u31 31),(R Z4797 u78 78)⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5852 u127 127),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,(R u79 Z2436 79),Z3684,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5332 u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1741,(R Z6518 u46 46),Z1741,Z1741⟩,(R u117 Z2744 117),(R Z4024 u78 78)⟩,⟨⟨(R u4 Z554 4),(R Z5492 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1984,(R Z7078 u46 46),Z1984,Z1984⟩,(R u121 Z2974 121),Z4642⟩,⟨⟨(R u1 Z814 1),Z5718,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2285,Z3382,(R (R Z4819 u78 78) u93 93)⟩,⟨⟨(R u57 Z1242 57),Z6044,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2481,Z3729,(R (R Z5109 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5130 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1294 30),(R Z6086 u46 46),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R Z2502 u104 104),Z3738⟩,⟨⟨(R u65 Z212 65),(R Z5338 u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1763 u106 106),(R Z6614 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2753,(R Z4042 u78 78)⟩,⟨⟨(R u4 Z563 4),(R Z5500 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2021,Z7100,Z2021,Z2021⟩,Z2999,Z4688⟩,⟨⟨(R u65 Z854 65),Z5725,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2292 u106 106),Z3413,(R (R (R Z4825 u78 78) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5177 u86 86) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1340 u94 94),Z6202,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2602,Z3808⟩,⟨⟨(R u4 Z339 4),(R Z5380 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u4 Z1825 4),(R Z6690 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2822 53),(R Z4178 u86 86)⟩,⟨⟨(R Z621 u15 15),(R Z5536 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u121 Z2125 121),(R Z7339 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3069 64),(R (R Z4761 u78 78) u86 86)⟩,⟨⟨Z947,(R Z5776 u106 106),Z947,Z947⟩,Z2347,Z3538,(R (R Z4865 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5211 u87 87) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1439 96),Z6320,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2669,Z3881⟩,⟨⟨(R u1 Z398 1),(R Z5402 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u53 Z1874 53),(R Z6789 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2926 57),(R Z4310 u127 127)⟩,⟨⟨(R u79 Z735 79),(R Z5563 u93 93),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2219,(R Z7468 u104 104),Z2219,Z2219⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4783 u78 78) u87 87) u127 127)⟩,⟨⟨(R u68 Z1004 68),(R Z5816 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2407,Z3595,(R Z4895 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5297 u87 87) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6422,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u53 Z2729 53),(R (R Z3994 u78 78) u93 93)⟩,⟨⟨(R Z514 u15 15),(R Z5445 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1968,Z6941,Z1968,Z1968⟩,(R u121 Z2943 121),Z4506⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5697 u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2254,(R Z7718 u104 104),Z2254,Z2254⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R Z1151 u31 31),(R Z5872 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R Z2448 u127 127),Z3708,(R (R (R Z5088 u86 86) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5146 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1305 30),Z6112,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2506 u104 104) u128 128),Z3763⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z5357,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1787,Z6634,Z1787,Z1787⟩,(R u53 Z2763 53),(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u68 Z577 68),(R (R Z5507 u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z2028 u104 104),Z7155,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u57 Z3003 57),Z4724⟩,⟨⟨Z885,(R Z5737 u127 127),Z885,Z885⟩,(R Z2316 u46 46),Z3427,(R Z4846 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5184 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1394,(R Z6218 u46 46),Z1394,Z1394⟩,Z2613,Z3835⟩,⟨⟨(R u4 Z347 4),Z5387,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u4 Z1834 4),Z6733,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2892 120),(R Z4190 u87 87)⟩,⟨⟨Z653,(R (R Z5542 u93 93) u106 106),Z653,Z653⟩,⟨Z2151,(R Z7392 u46 46),Z2151,Z2151⟩,Z3076,(R (R (R Z4767 u78 78) u86 86) u127 127)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5782 u106 106) u127 127),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2388,Z3546,(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5228 u87 87) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1505 30),(R Z6336 u46 46),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2694,Z3885⟩,⟨⟨(R u65 Z422 65),Z5409,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u117 Z1903 117),(R Z6871 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2931 121),(R Z4374 u93 93)⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z5570 u93 93),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z2224,(R Z7474 u104 104),Z2224,Z2224⟩,Z3201,(R (R Z4789 u78 78) u106 106)⟩,⟨⟨(R u68 Z1012 68),Z5830,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2415,Z3635,(R (R Z4902 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5312 u87 87) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u65 Z1689 65),(R Z6434 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),(R Z4004 u78 78)⟩,⟨⟨Z523,(R Z5461 u91 91),Z523,Z523⟩,⟨(R Z1973 u104 104),Z7053,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2948 57),Z4548⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5706 u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2267,Z3341,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z1182,Z5978,Z1182,Z1182⟩,(R u64 Z2462 64),Z3716,(R (R (R Z5101 u86 86) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1328,Z6138,Z1328,Z1328⟩,(R u121 (R u117 Z2544 117) 121),Z3786⟩,⟨⟨Z281,Z5370,Z281,Z281⟩,⟨Z1808,(R (R Z6658 u46 46) u104 104),Z1808,Z1808⟩,(R u117 Z2784 117),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R u68 Z587 68),(R Z5523 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z2053 u56 56),(R Z7184 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3013 57),(R (R (R Z4751 u78 78) u86 86) u87 87)⟩,⟨⟨(R Z913 u86 86),(R Z5751 u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2321,Z3469,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5191 u86 86) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1419 u32 32),Z6242,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2645,Z3854⟩,⟨⟨(R u68 Z361 68),Z5391,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u68 Z1848 68),Z6745,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R Z2908 u104 104) 120),(R Z4260 u93 93)⟩,⟨⟨(R u30 Z658 30),(R (R Z5549 u93 93) u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z2189,Z7406,Z2189,Z2189⟩,(R Z3100 u128 128),(R (R Z4773 u78 78) u87 87)⟩,⟨⟨(R u4 Z976 4),Z5789,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2398 u78 78),Z3577,(R Z4880 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5265 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1509 30),Z6358,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2701,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z459,(R Z5416 u127 127),Z459,Z459⟩,⟨(R u117 Z1914 117),Z6893,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2935 121),(R Z4398 u93 93)⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z5579 u93 93),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z2238,(R Z7479 u46 46),Z2238,Z2238⟩,(R (R Z3208 u94 94) u128 128),(R Z4793 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z5845,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u79 Z2431 79),Z3675,(R (R Z5073 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5328 u93 93),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1712,(R Z6478 u46 46),Z1712,Z1712⟩,(R u117 Z2740 117),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨Z546,(R (R Z5471 u91 91) u106 106),Z546,Z546⟩,⟨Z1977,Z7071,Z1977,Z1977⟩,(R u57 Z2955 57),(R Z4584 u106 106)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5715 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2275,Z3357,(R (R (R Z4816 u78 78) u93 93) u106 106)⟩,⟨⟨(R u120 (R u96 Z1228 96) 120),(R Z6006 u104 104),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,Z2472,Z3725,(R (R Z5106 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5170 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1336 u94 94),Z6150,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2576,Z3801⟩,⟨⟨(R u79 Z322 79),(R Z5374 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1816,(R Z6674 u46 46),Z1816,Z1816⟩,(R u53 Z2818 53),(R Z4158 u86 86)⟩,⟨⟨Z595,(R (R Z5531 u93 93) u127 127),Z595,Z595⟩,⟨(R u57 Z2089 57),(R Z7301 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3028 121),(R (R Z4756 u78 78) u86 86)⟩,⟨⟨Z917,(R Z5759 u106 106),Z917,Z917⟩,Z2342,Z3495,(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5198 u87 87) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1433 96),(R Z6280 u46 46),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2663,Z3866⟩,⟨⟨(R u68 Z377 68),Z5397,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u68 Z1860 68),(R Z6775 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2918 57),Z4282⟩,⟨⟨(R u30 Z666 30),(R Z5556 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z2207,(R Z7438 u104 104),Z2207,Z2207⟩,Z3105,(R (R Z4778 u78 78) u87 87)⟩,⟨⟨(R u4 Z987 4),Z5800,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2402,Z3585,(R (R Z4888 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5275 u87 87) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1519 30),(R Z6380 u104 104),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u120 Z2710 120),(R Z3988 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5422 u91 91) u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1945 u46 46),Z6902,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2939 121),(R Z4414 u93 93)⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z5669 u106 106),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,(R u64 Z3265 64),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u30 Z1087 30),(R Z5856 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2438,Z3690,(R Z5081 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5333 u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1744,(R Z6520 u46 46),Z1744,Z1744⟩,(R u117 Z2747 117),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z555 4),(R (R Z5493 u91 91) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1986,Z7079,Z1986,Z1986⟩,(R u121 Z2976 121),Z4644⟩,⟨⟨(R u65 Z840 65),Z5719,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2287,Z3385,(R (R Z4820 u78 78) u93 93)⟩,⟨⟨(R u57 Z1248 57),Z6050,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2484,Z3732,(R (R Z5110 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5135 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1299 30),Z6092,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R Z2503 u128 128),Z3739⟩,⟨⟨(R u65 Z219 65),(R (R Z5339 u93 93) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1764 u106 106),Z6618,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2758 53),(R Z4044 u78 78)⟩,⟨⟨(R u4 Z564 4),(R Z5501 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z2024 u104 104),Z7125,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3000 57),Z4702⟩,⟨⟨Z859,Z5729,Z859,Z859⟩,Z2293,Z3417,(R (R Z4839 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5180 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1344,Z6206,Z1344,Z1344⟩,Z2607,Z3823⟩,⟨⟨(R u4 Z340 4),(R (R Z5381 u106 106) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1828 4),(R Z6692 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4182 u86 86)⟩,⟨⟨(R u79 Z638 79),(R Z5539 u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u121 Z2126 121),(R Z7349 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3070 64),(R (R Z4762 u78 78) u86 86)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5777 u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2376,Z3539,(R (R Z4866 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5220 u87 87) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1444 u91 91),(R Z6326 u104 104),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2670,Z3882⟩,⟨⟨(R u65 Z415 65),Z5405,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u53 Z1879 53),Z6790,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2928 57),(R Z4362 u91 91)⟩,⟨⟨(R u79 Z736 79),(R Z5564 u93 93),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2220,Z7469,Z2220,Z2220⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),Z5821,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2409,Z3596,(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5305 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1649 96),(R Z6426 u104 104),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2731 53),(R (R Z3995 u78 78) u93 93)⟩,⟨⟨(R Z515 u15 15),(R Z5452 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1970,(R Z6942 u46 46),Z1970,Z1970⟩,(R u121 Z2944 121),Z4541⟩,⟨⟨(R Z780 u15 15),Z5699,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z2256,(R (R Z7833 u46 46) u104 104),Z2256,Z2256⟩,Z3325,(R (R Z4805 u78 78) u91 91)⟩,⟨⟨(R Z1153 u31 31),Z5954,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2454,Z3710,(R (R Z5094 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5149 u86 86) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1316,Z6114,Z1316,Z1316⟩,(R u57 (R u53 Z2512 53) 57),Z3775⟩,⟨⟨(R Z277 u86 86),Z5360,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1797,Z6642,Z1797,Z1797⟩,(R u120 (R u117 Z2780 117) 120),(R Z4126 u86 86)⟩,⟨⟨(R u68 Z581 68),(R (R Z5508 u91 91) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2029,(R Z7158 u104 104),Z2029,Z2029⟩,(R u57 Z3010 57),(R Z4726 u127 127)⟩,⟨⟨Z888,Z5740,Z888,Z888⟩,(R Z2318 u46 46),Z3430,(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5185 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1409,Z6222,Z1409,Z1409⟩,Z2634,Z3837⟩,⟨⟨(R u4 Z351 4),Z5388,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1836 4),Z6740,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2898 120),(R (R Z4198 u87 87) u93 93)⟩,⟨⟨Z654,(R (R Z5543 u93 93) u106 106),Z654,Z654⟩,⟨(R Z2157 u46 46),Z7400,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3092,(R (R Z4768 u78 78) u87 87)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5786 u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R Z2395 u106 106),Z3548,(R Z4873 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5232 u87 87) u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1506 30),Z6340,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u120 Z2697 120),Z3886⟩,⟨⟨(R u65 Z424 65),Z5410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u117 Z1905 117),Z6875,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2932 121),(R Z4375 u93 93)⟩,⟨⟨(R u79 Z740 79),(R (R Z5571 u93 93) u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z2225,(R (R Z7475 u46 46) u104 104),Z2225,Z2225⟩,(R Z3205 u128 128),(R Z4790 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5835,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2418,Z3641,(R (R Z4903 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5324 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u65 Z1692 65),Z6438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),(R Z4006 u78 78)⟩,⟨⟨(R u79 Z526 79),(R Z5462 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1974 u104 104),(R Z7062 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2949 57),(R Z4552 u127 127)⟩,⟨⟨(R u79 Z791 79),(R Z5708 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2268,Z3352,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R (R Z1207 u32 32) u56 56),Z5982,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2463,Z3718,(R (R Z5103 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5162 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,Z6140,Z1329,Z1329⟩,(R u121 (R u117 Z2550 117) 121),Z3787⟩,⟨⟨(R Z302 u15 15),Z5371,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1813,(R (R Z6660 u46 46) u104 104),Z1813,Z1813⟩,(R u117 Z2785 117),(R (R Z4136 u86 86) u93 93)⟩,⟨⟨(R u68 Z589 68),(R Z5524 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z2055 u56 56),(R Z7196 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3014 57),(R (R Z4752 u78 78) u86 86)⟩,⟨⟨Z914,(R Z5752 u127 127),Z914,Z914⟩,Z2325,Z3471,(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5192 u86 86) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1420 u32 32),Z6250,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2660,Z3860⟩,⟨⟨(R u68 Z366 68),Z5394,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u68 Z1853 68),Z6764,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R u120 (R Z2909 u104 104) 120) u128 128),Z4266⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z2194,(R Z7417 u104 104),Z2194,Z2194⟩,(R Z3101 u128 128),(R (R (R Z4774 u78 78) u87 87) u106 106)⟩,⟨⟨(R u4 Z978 4),Z5793,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2399 u78 78) u106 106),Z3578,(R Z4881 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5266 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u30 Z1510 30),Z6370,(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u120 Z2703 120),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z461,(R Z5417 u127 127),Z461,Z461⟩,⟨(R u117 Z1917 117),(R Z6895 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2936 121),(R Z4400 u93 93)⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z5584 u93 93),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z2239,Z7480,Z2239,Z2239⟩,(R u64 Z3216 64),(R Z4794 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z5850,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2432,Z3677,(R (R Z5074 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5329 u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1729,Z6502,Z1729,Z1729⟩,(R u117 Z2742 117),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z5479 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1981,(R Z7076 u104 104),Z1981,Z1981⟩,(R u57 Z2956 57),Z4614⟩,⟨⟨(R u96 Z803 96),(R (R Z5716 u106 106) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2276,Z3373,(R (R Z4817 u78 78) u93 93)⟩,⟨⟨Z1235,(R Z6014 u46 46),Z1235,Z1235⟩,(R u64 Z2473 64),Z3726,(R (R Z5107 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5171 u86 86) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1337 u94 94),(R Z6154 u46 46),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2581,Z3803⟩,⟨⟨(R Z330 u87 87),(R Z5375 u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1817,Z6677,Z1817,Z1817⟩,(R u53 Z2819 53),(R Z4163 u86 86)⟩,⟨⟨Z599,(R (R Z5532 u93 93) u106 106),Z599,Z599⟩,⟨(R u57 Z2095 57),Z7302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121),(R (R Z4757 u78 78) u86 86)⟩,⟨⟨Z922,(R (R Z5760 u106 106) u127 127),Z922,Z922⟩,Z2344,Z3498,(R (R Z4858 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5205 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1435,Z6300,Z1435,Z1435⟩,Z2665,Z3868⟩,⟨⟨Z387,Z5398,Z387,Z387⟩,⟨(R u68 Z1864 68),Z6782,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2920 57),Z4290⟩,⟨⟨(R u30 Z669 30),(R Z5557 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z2210,Z7439,Z2210,Z2210⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4779 u78 78) u87 87)⟩,⟨⟨(R u4 Z990 4),(R Z5801 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2403,Z3591,(R Z4891 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5283 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1520 30),Z6382,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2716,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R Z490 u106 106),(R (R Z5428 u91 91) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1948 u46 46),(R Z6928 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2940 121),(R Z4416 u93 93)⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z5671 u106 106) u127 127),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z2243,Z7499,Z2243,Z2243⟩,(R u64 Z3267 64),(R (R (R Z4799 u78 78) u91 91) u93 93)⟩,⟨⟨Z1088,Z5860,Z1088,Z1088⟩,(R u79 Z2440 79),Z3691,(R Z5085 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5334 u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1750,Z6602,Z1750,Z1750⟩,(R u117 Z2749 117),(R Z4028 u78 78)⟩,⟨⟨(R u4 Z557 4),(R Z5496 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1990,Z7082,Z1990,Z1990⟩,(R u121 Z2977 121),Z4666⟩,⟨⟨(R u65 Z843 65),Z5722,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2289 u106 106),Z3386,(R (R Z4821 u78 78) u93 93)⟩,⟨⟨(R u121 Z1270 121),Z6054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2487,Z3733,(R (R Z5112 u86 86) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16568 ok16568)
