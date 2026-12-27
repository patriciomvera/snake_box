import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s21831 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131949717749790) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 8560081961807954444302) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 8117540271112959230008) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3277079)) (node (node (lf 5033287691) (lf 981886981401952314) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688749) (lf 8191201126827155750932) (lf 62125695688749) (lf 62125695688749)) (lf 104576584825607806998102042) (lf 3375437)) (node (node (lf 1220629) (lf 6936615359831718608908) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 7674593216869081333786) (lf 68723570810909) (lf 68723570810909)) (lf 893003) (lf 918828887084204039)) (node (node (lf 51129505521685) (lf 7969840193544191967244) (lf 51129505521685) (lf 51129505521685)) (node (lf 14564335817) (lf 7674737335355692335136) (lf 14564335817) (lf 14564335817)) (lf 679987) (lf 245788))) (node (node (node (lf 1204363) (lf 11543740460) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 8191345238716696985614) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595473) (lf 8560262142076933308496) (lf 132505178595473) (lf 132505178595473)) (lf 3309861)) (node (node (lf 112711552868493) (lf 13691191372) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 6051252714582900473878) (lf 3691421747) (lf 3691421747)) (lf 14832845004) (lf 3490139)) (node (node (lf 963870386017198214) (lf 8117234002149041668108) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1450145) (lf 8117414153830718210074) (lf 1450145) (lf 1450145)) (lf 7584194605) (lf 1144009971790233646)) (node (node (lf 52228882915351) (lf 8117234003248553295886) (lf 52228882915351) (lf 52228882915351)) (node (lf 51132727140427) (lf 7969786163542802956324) (lf 51132727140427) (lf 51132727140427)) (lf 66527500640313) (lf 1035941170838618140))) (node (node (node (lf 122887) (lf 981886979388424244) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 8191048004439824875540) (lf 103915460059301) (lf 103915460059301)) (lf 1810629) (lf 3244337)) (node (node (lf 927837190414786694) (lf 14362280022) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512781245968597014) (lf 7674638250666331865110) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 122610177982670) (lf 3391859)) (node (node (lf 14563877015) (lf 6936669403027247153164) (lf 14563877015) (lf 14563877015)) (node (lf 1630279) (lf 6936714450018637217824) (lf 1630279) (lf 1630279)) (lf 8523735087) (lf 102263642095674)) (node (node (lf 2617548835) (lf 6125012664882062114830) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 7969840207837843128358) (lf 114912724033677) (lf 114912724033677)) (lf 8389599345) (lf 94561490010142))) (node (node (node (lf 1253511) (lf 139646433460276) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 7231862348601457147924) (lf 26941189316623) (lf 26941189316623)) (lf 122060287959238) (lf 3440955)) (node (node (lf 14026940559) (lf 15436054630) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446281242) (lf 8191327228716233981974) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 131407143297191) (lf 3408255)) (node (node (lf 119857170497674) (lf 7231862344203410636812) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436416071) (lf 7305739403486046912544) (lf 5436416071) (lf 5436416071)) (lf 132507192074449) (lf 1106044)) (node (node (lf 88859811120682653817520134) (lf 8117288046444081840142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232238784527) (lf 8191201142220318539824) (lf 52232238784527) (lf 52232238784527)) (lf 3244301) (lf 1144016568389681182)))) (node (node (node (node (lf 548871) (lf 963864884029063212) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 8191183109130111352846) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 8117459208518689669180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3408159)) (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 8560226080294565445652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 122610245001371) (lf 3260753)) (node (node (lf 10268876947) (lf 5534689831825006821388) (lf 10268876947) (lf 10268876947)) (node (lf 1532087) (lf 6936768489915630878746) (lf 1532087) (lf 1532087)) (lf 811083) (lf 94566926450732)) (node (node (lf 33537050976269) (lf 8117459182130410602508) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107537483) (lf 8560181050895361425440) (lf 6107537483) (lf 6107537483)) (lf 8121147479) (lf 11543085084))) (node (node (node (lf 1597587) (lf 102266258800686) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 6936651393026784149524) (lf 11611234443) (lf 11611234443)) (lf 941365585509941392) (lf 3309863)) (node (node (lf 918828891447050372) (lf 963883578008715342) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 6936696430122569564182) (lf 29140480991253) (lf 29140480991253)) (lf 52232909938719) (lf 3375461)) (node (node (lf 2214797335) (lf 5903633720499123699724) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 7969876230037792391194) (lf 13356277955) (lf 13356277955)) (lf 8389501005) (lf 12214902838)) (node (node (lf 10551960966121102983182) (lf 6124994650483552600078) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 51132458688525) (lf 6936804524210208047140) (lf 51132458688525) (lf 51132458688525)) (lf 1007707) (lf 14630469660))) (node (node (node (lf 1171591) (lf 13690830900) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 6493974571253223391252) (lf 130304007577741) (lf 130304007577741)) (lf 120960776175764) (lf 3424565)) (node (node (lf 2214731791) (lf 131956025983066) (lf 2214731791) (lf 2214731791)) (node (lf 12282290327) (lf 6936804516513626652694) (lf 12282290327) (lf 12282290327)) (lf 827491) (lf 3449251)) (node (node (lf 12416458905) (lf 8191048000041778364428) (lf 12416458905) (lf 12416458905)) (node (lf 98531217785703672605851654) (lf 6494001599448057430048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 1080976068271767559)) (node (node (lf 1351717) (lf 7231817309306648477710) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 6936804530807277813808) (lf 121509793800333) (lf 121509793800333)) (lf 3195139) (lf 11677319198))) (node (node (node (lf 1384581) (lf 117659958689846) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 6936768486617095995412) (lf 97318524510351) (lf 97318524510351)) (lf 1777753) (lf 3350935)) (node (node (lf 11879587985) (lf 1015928) (lf 11879587985) (lf 11879587985)) (node (lf 12685107355) (lf 6125039693076896153626) (lf 12685107355) (lf 12685107355)) (lf 1908841) (lf 3539327)) (node (node (lf 18143888236565) (lf 7969741114352389636108) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286981) (lf 8191183119025716002848) (lf 5973286981) (lf 5973286981)) (lf 132507057856689) (lf 8926462052)) (node (node (lf 6715398561535624495238) (lf 6936714440123032567822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644899552838074382) (lf 8560181059691454447664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3211535) (lf 1080981565829988382)))) (node (node (node (node (lf 548899) (lf 102266124582956) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 8117414147233648443406) (lf 11879653541) (lf 11879653541)) (node (lf 12396576851988690042896) (lf 8117540273311982485564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211553)) (node (node (lf 11476885643) (lf 1080966173472718906) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 6125012669280108625942) (lf 11879686313) (lf 11879686313)) (lf 120960977551514) (lf 3211609)) (node (node (lf 84022336846697872777953286) (lf 6124985642184786214924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2089143) (lf 8191147086930162090010) (lf 2089143) (lf 2089143)) (lf 1958125) (lf 819750798618968110)) (node (node (lf 85837127663781805736280076) (lf 8191345237617185357836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698520779) (lf 8560226086891635212320) (lf 14698520779) (lf 14698520779)) (lf 8523800631) (lf 131948911951900))) (node (node (node (lf 106501) (lf 119858445107246) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 5903651739295679725588) (lf 1417261) (lf 1417261)) (lf 1080978823225868432) (lf 3522861)) (node (node (lf 43433863667727) (lf 126457662455886) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 8117288050842128351254) (lf 33538661720085) (lf 33538661720085)) (lf 69825364418639) (lf 3424615)) (node (node (lf 3825410069) (lf 7969669056758351577100) (lf 3825410069) (lf 3825410069)) (node (lf 55530505183301) (lf 8117504225823265783834) (lf 55530505183301) (lf 55530505183301)) (lf 16175177901) (lf 100064618840118)) (node (node (lf 18144022470681) (lf 7231799294908138962958) (lf 18144022470681) (lf 18144022470681)) (node (lf 59929625468941) (lf 8117414159328276348964) (lf 59929625468941) (lf 59929625468941)) (lf 14020088513050138345532) (lf 1144034160575987740))) (node (node (node (lf 204817) (lf 1144027563506122804) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 7674566191972782178324) (lf 130304812884109) (lf 130304812884109)) (lf 48934106488855) (lf 3473719)) (node (node (lf 3288473613) (lf 1144034160576266330) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 7969840199041750106134) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 13134568224772871192612) (lf 3391869)) (node (node (lf 1269787) (lf 6936696424625011425292) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 6789194540624220913696) (lf 127008023060679) (lf 127008023060679)) (lf 16040911023) (lf 1080981565829988359)) (node (node (lf 88255274414891845003001860) (lf 6051252710184853962766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 7969822198936891752496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3383707) (lf 131948911951902))) (node (node (node (lf 1646737) (lf 131953610063926) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 8117360107336654782484) (lf 131403519221903) (lf 131403519221903)) (lf 1549304248486395928) (lf 3260741)) (node (node (lf 1204243) (lf 990874388038123542) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 7231844337501482516506) (lf 33539064504365) (lf 33539064504365)) (lf 132506789404873) (lf 1105948)) (node (node (lf 15944730714125) (lf 7969786150348663422988) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047159881) (lf 7969840204539308245024) (lf 7047159881) (lf 7047159881)) (lf 8892402629997261095088) (lf 126452763689062)) (node (node (lf 8486322024707295297670) (lf 6936723447322287325198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 8560289146082511536176) (lf 114912858267791) (lf 114912858267791)) (lf 3195157) (lf 119855089664030)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 8191246159524894654478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226405969936) (lf 8560226106682844512324) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3178789)) (node (node (lf 42334217805837) (lf 117661435084876) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 7231817313704694988822) (lf 132503030833297) (lf 132503030833297)) (lf 51133398229021) (lf 3342681)) (node (node (lf 118209782161559) (lf 7231790286609372577804) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548465) (lf 8191183115727181119514) (lf 1548465) (lf 1548465)) (lf 1958059) (lf 1080959575597105159)) (node (node (lf 18144022421519) (lf 5903624714399380570126) (lf 18144022421519) (lf 18144022421519)) (node (lf 13893197963) (lf 8560280130087163756576) (lf 13893197963) (lf 13893197963)) (lf 8121147449) (lf 1144016568389681180))) (node (node (node (lf 1155205) (lf 11677958190) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 6936669407425293664276) (lf 33538124849165) (lf 33538124849165)) (lf 14832836757) (lf 3506479)) (node (node (lf 81605370723245044590043142) (lf 139651802185806) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1499191) (lf 8191093041535610290198) (lf 1499191) (lf 1499191)) (lf 122610245099727) (lf 3457387)) (node (node (lf 5973155865) (lf 6051225687487578062860) (lf 5973155865) (lf 5973155865)) (node (lf 11953940561512800755716) (lf 8191327230915257237530) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8523735143) (lf 12483354682)) (node (node (lf 1297054836638056472) (lf 8117243010447808053262) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 112713566560397) (lf 6936768496512700645414) (lf 112713566560397) (lf 112713566560397)) (lf 17114710238) (lf 983068))) (node (node (node (lf 598041) (lf 983092) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 8560009907512451268628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122610110881991) (lf 3277113)) (node (node (lf 5436219409) (lf 1015908) (lf 5436219409) (lf 5436219409)) (node (lf 12416639129) (lf 8191237156723686408214) (lf 12416639129) (lf 12416639129)) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 50031738740763) (lf 8117288045344570212364) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486466154191170060422) (lf 8117360113933724549152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161873) (lf 16107217008)) (node (node (lf 1368103) (lf 6936696425724523053070) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 7305757426680649449520) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260681) (lf 12482723870))) (node (node (node (lf 7379454317793767374980) (lf 112162668904506) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 8117396136133673811988) (lf 131403384938639) (lf 131403384938639)) (lf 1794139) (lf 3227975)) (node (node (lf 10134659219) (lf 5682236762817187397644) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 8191075029336124031002) (lf 68723570860077) (lf 68723570860077)) (lf 1080992019110232232) (lf 8926494750)) (node (node (lf 51129237069837) (lf 6936804511016068513804) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638012103) (lf 7305793446681575456800) (lf 15638012103) (lf 15638012103)) (lf 974947) (lf 9060712568)) (node (node (lf 3825541159) (lf 7674638246268285353998) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 8191201146618365050936) (lf 113813078204559) (lf 113813078204559)) (lf 3326229) (lf 16107044894))))) (node (node (node (node (node (lf 90119) (lf 783720896652492844) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 6936804512115580141582) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 8191345261806441168952) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3293463)) (node (node (lf 9597722763) (lf 981886981670387770) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 8560136008302017871892) (lf 62125695688721) (lf 62125695688721)) (lf 122610379350219) (lf 3457359)) (node (node (lf 83417800140907063963435012) (lf 7969633027961332547596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570745373) (lf 8117315074638915878938) (lf 68723570745373) (lf 68723570745373)) (lf 892971) (lf 94564711235591)) (node (node (lf 33537319477261) (lf 8117414146134136815628) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077641) (lf 7969885240535582031904) (lf 15638077641) (lf 15638077641)) (lf 13651140118577370775602) (lf 139646432690204))) (node (node (node (lf 1335435) (lf 139649520484396) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 5903633724897170210836) (lf 11745468587) (lf 11745468587)) (node (lf 132505178579145) (lf 8560280156475442823248) (lf 132505178579145) (lf 132505178579145)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 13691224140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 6125039690877872898070) (lf 3959857203) (lf 3959857203)) (lf 1826911) (lf 3539291)) (node (node (lf 963870385950048390) (lf 8191020978444014092300) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103366442483872) (lf 8191201130125690634266) (lf 103366442483872) (lf 103366442483872)) (lf 8389501029) (lf 1089588)) (node (node (lf 52228882915343) (lf 8191020979543525720078) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535388921869) (lf 8117360116132747804708) (lf 44535388921869) (lf 44535388921869)) (lf 13872496543862660726840) (lf 1080977167783411740))) (node (node (node (lf 188423) (lf 12482723892) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8559982885914686996500) (lf 95119232770189) (lf 95119232770189)) (lf 14832672917) (lf 3309873)) (node (node (lf 927837190347636870) (lf 14362312790) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512780695877238806) (lf 8117360108436166410262) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 139652943790294) (lf 3424627)) (node (node (lf 10805780629) (lf 7674539165976971395084) (lf 10805780629) (lf 10805780629)) (node (lf 47834058006599) (lf 7674584212968361459744) (lf 47834058006599) (lf 47834058006599)) (lf 7449731119) (lf 1144016568860000314)) (node (node (lf 11208532131) (lf 6493947546356924235790) (lf 11208532131) (lf 11208532131)) (node (lf 130306960662733) (lf 8117414160427787976742) (lf 130306960662733) (lf 130306960662733)) (lf 211114689265776) (lf 837764092583575582))) (node (node (node (lf 1646727) (lf 102266795671606) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457958) (lf 8117306064141126238228) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 122060287959190) (lf 3473723)) (node (node (lf 10805715085) (lf 16107110512) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446215706) (lf 8191345243114743496726) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 130857454854342) (lf 3441023)) (node (node (lf 119859250946194) (lf 7969732107153134878732) (lf 119859250946194) (lf 119859250946194)) (node (lf 5973286983) (lf 7674674284960909033504) (lf 5973286983) (lf 5973286983)) (lf 132507192074417) (lf 17046741118)) (node (node (lf 88859811120685952419553286) (lf 8191075022739054264334) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232104501263) (lf 8560136023695180660784) (lf 52232104501263) (lf 52232104501263)) (lf 3260685) (lf 13690830878)))) (node (node (node (node (lf 155659) (lf 11543150636) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 7305757407988951777294) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 8117504244514963456060) (lf 1712209) (lf 1712209)) (lf 3473695)) (node (node (lf 10403045515) (lf 12483231802) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 8191345242015231868948) (lf 11879702701) (lf 11879702701)) (lf 122060556427466) (lf 3424599)) (node (node (lf 83572884127876) (lf 5682263784414951669772) (lf 83572884127876) (lf 83572884127876)) (node (lf 1532079) (lf 7674638252865355120666) (lf 1532079) (lf 1532079)) (lf 811051) (lf 94566926483500)) (node (node (lf 51129237020685) (lf 8117504218126684389388) (lf 51129237020685) (lf 51129237020685)) (node (lf 6107553867) (lf 7969930276531855818784) (lf 6107553867) (lf 6107553867)) (lf 8121147447) (lf 1080958476085461020))) (node (node (node (lf 1597603) (lf 8855274920576303972398) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 8117243013746342936596) (lf 12550758563) (lf 12550758563)) (lf 8855378520966094717072) (lf 3326247)) (node (node (lf 918828891648401540) (lf 119860592590926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286629) (lf 7231844335302459260950) (lf 33538930286629) (lf 33538930286629)) (lf 69825364451407) (lf 3424613)) (node (node (lf 3825410071) (lf 6493929530858903093260) (lf 3825410071) (lf 3825410071)) (node (lf 13624729795) (lf 7674737332057157451802) (lf 13624729795) (lf 13624729795)) (lf 8389500973) (lf 12214919222)) (node (node (lf 10551960966121102950414) (lf 6493929531958414721038) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 44535388872717) (lf 8117396144929766834212) (lf 44535388872717) (lf 44535388872717)) (lf 1007675) (lf 1080983764853276700))) (node (node (node (lf 1237127) (lf 963883575726948404) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 6789122476433113088020) (lf 103915460010125) (lf 103915460010125)) (lf 1761367) (lf 3473717)) (node (node (lf 3288473615) (lf 14630715482) (lf 3288473615) (lf 3288473615)) (node (lf 101167352037526) (lf 8117396137233185439766) (lf 101167352037526) (lf 101167352037526)) (lf 843875) (lf 3187075)) (node (node (lf 14563942553) (lf 6125039685380314759180) (lf 14563942553) (lf 14563942553)) (node (lf 98531217821732469624815622) (lf 6789149504627947126816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287) (lf 1144026464464650316)) (node (node (lf 29140078338083) (lf 7674539167076483022862) (lf 29140078338083) (lf 29140078338083)) (node (lf 130305886822541) (lf 7231952435987167510576) (lf 130305886822541) (lf 130305886822541)) (lf 3416479) (lf 102258474123294))) (node (node (node (lf 1646725) (lf 119858981978166) (lf 1646725) (lf 1646725)) (node (lf 11879702695) (lf 7305703368091958116372) (lf 11879702695) (lf 11879702695)) (lf 1549287205854838808) (lf 3547567)) (node (node (lf 14027071633) (lf 17046683768) (lf 14027071633) (lf 14027071633)) (node (lf 12550758555) (lf 6493974574551758274586) (lf 12550758555) (lf 12550758555)) (lf 66527500755045) (lf 3342721)) (node (node (lf 18143888236557) (lf 6789194529629104635916) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028805) (lf 7231970441589584003104) (lf 7047028805) (lf 7047028805)) (lf 132507057660081) (lf 8053882887)) (node (node (lf 8486285992611741450374) (lf 7305649321597894688782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945547) (lf 8117504237917893689392) (lf 122609573945547) (lf 122609573945547)) (lf 3244303) (lf 14630469662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274919476792344620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 8191201123528620867598) (lf 12416524453) (lf 12416524453)) (node (lf 101553901283135817486237712) (lf 8191345264005464424508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244321)) (node (node (lf 13624369291) (lf 1144016568390221882) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833321) (lf 6493947550754970746902) (lf 132503030833321) (lf 132503030833321)) (lf 122060489179290) (lf 3227993)) (node (node (lf 84023517438318590189256710) (lf 6493920523659648335884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2089135) (lf 8560081968405024210970) (lf 2089135) (lf 2089135)) (lf 1941707) (lf 837765197128482862)) (node (node (lf 18144022454295) (lf 8560280119092047478796) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758980235) (lf 8117540257918819696672) (lf 13758980235) (lf 13758980235)) (lf 7986798679) (lf 12214255644))) (node (node (node (lf 172037) (lf 981880384600621102) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 6125012668180596998164) (lf 33538393350181) (lf 33538393350181)) (lf 6107619411) (lf 3408175)) (node (node (lf 81604190059559036492267526) (lf 131955220676686) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363464596172608782372) (lf 8191075027137100775446) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 52232641437727) (lf 3457383)) (node (node (lf 5972893717) (lf 8117243009348296425484) (lf 5972893717) (lf 5972893717)) (node (lf 11953832472922519257092) (lf 8191291202118238208026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15906480301) (lf 1144014369836744758)) (node (node (lf 18144022470673) (lf 7305586271203111387150) (lf 18144022470673) (lf 18144022470673)) (node (lf 100344827939109294114897932) (lf 8191201135623248773156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089087) (lf 819228))) (node (node (node (lf 335889) (lf 14362001460) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 7969714097152671875092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 103367511432038939215151126) (lf 3506487)) (node (node (lf 5435957261) (lf 15435874404) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289750265880) (lf 8117414151631694954518) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892455) (lf 3416479)) (node (node (lf 32437673631771) (lf 7305631306099873546252) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023109831) (lf 6936768493214165762080) (lf 127008023109831) (lf 127008023109831)) (lf 17114718415) (lf 819205)) (node (node (lf 774711505958748292) (lf 6125039686479826386958) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707800064226900869260) (lf 8117396151526836600880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3178761) (lf 8321925150))) (node (node (node (lf 1384601) (lf 12214796342) (lf 1384601) (lf 1384601)) (node (lf 96218744414351) (lf 8560081965106489327636) (lf 96218744414351) (lf 96218744414351)) (lf 14564384969) (lf 3342661)) (node (node (lf 1543675923) (lf 846761398985261082) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504349) (lf 7674566195271317061658) (lf 33539064504349) (lf 33539064504349)) (lf 132506789404841) (lf 139646903238684)) (node (node (lf 33537051025429) (lf 8117360102938608271372) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512069) (lf 8117414157129253093408) (lf 13490512069) (lf 13490512069)) (lf 1085498367919390896) (lf 126452897906790)) (node (node (lf 1384489) (lf 7305658328797149446158) (lf 1384489) (lf 1384489)) (node (lf 131406606508239) (lf 7231970454783723536440) (lf 131406606508239) (lf 131406606508239)) (lf 3227925) (lf 1144034160575987742)))) (node (node (node (node (lf 1597573) (lf 119858310889516) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8560181040999756775438) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 8560262135479863541828) (lf 132505178595533) (lf 132505178595533)) (lf 3195173)) (node (node (lf 81000833945388945089052676) (lf 119860458373196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 7674539171474529533974) (lf 16174686377) (lf 16174686377)) (lf 68725718605853) (lf 3359067)) (node (node (lf 118209782145171) (lf 7305577262904345001996) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548449) (lf 7305757414586021543962) (lf 1548449) (lf 1548449)) (lf 1663147) (lf 95666438078510)) (node (node (lf 52229017165847) (lf 6936642382528994508814) (lf 52229017165847) (lf 52229017165847)) (node (lf 14698504387) (lf 6936723459416915230756) (lf 14698504387) (lf 14698504387)) (lf 8121032793) (lf 13690830876))) (node (node (node (lf 1220741) (lf 139649654702126) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 7674539170375017906196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1777861) (lf 3522863)) (node (node (lf 783705509597364358) (lf 1144027563506499662) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 6936723451720333836310) (lf 31339772698647) (lf 31339772698647)) (lf 140202699612375) (lf 3539307)) (node (node (lf 10268893333) (lf 6125012663782550487052) (lf 10268893333) (lf 10268893333)) (node (lf 13758931139) (lf 8191345245313766752282) (lf 13758931139) (lf 13758931139)) (lf 7449927759) (lf 102263507681338)) (node (node (lf 1297054836638023696) (lf 8191029986742780477454) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 121509793849485) (lf 8560081975002093977638) (lf 121509793849485) (lf 121509793849485)) (lf 8523849849) (lf 1015836))) (node (node (node (lf 598057) (lf 1015860) (lf 598057) (lf 598057)) (node (lf 8707709974640019669132) (lf 6493992585651732906004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610110881943) (lf 3309881)) (node (node (lf 9731956877) (lf 17046683748) (lf 9731956877) (lf 9731956877)) (node (lf 101717040758936) (lf 8191246163922941165590) (lf 101717040758936) (lf 101717040758936)) (lf 108203214782563297027211302) (lf 3539325)) (node (node (lf 120409073868947) (lf 8191075021639542636556) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489772093574) (lf 8191147090228696973344) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584161841) (lf 16107233392)) (node (node (lf 56628540203047) (lf 7231844330904412749838) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 7674692308155511570480) (lf 1695823) (lf 1695823)) (lf 3293449) (lf 1080966172666970142))) (node (node (node (lf 1006739467) (lf 113262180548666) (lf 1006739467) (lf 1006739467)) (node (lf 16040452239) (lf 7674692292762348781588) (lf 16040452239) (lf 16040452239)) (lf 104576584825608357357961242) (lf 3260743)) (node (node (lf 10403094675) (lf 5903597691702104670220) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 8560009910810986151962) (lf 68723570860061) (lf 68723570860061)) (lf 128108541313192) (lf 9060712478)) (node (node (lf 51131384569883) (lf 7969822179145682452492) (lf 51131384569883) (lf 51131384569883)) (node (lf 14027399365) (lf 7674728328156437577760) (lf 14027399365) (lf 14027399365)) (lf 974931) (lf 139646903238776)) (node (node (lf 7046766631) (lf 7969786151448175050766) (lf 7046766631) (lf 7046766631)) (node (lf 122609439662223) (lf 8560136028093227171896) (lf 122609439662223) (lf 122609439662223)) (lf 3162391) (lf 983070))))) (node (node (node (node (node (lf 155655) (lf 95669054717996) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 7305739393590442262542) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297806) (lf 7969876248729490063420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3326231)) (node (node (lf 10403029131) (lf 9371927876426256826426) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 8117459186528457113620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610379350171) (lf 3178833)) (node (node (lf 10182728842672787832836) (lf 8117206980551277395980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 8191102050933888303130) (lf 12685107373) (lf 12685107373)) (lf 909387) (lf 1035922481221517356)) (node (node (lf 51129505521677) (lf 8191201122429109239820) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638143177) (lf 8117459193125526880288) (lf 15638143177) (lf 15638143177)) (lf 8523817079) (lf 94561490010140))) (node (node (node (lf 1597579) (lf 11677368366) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 6493929535256949604372) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579089) (lf 8560289163674697580624) (lf 132505178579089) (lf 132505178579089)) (lf 3227943)) (node (node (lf 918813498284261508) (lf 139651667968076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 6493974572352735019030) (lf 3959873587) (lf 3959873587)) (lf 52232909938767) (lf 3318163)) (node (node (lf 1253401) (lf 8559955859918876213260) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 8560136011600552755226) (lf 4765294659) (lf 4765294659)) (lf 7315693645) (lf 8926462004)) (node (node (lf 52228882882575) (lf 5682272792713718054926) (lf 52228882882575) (lf 52228882882575)) (node (lf 51132458688581) (lf 8191147092427720228900) (lf 51132458688581) (lf 51132458688581)) (lf 1024123) (lf 14362001436))) (node (node (node (lf 319495) (lf 1080966172666970164) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 6051252713483388846100) (lf 103915460059277) (lf 103915460059277)) (lf 1810581) (lf 3326257)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 8191147084731138834454) (lf 12416639127) (lf 12416639127)) (lf 139652943790286) (lf 3252619)) (node (node (lf 12416393365) (lf 7969687071156861091852) (lf 12416393365) (lf 12416393365)) (node (lf 56630687948871) (lf 8117306070738196004896) (lf 56630687948871) (lf 56630687948871)) (lf 16175194343) (lf 13691314252)) (node (node (lf 11476967587) (lf 6789095451536813932558) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301325) (lf 8191201136722760400934) (lf 121510062301325) (lf 121510062301325)) (lf 211114555015280) (lf 11543085086))) (node (node (node (lf 1187973) (lf 112162400469046) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013457934) (lf 6494001592850987663380) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 118761685827734) (lf 3506491)) (node (node (lf 11879456909) (lf 16107143280) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 8560280124589605617686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 130857454854310) (lf 3473791)) (node (node (lf 119859250946186) (lf 8191093036038052151308) (lf 119859250946186) (lf 119859250946186)) (node (lf 7047028807) (lf 7969822190140798730272) (lf 7047028807) (lf 7047028807)) (lf 132507191877809) (lf 17046757502)) (node (node (lf 127005875298467) (lf 8560009904213916385294) (lf 127005875298467) (lf 127005875298467)) (node (lf 100949364644900102929465358) (lf 7305793455477668479024) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3326221) (lf 13825064990)))) (node (node (node (node (lf 286731) (lf 1080958476085526572) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 7674692289463813898254) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 8191291220809935880252) (lf 62127843434573) (lf 62127843434573)) (lf 3490079)) (node (node (lf 11476787339) (lf 12483264570) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 8560280123490093989908) (lf 132503030849709) (lf 132503030849709)) (lf 122060556427418) (lf 3473751)) (node (node (lf 1237015) (lf 5903624713299868942348) (lf 1237015) (lf 1237015)) (node (lf 2089147) (lf 7969786158045244817434) (lf 2089147) (lf 2089147)) (lf 614443) (lf 94567060701228)) (node (node (lf 51131384569877) (lf 8560226075896518934540) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893214411) (lf 8117504229121800667168) (lf 13893214411) (lf 13893214411)) (lf 8523800679) (lf 11677319196))) (node (node (node (lf 7158066364012550996100) (lf 113261375242286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 8191029990041315360788) (lf 12550758539) (lf 12550758539)) (lf 1080978823360118928) (lf 3375405)) (node (node (lf 1171471) (lf 981897976786665550) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 7674566193072293806102) (lf 33538930286613) (lf 33538930286613)) (lf 52232909873183) (lf 3457381)) (node (node (lf 5972893719) (lf 6936651388628737638412) (lf 5972893719) (lf 5972893719)) (node (lf 111063963566275) (lf 8191246166121964421146) (lf 111063963566275) (lf 111063963566275)) (lf 7315497005) (lf 100064484589622)) (node (node (lf 10551960965571011592206) (lf 6789077437138304417806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 51132727140365) (lf 8560118002699601379364) (lf 51132727140365) (lf 51132727140365)) (lf 8389500989) (lf 119854821228572))) (node (node (node (lf 1368199) (lf 13825065012) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 6936696429023057936404) (lf 130304812884133) (lf 130304812884133)) (lf 52232775721031) (lf 3408183)) (node (node (lf 5435957263) (lf 14630748250) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 8191183113528157863958) (lf 1515577) (lf 1515577)) (lf 57731139018789) (lf 3219847)) (node (node (lf 14564139161) (lf 6493974566855176880140) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821735768226848774) (lf 8117315077937450762272) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17114718439) (lf 13825531982)) (node (node (lf 55528894341157) (lf 8117261024846317568014) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960629901) (lf 7305739412282139934768) (lf 130306960629901) (lf 130306960629901)) (lf 3514795) (lf 119852807651358))) (node (node (node (lf 1253521) (lf 12214632502) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 7674638249566820237332) (lf 97318524477583) (lf 97318524477583)) (lf 12691900403601495359512) (lf 3178821)) (node (node (lf 14027202705) (lf 17046683772) (lf 14027202705) (lf 14027202705)) (node (lf 103366643761306) (lf 6789122479731647971354) (lf 103366643761306) (lf 103366643761306)) (lf 66528037642343) (lf 2013495301)) (node (node (lf 33537319477275) (lf 6936768482219049484300) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973352521) (lf 7305757417884556427296) (lf 5973352521) (lf 5973352521)) (lf 1085498367919587536) (lf 139646903238756)) (node (node (lf 8486322021408760414342) (lf 8117306060842591354894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300559) (lf 8191291214212866113584) (lf 114912858300559) (lf 114912858300559)) (lf 3326223) (lf 1080983764853276702)))) (node (node (node (node (lf 1138821) (lf 112161729380396) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 7305793436785970806798) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540220432) (lf 8560280145480326545468) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3277089)) (node (node (lf 1155085) (lf 113263388508236) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 6789095455934860443670) (lf 11879686289) (lf 11879686289)) (lf 1810525) (lf 3277145)) (node (node (lf 84023517546404981246148614) (lf 6789068428839538032652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650460467374) (lf 6936804518712649908250) (lf 139650460467374) (lf 139650460467374)) (lf 1941675) (lf 11678048302)) (node (node (lf 18144022454287) (lf 5534689832924518449166) (lf 18144022454287) (lf 18144022454287)) (node (lf 13893198019) (lf 8191327234213792120864) (lf 13893198019) (lf 13893198019)) (lf 7986798647) (lf 12482723868))) (node (node (node (lf 303109) (lf 131953073193006) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 6493947549655459119124) (lf 26941055082509) (lf 26941055082509)) (lf 14832836805) (lf 3440943)) (node (node (lf 81605370651179753903570950) (lf 13825409102) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363464596172608782356) (lf 8560009908611962896406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 69825364418591) (lf 3506535)) (node (node (lf 3825475609) (lf 8191029985643268849676) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 8560226083593100328986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211047) (lf 927843786745823290)) (node (node (lf 10625473221738958618640) (lf 7674521152677973508110) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 121510062301387) (lf 8191291207615796346916) (lf 121510062301387) (lf 121510062301387)) (lf 14093884496544902529118) (lf 15435874332))) (node (node (node (lf 598033) (lf 14630469684) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 8117288049742616723476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 103367511432038939215052822) (lf 3211577)) (node (node (lf 3288604689) (lf 16107044964) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289616048152) (lf 8191201127926667378710) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 57731273252903) (lf 3441021)) (node (node (lf 50029859676187) (lf 7674566187574735667212) (lf 50029859676187) (lf 50029859676187)) (node (lf 7896134315035445444742) (lf 7674638256163890004000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040714415) (lf 1089636)) (node (node (lf 92370051022980) (lf 6493974567954688507918) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132620) (lf 8560118009296671146032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3211529) (lf 12214255646))) (node (node (node (lf 1646745) (lf 12214829110) (lf 1646745) (lf 1646745)) (node (lf 11745452175) (lf 6936804515414115024916) (lf 11745452175) (lf 11745452175)) (lf 14564384921) (lf 3162439)) (node (node (lf 1812111379) (lf 846777891659677752) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860085) (lf 7969714100451206758426) (lf 68723570860085) (lf 68723570860085)) (lf 131957033582792) (lf 94566925828126)) (node (node (lf 51129237069845) (lf 8191147079233580695564) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027399367) (lf 8191201133424225517600) (lf 14027399367) (lf 14027399367)) (lf 1085498367650955440) (lf 1144046255204073479)) (node (node (lf 2751782949) (lf 6789194530728616263694) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945487) (lf 7969840217733447778360) (lf 122609573945487) (lf 122609573945487)) (lf 3277077) (lf 819230)))) (node (node (node (node (lf 1138823) (lf 8855419034664868462636) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 8191291195521168441358) (lf 3154485291) (lf 3154485291)) (node (lf 114912858316945) (lf 8117540278809540624454) (lf 114912858316945) (lf 114912858316945)) (lf 3227941)) (node (node (lf 81000834017446539126980612) (lf 13691027532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 8117261029244364079126) (lf 16174686353) (lf 16174686353)) (lf 68725718491165) (lf 3440987)) (node (node (lf 819738705199775878) (lf 7674512144379207122956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515697) (lf 7674692296060883664922) (lf 1515697) (lf 1515697)) (lf 130857723052202) (lf 95666438111278)) (node (node (lf 52229017165839) (lf 7305577264003856629774) (lf 52229017165839) (lf 52229017165839)) (node (lf 14698504331) (lf 6789194542823244169252) (lf 14698504331) (lf 14698504331)) (lf 8121032761) (lf 963883575726948380))) (node (node (node (lf 1351813) (lf 12214255668) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 7969687075554907602964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564237461) (lf 3178801)) (node (node (lf 927820697673220230) (lf 119861129461846) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512781245968695334) (lf 8191102048734865047574) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 140202699612367) (lf 3285391)) (node (node (lf 10805780631) (lf 6493947545257412608012) (lf 10805780631) (lf 10805780631)) (node (lf 13758963909) (lf 6493992592248802672672) (lf 13758963909) (lf 13758963909)) (lf 7449927727) (lf 1080966172666970119)) (node (node (lf 1297054836503805968) (lf 5903651735997144842254) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 121510062301381) (lf 6936804525309719674918) (lf 121510062301381) (lf 121510062301381)) (lf 8523849841) (lf 17046683676))) (node (node (node (lf 79791760605869320014184452) (lf 17046683700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 6789140490831622602772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119311441649815) (lf 3359035)) (node (node (lf 10805715087) (lf 131956831289446) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 8191291199919214952470) (lf 1531963) (lf 1531963)) (lf 131407277777063) (lf 3359103)) (node (node (lf 120409073868939) (lf 8560009903114404757516) (lf 120409073868939) (lf 120409073868939)) (node (lf 1646665) (lf 8560081971703559094304) (lf 1646665) (lf 1646665)) (lf 62129454063665) (lf 1106040)) (node (node (lf 88858040197222780681601030) (lf 7674566188674247294990) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232238784583) (lf 7969840213335401267248) (lf 52232238784583) (lf 52232238784583)) (lf 3326217) (lf 102262634922014))) (node (node (node (lf 1812045835) (lf 117660227125306) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 7969840197942238478356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 104576584825608357357895706) (lf 3293511)) (node (node (lf 10403111059) (lf 6051171644292049518604) (lf 10403111059) (lf 10403111059)) (node (lf 33538661785629) (lf 6789140494130157486106) (lf 33538661785629) (lf 33538661785629)) (lf 1080992019110232232) (lf 783720902088310828)) (node (node (lf 18143888187405) (lf 8117396131735627300876) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 7969876233336327274528) (lf 14564270277) (lf 14564270277)) (lf 811091) (lf 139646903238780)) (node (node (lf 3288670245) (lf 8117360104038119899150) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 8117504242315940200504) (lf 131405532684431) (lf 131405532684431)) (lf 3211543) (lf 1015838))))) (node (node (node (node (node (lf 286727) (lf 927836086473228332) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 8117396132835138928654) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 8117450201319434911804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3490077)) (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 8117504222524730900500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 121510733373595) (lf 3244369)) (node (node (lf 10182836929063844724740) (lf 8190993956846249820172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685099180) (lf 6789194537325686030362) (lf 12685099180) (lf 12685099180)) (lf 909355) (lf 1080958476085460999)) (node (node (lf 51131384602653) (lf 8560136003903971360780) (lf 51131384602653) (lf 51131384602653)) (node (lf 5302231115) (lf 8191246169420499304480) (lf 5302231115) (lf 5302231115)) (lf 8121147495) (lf 981879282806915100))) (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 6789077440436839301140) (lf 12550774955) (lf 12550774955)) (node (lf 1080978823360118984) (lf 8560280160873489334360) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 117661569302606) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661834789) (lf 6789122477532624715798) (lf 33538661834789) (lf 33538661834789)) (lf 69825364451415) (lf 3514795)) (node (node (lf 1677910037) (lf 5682272791614206427148) (lf 1677910037) (lf 1677910037)) (node (lf 5570601027) (lf 7674728324857902694426) (lf 5570601027) (lf 5570601027)) (lf 7315693613) (lf 837769595174993974)) (node (node (lf 10551960966121102983190) (lf 5903633721598635327502) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 42336231399437) (lf 8560081973902582349860) (lf 42336231399437) (lf 42336231399437)) (lf 1040507) (lf 1080981565829988380))) (node (node (node (lf 581639) (lf 1144016568389681204) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 6125039689778361270292) (lf 103915728511117) (lf 103915728511117)) (lf 1613973) (lf 3375413)) (node (node (lf 1140973581) (lf 126458467762266) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 8560081966206000955414) (lf 101717107859607) (lf 101717107859607)) (lf 139652943757518) (lf 3424633)) (node (node (lf 14563877013) (lf 8117261023746805940236) (lf 14563877013) (lf 14563877013)) (node (lf 98530627489893313900199942) (lf 8191093047033168429088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114734831) (lf 112156897542151)) (node (node (lf 11476983971) (lf 6936669404126758780942) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 8191291208715307974694) (lf 130306155323533) (lf 130306155323533)) (lf 3162371) (lf 94566321848350))) (node (node (node (lf 1253509) (lf 113261912113206) (lf 1253509) (lf 1253509)) (node (lf 11142328842320922066958) (lf 6789194534027151147028) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 122060220711062) (lf 3522875)) (node (node (lf 14026940557) (lf 139654083887216) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 8560289131788860375062) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130857387475110) (lf 3506559)) (node (node (lf 981886983751221386) (lf 6936723446222775697420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436416069) (lf 8117396142730743578656) (lf 5436416069) (lf 5436416069)) (lf 132507057856721) (lf 131948912345095)) (node (node (lf 127005875364007) (lf 6493992582353198022670) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 8560172052492199690288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3162383) (lf 14362001438)))) (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 7969840194643703595022) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226540220488) (lf 8560226102284798001212) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3178785)) (node (node (lf 13624270987) (lf 139650460008506) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 5903651740395191353366) (lf 16174686383) (lf 16174686383)) (lf 999920078253801626) (lf 3178841)) (node (node (lf 47832447049751) (lf 6051198665889813790732) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499311) (lf 8117360110635189665818) (lf 1499311) (lf 1499311)) (lf 109412288176133264657432618) (lf 1144008872278605868)) (node (node (lf 51131384569869) (lf 8117540246923703418892) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758980291) (lf 8191291205416773091360) (lf 13758980291) (lf 13758980291)) (lf 8523800663) (lf 426012))) (node (node (node (lf 1089541) (lf 117659421818926) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 8559964871516177481748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1080978823360086160) (lf 3457325)) (node (node (lf 43432789811215) (lf 9371927887421373104206) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 7969714098252183502870) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451359) (lf 3539301)) (node (node (lf 2214797333) (lf 7674521151578461880332) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 8560181047596826542106) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 100064484622390)) (node (node (lf 1318945) (lf 6936651389728249266190) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 7969840206738331500580) (lf 51132458639373) (lf 51132458639373)) (lf 8389369917) (lf 119855089664028))) (node (node (node (lf 1630343) (lf 113258019799092) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 7305631310497920057364) (lf 130303739076749) (lf 130303739076749)) (lf 52232775720983) (lf 3424567)) (node (node (lf 2214731789) (lf 139652607492186) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 7674692293861860409366) (lf 66524279136309) (lf 66524279136309)) (lf 13134568226422340206628) (lf 3375485)) (node (node (lf 7969822190145161576596) (lf 6789122472035066576908) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 118211393167559) (lf 8191102054232423186464) (lf 118211393167559) (lf 118211393167559)) (lf 16040911055) (lf 113258624155726)) (node (node (lf 88253503491431971867082756) (lf 8191048001141289992206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132676) (lf 7674674293757002055728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3547567) (lf 426014))) (node (node (node (lf 1384593) (lf 126456051843126) (lf 1384593) (lf 1384593)) (node (lf 11879702671) (lf 7969786154746709934100) (lf 11879702671) (lf 11879702671)) (lf 12691900403601495359512) (lf 3195205)) (node (node (lf 7674638256168252850316) (lf 846753702403866636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 6936696432321592819738) (lf 1548349) (lf 1548349)) (lf 66528037642341) (lf 2013495303)) (node (node (lf 51129505521691) (lf 7674638245168773726220) (lf 51129505521691) (lf 51129505521691)) (node (lf 7047094345) (lf 7674692299359418548256) (lf 7047094345) (lf 7047094345)) (lf 1085498367919587504) (lf 139647037456484)) (node (node (lf 8486322024707362447494) (lf 8191093037137563779086) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 122609573945543) (lf 8560280138883256778800) (lf 122609573945543) (lf 122609573945543)) (lf 3178773) (lf 119854821228574)))) (node (node (node (node (lf 1204357) (lf 9371873825534146887724) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 7969885230639977381902) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540187664) (lf 7969930296323065118788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293473)) (node (node (lf 24740957921293) (lf 9371873843126332932172) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 6936669408524805292054) (lf 16174686381) (lf 16174686381)) (lf 68725718605901) (lf 3293529)) (node (node (lf 118207768879251) (lf 6936642381429482881036) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548473) (lf 8117396139432208695322) (lf 1548473) (lf 1548473)) (lf 1958091) (lf 1035923580733145134)) (node (node (lf 52229017165851) (lf 5682263785514463297550) (lf 52229017165851) (lf 52229017165851)) (node (lf 14698537163) (lf 8191345248612301635616) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 102262634922012))) (node (node (node (lf 565253) (lf 11677925422) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 6789095454835348815892) (lf 33538393350157) (lf 33538393350157)) (lf 1810649) (lf 3457327)) (node (node (lf 81605370723237347941498886) (lf 13825441870) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363464594523139899412) (lf 6936714444521079078934) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 69825364353055) (lf 3359083)) (node (node (lf 5972959257) (lf 5903651734897633214476) (lf 5972959257) (lf 5972959257)) (node (lf 11953940559313576148996) (lf 8117540254620284813338) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584210991) (lf 981886982274367546)) (node (node (lf 10625473221738958618640) (lf 7969669057857863204878) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724082829) (lf 6789194543922755797030) (lf 114912724082829) (lf 114912724082829)) (lf 17114718431) (lf 16107044892))) (node (node (node (lf 335897) (lf 16107044916) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 8191075026037589147668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 103367511432038389123694614) (lf 3227961)) (node (node (lf 5436088337) (lf 983140) (lf 5436088337) (lf 5436088337)) (node (lf 12416639145) (lf 7305793441184017317910) (lf 12416639145) (lf 12416639145)) (lf 108203214782563847118798918) (lf 3473789)) (node (node (lf 50031738724379) (lf 7969714092754625363980) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486430125394151096454) (lf 7969786161343779700768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385) (lf 15436144742)) (node (node (lf 94569275629700) (lf 6789122473134578204686) (lf 94569275629700) (lf 94569275629700)) (node (lf 8707854107422429315212) (lf 7231970450385677025328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227913) (lf 981886979388424222))) (node (node (node (lf 1646761) (lf 139650191573046) (lf 1646761) (lf 1646761)) (node (lf 11745419407) (lf 7969822183543728963604) (lf 11745419407) (lf 11745419407)) (lf 119311374549144) (lf 3211591)) (node (node (lf 1812127763) (lf 990895278759051324) (lf 1812127763) (lf 1812127763)) (node (lf 33539064438813) (lf 8117288053041151606810) (lf 33539064438813) (lf 33539064438813)) (lf 131957033582760) (lf 102263507337246)) (node (node (lf 33537051025421) (lf 8560081960708442816524) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270279) (lf 8560136014899087638560) (lf 14564270279) (lf 14564270279)) (lf 1085497268139327664) (lf 8926494840)) (node (node (lf 3288670247) (lf 6936768483318561112078) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 8117414170323392626744) (lf 131405666967695) (lf 131405666967695)) (lf 3293461) (lf 15435874334)))) (node (node (node (node (lf 1204359) (lf 11543707692) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 8191327224318187470862) (lf 3959791659) (lf 3959791659)) (node (lf 132505178595529) (lf 8117540284307098763344) (lf 132505178595529) (lf 132505178595529)) (lf 3260709)) (node (node (lf 112711552835723) (lf 131955086458956) (lf 112711552835723) (lf 112711552835723)) (node (lf 8855234388183685070992) (lf 8191048005539336503318) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832853197) (lf 3473755)) (node (node (lf 963853893275631750) (lf 7969660049559096819724) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515681) (lf 7969840201240773361690) (lf 1515681) (lf 1515681)) (lf 8389533805) (lf 95666572329006)) (node (node (lf 17044242358287) (lf 7969660050658608447502) (lf 17044242358287) (lf 17044242358287)) (node (lf 1679437) (lf 6936768495413189017636) (lf 1679437) (lf 1679437)) (lf 8120901689) (lf 13825064988))) (node (node (node (lf 1613957) (lf 927843783054671924) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 8117261028144852451348) (lf 97318390292621) (lf 97318390292621)) (lf 1777813) (lf 3211569)) (node (node (lf 7600842263877932630150) (lf 131955757547606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512781245968695318) (lf 6936768487716607623190) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 140202699579599) (lf 3482023)) (node (node (lf 12416393367) (lf 6789095450437302304780) (lf 12416393367) (lf 12416393367)) (node (lf 918844288368394372) (lf 6789140497428692369440) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523735119) (lf 102263507877946)) (node (node (lf 10805772432) (lf 6051225688587089690638) (lf 10805772432) (lf 10805772432)) (node (lf 130306155323589) (lf 8560118003799113007142) (lf 130306155323589) (lf 130306155323589)) (lf 8523817073) (lf 139646433460252))) (node (node (node (lf 1187975) (lf 131949717749812) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 6936714443421567451156) (lf 1433647) (lf 1433647)) (lf 122609976533143) (lf 3391803)) (node (node (lf 11879456911) (lf 15436021862) (lf 11879456911) (lf 11879456911)) (node (lf 11585104750433446281258) (lf 8560226081394077073430) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 128108608413863) (lf 3383707)) (node (node (lf 102264984453258) (lf 6936714439023520940044) (lf 102264984453258) (lf 102264984453258)) (node (lf 4899528773) (lf 6936804522011184791584) (lf 4899528773) (lf 4899528773)) (lf 7583965233) (lf 1089660)) (node (node (lf 88859811084653856798556166) (lf 7969714093854136991758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 8117414165925346115632) (lf 44535523106831) (lf 44535523106831)) (lf 3195149) (lf 102262903357470))) (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 8117414150532183326740) (lf 1450033) (lf 1450033)) (lf 104576584816600607743361050) (lf 3342663)) (node (node (lf 84672462880915) (lf 6493893502061884063756) (lf 84672462880915) (lf 84672462880915)) (node (lf 68723570810925) (lf 6936714446720102334490) (lf 68723570810925) (lf 68723570810925)) (lf 131957033337000) (lf 837764097616855084)) (node (node (lf 33537319477269) (lf 7674692288364302270476) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012101) (lf 8560172043696106668064) (lf 15638012101) (lf 15638012101)) (lf 811059) (lf 139647037456508)) (node (node (lf 3825541157) (lf 8191147080333092323342) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 8191291218610912624696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227927) (lf 17046683678))))))
set_option maxRecDepth 524288 in
private def p21831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3226cc4cb09b119c635e86708c4f1af4313461f8d7a187a2f1c6bd0bc519ee35e86888cf31af433d46258d8a18922ffc6c50bfd17ce36285f28cd71b1433c46318cd618c2306c6a70c19181e35386068d4b1afc35c46998d921b1a324c6c90c9119ce36486aa8cd319a4339467f8cd21a62337c6690dd5190e334867e8c531a9432146238d4a18a2310c6a50c41004e36680128bbb1b3433745c78d96171a2edc6cb0c45143e35d850e80bb177402e45d58bb601722e9c5d500b917262e9805c8027172400942e78b560b9a170c5ab05c10b962d582e48b6316942d8447d8b5211f2240c5a9090111ee2d4847a88ff16a423f44cf8992133a268c4c909a133ae0248cea99bb14c466e4cb9809632e2672c41b19c9337e2978cde98f3013463c40a381ca028a641c04b1905319601d8c6498bf083c62f4c5580763152636c0e718d931660a28c5898af021462b41e9809a07a20f5c04d03d507b602681ec83e301340f84359809e0d621abc04f06ad0d56027835486b7013c1ad41ef809a07ba054c0390151029601c80a4821700ec08540bf809202fa061c0490185047e025811e8247012c091412180960482060c049018102ee02480ba817b012405e40a78072029a055c03901550476025811c83a700f40e941d7807a075a0eac03d03a90cfe01f833e99db012467648d18b4a234267dc30d02c5171e2e3801299f3036467bc3610edd33d605d808d19e7023c28e4cf1890a058a677cbb917920aec55f4ced81c20fb4675c08f017931ee2a084b70162311c63d826699d3233425787fc91a316a42d388d099bb0a6466e4ce782d205f44a34ce58a920e342024ce399c606040c2892299c72a2c0be89909557276c555819f15e1338657b8ab1033e278266fc549083615ca66ec549084215ca66cc4cb0a7a165466c4cdb859a0aca66cc1db09b1197614b825c8ba3174432e4b9b97522adc15d8b9a8c5f1afc3174c2d95d629240b8894c948f0884616494b95d2252c0b88a4699af09fc1314cd58a8a15ba669c433094e11ea341c6bf0d053346356895102e22bba356c16902fa250216fc5ab04420b7a325c2b30d5a1afc3254ccf8a3215ca622c6370cc5160e6228582997f32fc02e4ccd807200f42b7851904ad332e2a284e48b6b169c2da4cc98d7e1ab226bc53909ad105e20b81bb0d121af430a45d78d8a175c02e476f882e1dbc02e4cad80ba32b40e74cc78d561b2436a46d38d1e17ee36585fa8d831b4c3608582996b06dc65a85fe998b1a442f8c6cd0be1330e17a881099830da42384cbf8bbe175265ec0f30225129665e88b9094a231265ec4a70956229a65dc8cf115612c445e4cb982820472327c6c90c9d1b0e36486c30b051a4e36286928bcf1b2c2f34cb78d2632d6362861299671a0433145df8d9a177a658c0eb00f132be0d78322995b186c2ea4cab986219322ecc05d0bb21a523b7c76f0bad32a6349876f8d8a1a1a30ec6c50c391a863b6876f00f105962c784a7086611ec35086a70cca1b9c17185070b69058e0b2802102c5329e14e829b00f1329610f82f905c532762cb8c9c8d171b2434540ed81da01e2333c66b0ccd1ace32886818d7e1aca1d9c4c90d521a0426882390765328e21686ce99430a9464fc5ab05bd32062658c80993b043c1614c9b868a135a64cc41b0805325e1bf8078992b13a42b64c938722127c2484c8d991a0bb2648c615191f176402e4c8d8a36124232bc6c50cad1a5e34b865b8d4a196a229c43308a5322e26f84fa8ba317443164c898a9615ca35cc6b90a1d1b7e2a385b88da314c41cb86b68b97172c368469b8dbe1a6a116c22d02ba0bb2643c07100ea06fa642c54918dd320e07e81228d6f152428e439587320e5401644db8996136a2e6c5d10d6e143a1c9c5cd0d410e3e1c9838f005918ee35886e28b9f173c31d46b18d921ac2640c34509b531fe11082a505cd2fc62af855917e118de35f863698fb169c11082670b6a31ee31b86bf0dc931e60f4855103d91966169805d0cb2176635e85d898ef00f410481c303a909ae026820b04d607a2051c039048e028a5c1c5f10d9a18425c0cb8117060d845c54b8186c60db45c04c5f89be0de462f4c7589c21472639c04f06560e341aa4c71809a088c11281ea97132e241b0835f16f52e265c0836716f12dfe6388b8906be2dfa638c36506d62de2637c2270a3931b601c824f078e029a62fc04d18bd31ae0af816118d30bac633c4890a39319607d81450215318e111853318c30e4428e4c5f83da00ac1ac4c5d86ea0fbc2174c5b809e0de403c4b918ab6157c5c84c598072315262bc24b189d315607d810a98a7313c052853304a93146174815e989f00e4051461b8d9a186a33ac26b009a082c0f7465f8d9619d2304c2e7035a197c3698608989b169423e869b0ba21b3c2d84c4b8b4a197433285d10b9a1b3c350847d0a0216c2624c0b10351311e2d385910b69311636186c90cc1310e2d38c3f186616d2216c6df0cb9109e2138071085930be2968c2e985713242938c2a98830e442484c3f8b4e054c17b821f05c530f60ac82e6834f043c0d34c3b897230e61cb848a986f12e461ac397092530ce3708c318da6197a617c099047930b615182de985707342684c29854a0b9236ec5a902b20b8a27bc6df0db9079e2a881e709cd13d627a807709ed) (ReplayFast.packedGroup 6 0x13541a44e3780f60eac04e4df58a6237d271ac1411ab138ce06d8c4e9c1f00e4071807887db0fb41fb851c880310041c683ff1b3a155470743f9897e154a138c3f907fa1472134c26904e21472718c35d00e219b4203839f014938be228811281eb03d415781029c5b01b403a842f0a5e10a265bccb708d538ae022836509aa175431181e0997303f465c4e2987f60d52713c1f503820742712c3fb19cd358e6b18104800319e46478001068d388e21784291c4314bc1eb4e1f811a09a405f4e1d83022e0e0db8b830209386e1b983fb1a21386613681eb004602fa70bc03706d2323a356c6ad121605b448b4e15858e07b2709cc8f0bea0412708c0db1c1f020c05d4e0d878a0292656c1c11959382e00e805f0149382604180be8da71b4c2354e07827603e40854e0589d613b446a4647885a191a701c0210149380609481129bff03546294dfd814a37ee010810a9bf3143423f4df787ea36126fac2990ae537ce1bd833e9be30a4c10b856e9bdf1b8461882e09bcb175c6f24ded81ce10a26f5c4b10fc937a625b88a69bcf0f7c5234c8b86f2322a2ecc5d908d51a5e169869708d9322e1078c8a8ed71684266876a9bcb184c0dd4de38386074a6f0c0e5189d377e0a1810a9bbb139c68484e295ff2bfc4af817114bd096e299825a9bb7051c62a4dd9930a2ecc11a8be09baf14bc21280e307a9375606e8d068acb15ac2b2851c9ba7146c2454dd18a36124a6e7c433090137360878ae29a2f0e3420d8d168aef0e4424545758aee14442ba46c989961b226e5c35308c137262e6862c9b8f0dfc19f4dc5843e327a6e1c1c303d1370607581be8bd305e40cf85e89b7f045c2314dbd855e073a6b0c35906aa31cc6b04dbb8106036c62780a51b0a02ec1c685551a9917b632185ec8cd7033404d85e10cd60f7c1a343d98a22145c1e943d187b2144c1e84db9879a0eec28e422b84560bb26dbc10305a2196c2fb462b89aa077c1a686430c5536d601880d30b9136ce1bf83ed0a3a0efc19f4db1819e00c402180f30ba617c46d7c17d020936b61bf852f067d101e1928332880310042034dab808e010c56d4da9866619a42f24da780e611da6d2c06d08ed368e073842e9b4304446cfc00f03b932f61c88cbc9b3b144428b83d49a9b14cc6a64d9b829611da6ccc07700de10ba6cbc3650bad3656289851b04a90f1e1db83c70a39364e09980f308a204522f9c12701e6069408280b50be617aa6c8c2151b1f009c0ea4d8d81ea05c40824d8b810a02926c4c09102c118660f085db0c31361e0e081e08bd301ec05a809b0bbe17a205bc07b016d361604180db0179360e0438d8181ce0292108c21103a935fe24b849b0f3535f62ff81129af707040f08d7989a613ea64bc03f192d35de5348a5f046a245a6bac0cb01922d526b9c07f016935c606b80cd13a910560198037006a2982207c40f00aa1052132c22104c935be0e081ce98f7076c63d4d6d80e206fa6b5c8e5061a239a6b4c0e30155359e09e81209acb03740604d638be217f26b0c54f0a39357e04281609abb15042da42b58c920ad26adcc8f0d2a11b26acc0fd023d355e15082be9aab07342674d5391ce23926a8c2210d89353e28185b09a9b088c28e4507854a141a6a5c1db19390e561ca851c8b9f173c2874d3585f6055c69a4d498b76238a68bc54f1a2d34fe2958d3e9a8f14a444f4d45854a0bec6934d438a7e311a6a0c13b0239141e35183930cce1b9c3628507188d1ace35982bc9a7f0bfc2d848e791c616ec4734d3d90be1eda650c21f05f23282648c0b10a8609920dacc91036934ee2eb85ea995f0b346574d398a360962229c10f0b2e114a1f2c38b0162150c1f24d37854a0b8269acc4b05c122460a0812090bf34d442f82f3112134d618082fb108934ce1c684c09a6301bc03981be9a5f05240df806f05b534b6175851c9a570dcc19f4d29867e1122693c15305c13496174816295c32b840cc8a1e849b093428e4d23827a0472690c21f05c5347e04680c29a3b021c6274d1b8db2346630381909a2f0d4c1ff4d158a9a16e2689c34109cd344619483549a1f153427384e3041e13fa684c20f03d11ae668486b89a1b0c042d84d0b866619a402e4d0987261b9c2da4d07811602ea682c4690b45340e07e813f0239340628085b099ff18a42ea4cfd828a042a67cc2a305c133de04580c2850f1754314828699eb04542fd85c899cf022c05e4cd381fa057a65ec49f0915329607080c09937116423b4c7d81fa0472629c5d50c520a22628c5230b6130f611082e68aa7154c2dc4c2981be0302200c5170801291e0238cf88dd7011c67b43b38a4e0eca304c5ab0c111b360248cf482cb16ac0b246cb8072314a364c59319351b1e2a08c7c8d8b16ac61e46bf8302339a356c17f0d591af62d58a468d77010c65e44d78996135a32ec5310cb91ae62d38cd28d5716ac65246a7810a3142171c5ab05c5040e019810283a300d40e841cf806a073a19ac03706690cce01b8332866f00dc19b409d8062027204dc0310135045602181148227010c089411180860442083c033020d02ce02080b2816f010405b40b5808202d205cc0410171077e02281de83c301140f041dd808a077219cc0370671078e02281e2820b00cc08246898b5630a21a4c04706910d2e023834a868f011c1a3434d808e)) (q (ReplayFast.packedGroup 6 0x2d4c1c2811b0066014c07880270282053455f8bc9055e040c2f785f50bce17ec2ed8c5f17b207840f682b91ce607a4647825f04ee27dc73380b906861aea0f6c0f11792014c6db41e1977233bc6bd41df815e046c04b8a6900a603c400b81050bde17d42ed867104e619ac1cf81ed17ae0da470b840706662f64008837918b6322c27d8bb909a6077c0f0825f192e2d4c06480d713ee2f6c1f88e08992f04f40a48cee8cd729a404b811b015e380c139c05301e203140738e3b17b507b607881050bf219fc08d8053003e0f045ed8e3b06da033406280d713ee11ac64b8b53089604f455f844f08a22f8470d8bd8815f29a404b811b12da09cc5ee81331b0203c408285f500a600a433581ed015e384c71d8e1706c62f6c5eb8bd906aa13fc20d833e815f39245ee8133019e034c0638b5317b602bc4fb4d8180a603c41ae83831cea384a0f6c44b12da025c0788a6904e62f7409981050bde17ec3358e49022e36fc55f80ff0226045423282b9004e38940f689f719de399c0a48b528cd703c409981050bea046c0298029018a38ec70b8bdb17ae13fc212833e84e7046c02980f1003e005c1c2843b17ae09cc55f8127020a17bc2fd866b00f211dc062844b1c260d7c1b38bd917b6116474a8be11c822d4a335c12700a6052c7498b5317b20d7c6d84273870a046c02980f1003e005c0a08079018a09cc709835f1d2e2f62139c0fd161201f400b8385003e050403c8059025e04c45a98bc91d2a3a2c06e8e8f17b627dc225845d17b20c9433540af827a05240578d8117b102be55f83830bde17ec0198021004e00a46c980af19de0c9405e80bb09ba09cc6d98bd69b0300841f880bc86630e7c1ae8331067e2f5a08dc04302362afa65bc38500ad097607383c51b061b2a04bca69004232dc72e8abf012e2d4c0b4817d03022c244b68bdf086e2f740e7825d06da0da45ed8bd7077a360212ec127008600cc0298c8f0c2a06f20e7c0c501ae362c1e28bda812f29a465b8e5d157e363c5cf8e9f12da062c5ef80971c92073c21b8bdc839f03ac5ed80c5024e010c019805301e20db464785f5020e0abc18f8bc8812f29a46c78cb71cba2afc74f896d03162f7c0938043173e00cc02980f1029605245ee8bc9055e041c2fa861f012e073c6b78011177202bc6458bd8815f0d8c057409780a6025c04c8c8f1c2e0db45eb8bdb077a2122129c2530a2a097274fc127173e014c0788021003e009c70780e3189e052c0a486cb04622f745e48223055e041c2f785f50bf6187c6b78bb903d231c415c84df1b262f6272ec01f01fa2c240b4817116a625b409e8e0e996f01c41ae837907060e141bf8bd917b62f745eb8133196e3a1455f4cb7870a2f741bf8bd706f22f64192838317b60d74038802108a232dc32f8e5d1d3b0f6c1ef8e6e9d0b00cc029802101fa2c240b8896d1b7602944fb839f019a342a08dc0270052011c0228e8517b22ee408d837909be0d6274dce5312d93a16023804517b207b45dc4b8381ae05a4097805301e200847098b83008e01040cb8bd913ee3a145f04e9982823a5e22e84769d2b052c0758e489d27052c5a9814d18bf0de408680f10052317c5f0845906b238a426f89f719de399c0884c5f821a066c720811108960ae462f8cee9d1701b470780eb12da0eac5ed4e7581a62f6a057c4510086014c07880210bde17d432f85fb191e0d1c71780c507b602bc7374e738572043400f8017004e031403c814d029633bc5a981e9019239ca65bc1270086014c010838306fe2f6c5eb8db51c6225b202bc14b1c1d014e0138053179207fc02b8b9e8cf3090c6dc80a489bb13740f5854b09f9014e0298be304023a2c5cf405783e60752029c0270cf207cc02b8a6900a62f640f68bb903ea016e0ea8b9e80af051416d40538cf239d455f81f31af22f7422881f30cf239d455f805b00ae014c6bc8bdd05b6052465b8b529d2311442354d79829a0b6a0f6c4df03d932de65b81bc8da707a45dc41bd837a06ec0be8e5512d919e67458b9f03ea2ee41008be319162f647458b9f04022f8c15c8e75157e016c02b81f301e21b4c1c28e8f08960454300843b0cf22f5c1928d7906951b4e5ec82b91cea2afc02d805701e22f7422886d30229397e0b88e5e9d1f0534746c38508ed3a2e0f98d8e9d1306ec5a94e878b3611b2742c3fb01793a0e0b8896d01c63a061e480a49ceb07cc7408e7517920b1c5dc81f51b1e2e7a740c1f31cea2f2409f82da9cff007c00b837b196139f6199896d1cf70e7c73cc0e3014939de22581209ceb07e40ff8bb918ee2e7a739c27713ed39c60718c4e9cdf02f44fb4e6d873e0eac735c0a512d939a60f68bb89ccf06640ca8abf01fa2c22732c3c10851398e2058be30aea15644384e6181a60eac04d4e5f80fa026a72ec361068d396e3ff8e598ffa16ec3fd4cb58252064c65a81129caf01ec06380b49cab0664729cdbb13ed38760798e1c9ca3020c06d80a49c9f0f040524e4d81f2047a71ac19703362afc71a8b089c9702143654d97808e365a724c017003e01e2723c015003a01e2722c3eb1bd9390e1c083ef08b20d52685c047064a342a720c19b1c0138fe04380890a39184622d8e34800b00cc0de86110c2617c42eb80050209378e1048de29c7b0f7c05a4e138066384a71dc03302660db47094e39864a) (q (ReplayFast.packedGroup 6 0xc946c78b9f099a0cdc2ee86911d0d0ef653480210052104c5ed837b1c9e25b40c58bdf077a0cfa209c09717c606d45ee80af14d2008422e80750be625b4740841317bd17ce04b8be3036a2f740a48bc90b42010c1b880af14d200cc02980d31ab511761b8805308b9073e5f18bdd06e2073a0decabf004206f4038837506e62f6c5eb8e6d06b206d45ee8a690086025c5f18371015e00cc02980270ba7174c2ee805b06711176021803308ba153e0df8b5288bb035c2ec435981a619aa0decabf0086025c5f181b517ba0dc40578a690066014c00f8017037a112c0e78b5308ba2f841ac80af14d2153c35d41cf8066014c0b4817d03022c244b68bdf039e176222ec1bd08962afc021809717c606d45ee8371015e29a4019805301e2007c00b845d02260d663008605191e19fc062835900f111760de844b157e025c534841317be11745848171033e3a6a22ec02719e20c2c6788485061a0c2418f84c503d20fbc6778e6317b5104e021809717c606d45ee8371015e29a4019805301e2008400f8027031625b46dd8e0f01c627dc0a48c4f014a2f242d0846d0d1e1a542fd8c8f022a033415c8c9717b631e40f483b71a9906f655f8043012e2f8c0da8bdd06e202bc534803300a60084014835507b6104c0de845d0bae1a1c2a78be107de38a45ed89f71cce067c5a98b090be62f7c0c5896d1cf610422f9c48519e20c34261454f836a2f7405780f1003e005c227819b0342069408a8b53161227dc06e8d0704ee325c03c445d882606d45ee80af01e2007c00b8029018a06cc1a1807916a62f8422781a1034a045458489f7192e09dc68344138052010c04b8be3036a2f741b880af14d200cc0298021003e005c3008605191e19fc062807906862f84227845d17b6317c209445d86e2035c209cb5306b311bc0a485a117910d0e1aa83ef1c5209e65ed8273819a27da0dec02906b20d542a783db157e010c04b8be3036a2f741b880af14d200cc02980f1004e044c088844f05722f841f78e2917b627dc06685c90bce02e412f81e909c906d6057809717c629a4019805301e2009c014827316a606f45ec837704f22f6c06b836f036a39740be8abf12da010c72a85c90bce17ec089811108960ae41aa835907b6153c27281e904be02e472941b5812e2f8c13c8bdb06de09cc5a980d7037a2f641bb80af14d200cc029802906860d541ed8413157e03f458481b513ee01047338d3b1ae5104e06b805301e2010c709434381ae117422c8abf06862f820dacb5301ae29a4019805307f62f841a18abf08ba38d437781b48687010c0cd81b484f306f45ec8377012e0084014827901c20fc41ab80bf0aa209dc272427994d209cc5a981bd17b20ddc057801f002e27dc13c8079029a0c8a13cc279157e039c4b6807b019200a47218be10042317c1bb80f10be60f6c1aa844b1ac6390219ac557084d09e603681de837b09cc5a980af012e2f8c534805301e200840238365037a2f6c1c08c5f04f22afc0a083431c9109e60108a6904e62d4c0de8bdb18be0e04057809717c6014c078801f002e009c3428335018a033c73980c900f225b408889f7029a180c2fe8bc90c4617c408182af173e31b40e9824307da382412f8c8b04f2104a645c381078e15bc215433584e62d4c0de8bdb0d0a0084534833518bf05f40c0896d17be316e0738e0c8d0b00840cd8e6717c227dc1fa80e10179104e5dc84d503c50cd60238053012e2f8c1b280af14d200cc13981b516a506f60238053012e2f8c1b280af14d209cc5a980d701e206f4036833517ae384c0c0843517bd0cd65348033008e025c5f1836500a602bc06b85d30bba00841928e6d08260cd20deca690066011c04b8be306ca014c057827316a6035c2e985dd0042009c0de8e4906fa2f5c1928e6d00b60cd2209c09717c6009c02dc4cd00b506f6038804700a6025c5f18365015e29a41398b5301ae03c40de8abf1cba384a0deca69015e09cc5a9809717c6035c01980531b2e184c1398b5301ae02bc0de8a6884e702bc04b8be314d200cc029801f002e009c0a581e117b60dbc1398abf0086104c5ec86851c1e01e44b680c501ba36d42ea89f70bce196c1ef80b704be0c7c5e4859d05a60ae40f48cee8d0b052c6b6466b819a3a6a209c273157e010c04b8be303c22f6c1b7814b015e014c00f801706ee383c03c896d018a03746da89f70bce01ec2038be1034a0f8405a440786ee052c64d4273829609cc0ef8bd884e7025c5f181e117b60dbc0a580af14d2014c078801f002e011c1398bd706fa397403c8343818a384a139c04701fa2c241b7803300a607b44b6817100fa034c65f8e6083db052c08dc0e3037d02be534812500b204bc093813316a62afc5ee80fd161202bc4b6817100fa10ec5eb81df17b20c9408d8bdb03c30e0474a41df86ee3a5a08dc3ab1b523982057ca69024e2afc0988bc902662f740978b5300a20164092809717c6008400f802701c6383c1bb837d07022f645eb8bdb1d3a39ec057865f0d0a156420940af864a38e41a48bb909a6385204bca69003e02bc04b812f02662d4c65b8bdc812f02bc08d80971b1e2e7c534803300a603c400f801703be2f741c28cb716a6078403c8477018a036c073844b13ee2f6c7338d630d762afc07e845d16122f6403f83611a7638f20f0c01f196e) (ReplayFast.packedGroup 6 0x1cc13c82c788ee2f7213cc09b0896010c001807700a600a4228844f17b22f841aa83431c520fbc4fb8bdb06da09e458480fb14d200cc6478615058e34c474442c78006399c6988b5284f3026c2278be108a22f64014800300ee112c1aa83ef17b60db471489f707b60d0c021810d00a603c40cf8d730bd617fc2eb8111006a2e7c109820919dd0786121851c837b000c037802102ea313c33c8bde83730abc6b78231189d026e04d81b796a6042669880028137010c086800300de014c07880210252026c58480fb14d200cc0db8bdb01ae06d464785c90c02197c35d81151c82399c5f089f71a0e09dc05e8e25177233bc1ed8bd9042e04241a641b781362c2407d8a69025203c4010868518be358c700409b8252010c07881931c0218042fd860f013604a40dc4117878e0292084c4d517c5026e001806f00a600840b5816f12da2f7c0f080a517ae0f1401b8bdb01ae06d4647400580fe01bc03b805b17b610a41cf809b12da0f045eb832506be0cca001c00516a6000c07d8b09037a2f6c0848bdd058e039c4b6816b028e0cdc13c89f701f22afc0788117089611da08bc0c91969042619b800516a609e44fb80c9000603e455f812901f62c240c9804300a603c4014810917b206dc5ef844317ae00dc1b48e170b9218042f38116836f0324094819301e200a40b781b7196a183c22585e706aa0f6c6b94109800a2d4c13c89f7019206f45ed800301f22afc09480fb1612064c021805301e238bc1b18601191e385c0188bd712da039c0844337800a2d4c13c89f7019206f45ed800301f22afc09480fb1612064c021805301e20dd41c0837b17b22f745eb8e2f1c2e180213cc1bd17b6000c070810917ae0b1c5ee827912da0cdc2fe85dd06722f641928e5106d20e7c199433981c20084014837507e239441ab8e09076e15446a68c4e866f000c0de8bdb01c20b1c5ee80f9157e00145a9812901f62c240c980f10052044c717844b089e2f645f083751c5109e600180f9157e00145a9812901f62c240c980cf02d609e40db42c7803e005c0a3838100f109e60848bd7006e000c07c8abf000a2d4c094804300a6184c30a85d71c2e0d745ee81471c9104260de8bdb00060dec0848e4883c305bc7408bde837b06f401b8bd7000a2d4c00180f9157e03ec584819308862f7c0b786ec837b000c0da800516a6035c07c8abf025203ec58481930086014c6f2407d86ee01e202dc07f1c790016001801f028600145ed805b1c92383c4b6807d036b0d9c1b680b797ae02be21d8bdc80fb03ec58480f9157e03744fb819f00fa00c4062804300a602dc5ec83df1c7a02bc2f58bdf0bae04b421c8bdc816f03ec58480f9157e067c018804300a603c401480b717ba04b42e485e70bf6045e6b9811307b6112c1aa40b781f22afc07d8b09080e2f841f080af08722f7a057c3ad0bd1025e70288dc80b701c40018009828606fa002c003028603e455f801f002e07840758e7f17ba01e45eb812d06ba0e0c1ba8be317b2114419280090cda0012004c00301f22afc07880270cbe17ec1a58115057206f2002c02700b60cda001c05301e2008400f801714d200cc04b8be3015e06d45ee8371016e03f45848117000a04f40018bdb01d639fc03c8bd706ea2f640238d0b1c260e7c0b88e6a8007001408b80b701fa2c2404b8be3036a2f741b880af14d200cc0298021004e000c72e817102ea01c44b68bdf1cf236ec740839f13ee2f5c02085d2800702dc002813d022e025c5f181b517ba0dc40578a6900a603c4010801f002e384c08280470082000c00485f517b227dc2f1867101ba01e41b98bd71cc239f2002c117016e03f4584809717c606d45ee8371015e29a40298b5302d20012139c0d70192033c5ed89f71bee25b208bc11717b2031405b809717c606d45ee8371015e29a4078801f002e09cc03c8e5d027e04f45e48b530b42035c06480cf039e2f6c4fb896d089a37dc5f0427384e60d645ed427380ea045c5ec80b701fa2c2404b8be3036a2f741b880af14d2014c010802706f62f5c192827312da38c432f8279069613540de8bb905720b1c5e485a10d2d09e60108a69015e06d45ee809717c60dc405b80fd1612045c5ec832504e625b4062844d17c237dc4fb80c90a9d09ce06280c71b1a27dc2f780bd0cbe0f6c1fa8347089a2f8208bc0c5016e008413c81171c920dd41a78bdb017a09ca13cc0b701fa2c240578a6901e20ce40828d8d1cba25b46dd837504f10ce606280b7012e2f8c0da8bdd06e202bc00f80170bf219fc19c8bd706e601e409f8bc90b4211c219cc0c5016e03f4584809717c606d45ee837114d200a419c8b53170603245ed89f706ea0fc41aa43398bf219fc2fa86710cf602dc062809717c606d45ee8371015e008409e8e4906ea2f6c06980cd12da27dc6608e7b1b0a0ce41ed84ef081d02de04b8be3036a2f741b880af14d2014c0788029157e010c05b8e13077a112c227845117c22f641a1c34306ea2f6c06980cd12da27dc1fd8d84877b0dc42cd81cf820a331423641bd89a6135473440b7957e010c04b8be3036a2f741b880af14d200cc02980f1004e06f45ec8451039e2d4c2098bd7077a031407180dd01d6365c2e4896d13ee2f6c2f5865f0bf60f7c05b834d022a097c26a82b90da5104e0da8bdd08a2025c5f18371015e)))) (q (q (ReplayFast.packedGroup 6 0x2e7e5cf8b5297732bac0bb894c973f25b40b58b08970723cc0ba8aea91e728d40b78a4891df2d645388169161d2376073805289b71a0426d46ef91de23cc376c08501511b4e14b86c98a6215ca35dc6370ca11ace09f811e8d2f02341764691854a056421985831a6d1a3e1c8852f1a591a1e29184ce8d0b0e74016467f8736122a33ec53307ad173e1c585cf192119e6298822704a919de334822a8ce3076c35984eb19b119b611185310a3919ae1bc835484b714c41cb8c84814f150425b80b1014e16d2108c53304b6084412c46698046009c0b0465f850208746e4823a8c57026417e895e8c471a0c31b853701623244133855f03b2344c1f3462185460bcc693461f85460bc46e246158cc619846648649099e1674159461382721a5a302c1291c3917f61af8d0a8bf307ec71541a7896a069a2fbc49b1a6917d61528dc48be715346ee41bd809606f202dc0cd00b5137610784dc8bd3033471b409b8736026a2f1c3b71c89178606f8e188bbb14c46f845d5825e36ba2e9c1ff1b79141e25785068b9316f46a44359842a0d621a5c3790695155610a81d4827704ec7264551842e35e22a7c1f51add135e29d86c889ab03346ba447181b235c2237c4b71a8511b62c684d688bb16ac63f4083810638ca104c2091b85113606d8e0888270dcc688440f8332066c504440782fa29d21f2c4ad07c90f8e255847c877b039c055435986fe13ea1a7c0df017e387c679434d992613121a5c4df06ad0d0e07083f519cd0ce62898404866f14c42b8433381ca014a198c0df1a0d0b1e07383c51b150b0e0a58dc084f30abc42a4273829606fa134cd0f09e90976288851904a9024e04980910a390866075843083c7039c72741df8a920e34297851c839f11246958464837b04f465841b9854a0b0c6558c9e836f14bc1c68ce504d206d606f86cc83530dd41ab410998aa1122082c5e70bf602d40058110820701c46d240f58b7e2392009c013079d02f617c8794814f029c0d440b781ba339a057c4bb0915029e30686e681370094014815f092101fe17982e080bb038c029c085189d01462de87b6802714cc62783d0800b15142714003827e0b1408e4001800a2f74000844b0006004603b8da6800b0004028809b157e03e4534800300e6014c0788005020a17dc32d8e7705720b5c5e482d31b6e166c1578be3042a2e7a002c09b157e03e453480fd00ba2c22000c05101362afc07c8a69000603c40008bd90022004c5f18215042e00145cf8bc917ba0abc08385f90cfe01562cf846c8027026c55f801317ba03e4534800117b2004402880fd161203c402a805d039d0156009859b17b9004e000800517b1004604d8abf000601cc03b801117c60dc474b8bdc802300a404d8abf036a2f6c02a805101f229a407e8b09000601bc02980f10042083c10a821717722e7c5e482af000a2f7408385f50bc6187c6b78e2704620cc472f836912da2f5c1e080a6800b026c55f800300e601dc74b400180020d8c1af80b68003014404d8abf01f229a407e8b09000601bc010800117720824002816902ea05c45a98bdf12da3a0c12e8bd71d0a2f6a002c09b157e03e4534800300022ee41068bc904122e7c157820f17c6014407e8b0900a603d42f785f50bf2197c30f867f000a2f84009834d068e004419281d117ae13ac23680ae8027000c037802107b60f8c737400581362afc07c8a690066014c0238051000600045dc8209173e08345e480fd161203d42fa8c8f04e606da000c05101362afc07c8a69000601cc037805301e2008400289f7017a02ec1ed825f00262f2403f810900022e7c10a8be309aa0d3433b867d0cbe17c4311868f0206078c16782b90242116c2378bdc800300144fb80470212000c0378021017a01fc1fa8bdb00262f241ed805101362afc07c8a6900a603c415781030bea0d64000410981362afc07c8a6901fa2c240b88dbb12d901fe0098bc900a2026c55f80f914d2000c078807f042a2e7c1578107000601fc00289f700de008405e80bb0aaa0f6c1a08077005217bc32f8347064a2f5c19f8275071a36cc1ff407f802600144fb800300de008405e80bb0aaa0f6c0ec8be3043213541a686770be201fc04d8abf01f229a407e8b0902e206f44b6407f80a2026c55f80f914d203c40824013800a27dc010800300de02ec12f80bd07b6014c1098217173e2f8c0e0862a800b026c55f80f914d203f4584801307b6001402ec169036d001604d8abf01fa2c24023805101f229a4019800300a604245a98e670192175c02e85e10bd619a4002401381362afc023805101f229a40198053002600441a3865f0b9203240db4013808e014404d8abf01f229a401980fd1612000c03780530042004c1a6834709aa0c945f18bd7042a085c5cf8bc900fe323c2ea85f50c4203d40dc817112d901fe001806f0042033406381de8027026c55f80fd161201fc023805101f229a4019800300de014c07880210cee197c00985c9064a03340638bd703bf2f6c727896c80a3026c55f80f914d203f4584800300e601bc03b805300420164028813302622f745e4820d03be084c10b8bb917b22e7c5f184d5038211dc225845b17c209e44fb81a300fe0f8c05a85ed069909e605e80bb07b6097c315409b800601cc03b809b089609e409682c684f3026c225800300ee) (q (ReplayFast.packedGroup 6 0x349e1cb84bd09150fce1f9851c9a2f0a5c6de4d0b9b3a10d41ec43e98d060fa2656c1f5195933a62ff86251b4117e60e085f899c7091c1994cb582863152659c94f0316292a651c38d08360f3a64ac02100da042a621c0d912e5177614985dc91cf05f465a44b18b1e12c246cc52f1af5149e2938d54901b01bc27f464b8a4e35540e6864a8f2314bc2b7478b994634da34ecce3172e295c0c5895a8a6b11a46598534857b0a9415e84688c8f145c245450b870210a2172c69d0d461b0c333850b05c9181e1108d0b08d117d62958e168ba3151c36945078132205a267c5d1185d12ae036842888db0a946934469854a0b7a1cac22503d10ca6194833e85bb152420142b38a920e5203fc15700fd069e28b83d683230a9416781cd0c3e0bc4473866082cb16ec2d9858b01ea1eec0b288cd02ae069c0c882b31a6e0b36179885a856714bc331866705661a0437488c3095616d445b84a30a92106c64a8468834f16ec3dd8165119a055c4518389093233a428387fc82cb16ec3dd85b301ea162c0b28c93197a054425181910b6a1b8461885f508ba20846318838832314bc2a0853f107222dc20d8c8882cb16ec3dd81650ffa188442d41658b76228c2d980f502ca162c33186610cca332432786070c1a1e2c45b854903220a5c298846d0ade072427484cf11b1064645187bb104202643fe81530ffa0bdc1cb85b3054a0b7415c8191188614e4470868d1186191c0d34191854a0b7415c84a3091612540c881af03360b323c5c6670dd216ec23787fc899f149426745078a0e11f2323c10f035e0b3615f82cd1c3d16fe298846c8b47168c40682f30f15168e17882f70f2111b614b825304ba09546c186d288d3106c1c685491a2e0ffc470834108d90ace33386e90cca0e4c21984a70b6a141424041658b7616fc47285bb05de162c1528e2f10b6208416782970a621eec323854919ba337c2b788a309d20acc466815709320e2417081650cc21994461864f0d320e4c15f85a308fa043423484a308c50ace2dd87bb05de0a9415986210ff90ace16785bb0b16198c33086670d02192432786990dd20acc15f85a30392372c25c87fd021e230a6e5c469072e16ec2c584931b16095c11188390a82383c2da88e1089e372c4614647854a1eec45b86470ff938be16e8231060d207640e81570f1534d60ab8d34895714fc25585b4896314fc25885b49c5738941914e2992f22d7c0b58b149c4f144c28b856e9a3334643324e2580de01b416d4d0589d23412135c26b06450d46278854506a2138a70fc323051e0c526abc2cf1aad36be6d78d809c3b088464f4e1b82ae1faa69dcc43104106de2a481b685cf0a942d481591bee34ec1734e198a6215ba64fcca3193d385e17c8ca11947328c2d84e15844a1552473c64905650f9e05883e681eb239c07a88ec8e2b076c38a4149829206fa709c03f00720f5a15ac2b50da917d617b85f48bbb084c12e85dc857b076c330864f057932e6013815e8d1b12e465c8c3689b7136c3464e019c022232707c58b03b633642ce82bc9a9f30c42e58d4f193d38362768e0988ba32cc66c4c7b843a31ea702c3830851239e2e088e69c0712ec2304e018b76223a6fcc5490ae50b9e6fc82e699730d4c6e58cb908cd1b1610781ee8a6b076c29a45838a1a14242c186c49bef0a940ac8cee9be30a3c66f4def852e337a6f5c0851cf1191e29f8153096e37bc2da42b78546087c0e682e50c8e0ada644c28f191137a6049815e9bcb19ec2084dc58a4e37126e4c61505c9371615182f10c3e073430a4dc3885a1aa2695c1590b56354467786611a5612021c3c543070e17326a6c38b1a9936fe28c82588d0b19fc342848a9b7b14c412c48d3894e1f9a277c4ef11a5178610585e09b6f082c14f4db5914622dc20688e49b6736cc424427d98ee09f26d7c5171b5d36ce42b840d109936c625d86de9b5f12ec24940af815e145c6c04da9896a22f26d3c5e7017136966d284b51bd536966f487e69b1b15046c64c638a96318a3f2c7e51b27364c25b84af1155364e46784ad1171363629f882c8fcb1ffc3f584ab0fc9027603d80c7013919b62a5866c836f06dc66f4553897a154a6c0c4bb0b71339e297841b19cd35ee20d8d75871a0f4a6b8c529113935be0c489368387070c12b4b0d82d22c32247c397091d1ec60ac81530f61175e1b785d69adb05c44ac4d63833e28826a6c5430d49189e026804f09cd180628d825683bb077431386008b0f01dc0f545358a6a13b42c384d89a9314341714d4382d22c5a69dc6611a6b11fc695c5090d851fce0ab87f29a2315342724d0b988a3242677c5ab0d3a1a8c36186670a160b9a3d7c15302b21eba014c0250052057a673c38d07a931862978c60998b29fc4c1817d16e533065ad8aeb03422a92557caaf034a277a65fc9d9155206945ba4cb781fa000a65ac18903162dca1eec3dd148d32c64f08ab1034a2e5a5b4cb6915aa06744d74b6983360664509440f881e2da455381a513ad103e2078acd033a26b2655caed16d206845534c979446295c0d289989917256c47d81a5125132160ce89aa98ff37441764c7994e22c3c0b8897298db0ee41e5851c98bf2c5c5b3816b12f92f6e0bf818312492f6671f80a4970705fc0c1891491e7039405548ef91de23cc0c08b8297af28445b9819915a5) (ReplayFast.packedGroup 6 0x3e46a0407d809e01f216fc51b0a2a384a0d9c2f7013234640d942b7840637fa133cc9d0d76099a12dc2a50c1101fe151807e83670bdc69041ab9a9231320adc53d02b5000e00188e882bb0a8c64f400382ba21cc280815d10e60c44001888b0ff61ee40a982fb0b96199c36d838711421ba43318637199208840ae82b7103e06ac30688eb04b617242a08def116a02c42a784b719223124133858d036607640fb88df0512332c32084e911ae18946c3868682bb000c44587b90ff6054c17d846d0cce1b6c16f8837065612540ae88a10a5216c20aec7fb0006222c3dc815305be20dc195815d093e232a16fc47b0ff61ee4001888b05f611b433386e90db60adc40f85c908de22d46f788a10a4a216215bc7fb0006222c3dc815305f614ac35586670db61ba416f88eb0b920adc41b828f0a0a21cc23788b519be1172282c2b70a030c3c41b42b785be23ac001888b0f721fec0a986ab0cce1ba42a082b7118211f62c784b50b690ade475800311161ee40a986ab0cce1b6c0ae88cb0a560bec0d5860d08fa125461d88b5096e31240c088d7056e216223ec7b90006372c44542df8006222c3dc87fb02a61aac33386db0a560bec16f845d914212742d842df82ba232c24f852d0006222c3dc815306560b7a1f1c10f03710e4e2c9853a8657000c445822102ba232c0d5860d08ba198c33386370dd20cac4758d27116a02c42a1826703b6237c68a84a3097606b408788c086570574465854108de0cac62343898b2a0af20aec15d11d10b86256847c84c708846488c450db9057630c87fb0006222c42c82f5054605640ae86cf085a0b820aec003111605640ae885905ea06ac1c985b10a0214a428f847d1142238c256860a82bb207c3dc815d05be126c001888b02ae0e24471815d05f2087c3448663189618dc34084a31a2a0c4c46f8263106d0e260ae80031116151c1888873054a1ee42fb84a30b71057630c825b11c623ac001888b05f206ac1c9815d07c622d431185050712228466f827f051e20dc3558663189618dc2518265015a3392311c52b05f2087c23f8581193d182e6f788b48b9708841714591886634aa195c4b5116a30ec460425b8b7a23aa0d5c8e904b6172447581ab05bf0c4443941ab8006222c2c888370442096c47485c911d60b7c177832b11c61ad432986390cca098c46f854d1a2a128c3fd8d55119635ec25d88b5118202c43118c910b2e043c305827f057e32bc0d542638a6e33640ed855b04c5164612d88e90b9211ea16fc8e904b6172447582df0a5b0c4c41b42df8656199400182df11150cae001832b1115096e12d88d689cb125c2d8425b84b6232c36c8003111623a43dc85230936372a23dc31311d5096e23d881f04b61994001888b06261ee44758c3f0ff511ee12d86d918c62284474838790b214943dc425b906e000c445825b06570a8c42c425b8006222c33282df0006222c6ce88e882bb000c0ae888a8393139c272832b0cd505760ab87b882b711a40ed8c4504c5029e10b82da80070c2c00186cf09ee029c6a6400390b223a43dc800304b6207c2928d3f1142126c64988ca814f20dc2a0800306121fec439846f188e22d425a84af118230dc46540a39c7e028a001c2e905d611ec46587b904b6207c1868309061623ac43985910c92000c04c88a1070e20dc3fd8151116a33dc25b80b1014e284c0c284851421000e324830b106e172c17487fb04b6000c45a8cf701622404029806f03ad000e12d847b119605740ad82e90b960724184830b04120c3447585a70c92000c175838783be32044714003903e20dc10e88730f72054445086ed0dde14b46178967000618b40ed8979070e237c15d88b5125a1a34641464984b6207c32487b88b970ba423d88cb0f72056c0ae825b103e172c45086ed01320c24185864910e6000c4af8d411bbe34324afc97912be245c15788588007000c18f8d0d8ff62544496810f033606644608985120212e406145cb85d611ec46587fb04b6207c1868309061623ac43988371a1a238c63081df0a8a172c45a4d0d861a23ac640c5bd11d131ee68d8d3e8c930c0c47445cb98f6237a2bdca0303322b2223dcd4d1c1e1ee40a888e904b6207c2958303093611ec36785b088f71a6c27b847d08f614142bd85b48a7714ec64043e387160f8a12dc25b11ad149624e85291a19096e18287fb11d2172c465830910e60c3447586491142149442c87b9093a34342de825a99b7089c17645cb861221cc18688eb0b221924450852510b212bc18588371aba1b842e588e9092e34343dc464990b2089c3dc88e906020c34475830910e60a842c882ed0616054441b85bd0ff6238c14b8cdf0cf222d40e4846f014e1b8c0d7864919b60c8a12dc8e30d9e096c27b846f1169383e25787fa9a9b0c34475461989361ee22a7c4b70b6907060e086190a9d32b60228cac8d3f16ac34f448188660564240469f895a05641c58d4d0cc61a7c6a88581090137461758dd09b970bec2d843ff8a920ffa20bc13701ae105a6d0c0fb02bd367617d87b89b072f7c5088261178535361108d4c99df33bc24043e58d060f923c5c4fb0ae90976298825d0ae5136e17d878a88af136c22b4d55861a0c4c188888b106e35544394d7b8aa6232a304c10f0c1135560ac845c9a6f15a428e46b981ba02ea253c4a70d71))) (q (ReplayFast.packedGroup 6 0x5400d875e807312a42c84015802a1d62017c43305cd006e2e0800280330abc59e4017886611fa00ac015061a0eba00ac7550e4600541778019003600bc18880170e5d00be00c801b0e4600541f88743060e08841f8877d0a460bbc01c803d0a620a5c379825702ba0fc43be8495093a0b7c3a5401b87e20dcc39083110e210066391801505de0fc41b98067007600e400c803d007e01a403582b9054207a400d87210e3a1c4c38d8523059e00bc32586fd0a620a5c666825709f6086c2f98d1519360ff464f402f87e20dcc39084e909d6344438b401b85721c8c00a82ef07e2006c3bd8777002f005c183401b87e21d8c2c582cf05720dcc00c854700361cfc23482bd0cc606443b886830e16377468a86d30682128c20583ef0df21d3c2a183e680370b3c034837300320ae40f482a10a46005c00d81cd0c9613a427586151a2211a4443401b8a46162c167806906e6006415c81e9054200ec01f86ff0ce2133c234815d0e0a198424a8d110d32341422440178a46151c1b980650072006400d803d007e01a403585310da60a5c2058ccd04ae13ec10d851b1bba34541f783551b02388c24a85b102ba1b5c37b873507ca1cda00ac039007a19741f8837300ce005c00c8069002a1dec39287090eee0c4417f81e905b61cb43b481cd023a2e6a00ac723007200f432e837300ce005c00c8069002a0c440f482db061a00bc08e873b0e7e1bfc39382ff039a2e6a00ac039007a19741f8870f00f60c241f88039007a1974387877d05fe00ec00b8015007e1bcc3b681cd0c562bfc3a5846f02cd01ee1f8877d05fe019c032803d00d201ac39982db059e2ea40e686a0805f0dcc00c8039007a19741888067002e047403481e90e5200541b9806501760b3c2c5802f0e161bf437a82f50af62ef4501826d04c20c845e4402f854616ac01d8039005e00f401f82f10c3e2e6c4bc8bf314ea23d45de8a03159219840e582350d86011403d80f317920c9c2e383210bde17545af44f986220b6a270c17d02d224f20adc22102b5133e1b98221043e1bf21d7c3f10ec50ea617b81cd099e187a11ec2ff0a5213240e6823d18560ea469f86d70c5e138435243a9874a0ebc2a6850e847b0bfc29486a90d5e19cc2e686310daa08f41d48d3e89c30e9c11e444d8b3e1674613442b808633d21fec49508910d4e1a984fa86e70dcc1f8c0030b761d7a1b9c3130ec50d3e11b8ba48653294c4ab817115e90ac60d1819f156509c64f181a1134d09b601d803d14962cfc1588b5e841729546b68af683cb245c526816b1471037e09a8a76811f01140208dab157a26ec047826d04e224d41b981e50a5e378c1fe8ab915ce037c56282350e0e1c0c10584cd15ba0efc56c40df81be36da0f2cdab03ca0ca456e8045157a0dcc047834f1bc62ae4138893507561c043a38235099a2b142b48ae68653011455e8373011e0d3c6f18ab904e224d46d583750ad6159c1948ac515ce2b6411a84cd0e050d3e02089bb1b560d3c56e80e10cc90d3e1b98271126a011455e8dab1bc60ff455c8ae704161d9c3a484cd069e0ca456c437384e224d40478045157a36ac299853107fa2b9c1b98375069e2b74105874886e7023c2988533008226ec6d5832915b20dcc56e80e108550dce6d58045157a023c29883fd15ce14cc138893504160eac3a4427184da023c02089bb008a2af46d5844d07e22b741b98533049e14c455c83fd15ce082c138876687fb083c1bc84df09f10dce020808313750d3e1ba837315ba0eac56c4271899a079656c80bf86e60ca2047c0411376011455e8277008226ec05f80e115ba036c49a80df158a01bc0228abd1b56023c0f481ef0412071c27084df1572095c5738571046a082c383408f808226ec05f806f00e2011455e8dab069e09c40f281eb18ea023c061434f808226ec05f80df008a2af40708add00de36ac28c81c703d6137c573857104161c6418483111a3e1cf43ba83530d8e163c3a840bf9b5601044dd8045157a09b405f83fd0d99082e105855d158902fe05f8025004602340478c750b0e0d5a136c0411376011413b8abc8417155c02089bb008a2af46d580df041609b414f86870bc231c40228abd008226ec1368dab0d0e13841a783f10ab22b72343c557008a2af402089bb04da082c06f829f1b5614cc2ac8add0ccb0dd4215c3f10855178613682710bc213841a7465584c20a12329c06f00e637ec6274613847e34722d0c5a10c250d1e192834683bb077408846098b3e000a1d6c3ad0c1110461b68411195211aa324c4510bb118e62ce80028c5b16f443a462785f216c2312c83f109e0be440346239156126c45b461b8286046a30cc13d1ab1182e2dd87ba8c1306143cd44999afe1eec24c88a28bef0f141de45f181c605222e4c26f0661170e3d887f30f05163633785c28a9f153c18082f31125153e3df82f50f311536318823c8a4f149c6e1861e8a7701c421180a48a5b075412b4505841e07aa280c13d037d0b861c582e088f7080c06a828888df127c64983910a5e0f3c1eb842500a5117628a85190add03d607a800283cb00ac0f283568673144419c42b5856a16c216ac549009e01241c68c9883a315343134107841a07a2007c13105aa19542f8861b020e003c0e843b19aba30cc61e438787620ea4352432b814a02ac2988e3e81f3) (q (ReplayFast.packedGroup 6 0x190e37e819b03262c422e5c6bf147e05ac49041e58c8607942e58d6f14611d662708a348eab24fc0be8a368ea32f6c4c3817d15051d3e0c2816f12811d2e0c189468e9325640bb8af68e8f24cc0be8a2a8e871e3c3dd82f50f291cfe4aa818b17191cf61c6867c8e7724740c28a868e6f05f40c089888e332d6438c8a488e6b08fc124851c8ad715ac59747338e661cd44c3818713251cd60c1818518291cce4ae8b77031e2e62397c01301491cb653d816916391ca6394872d02fe061c546472d982a0604541472996ee29640c68b988e4f144c69c46c18a2236fa277c72709de1b04486818f14a91c9e393818302fe061c4904727998a06040c289168d830634473895889df25444738a4c86ef2ddc52c818912b90d6e27786c0849b0ddc1ad424184820932392c43b07a11c8e0b889548e4314cc1ea471d83020614492471b82fa060448247198316253238bc18b12b9078612781e08c03144c30047138f860bd43e3432d865a00b2388c19d032a2cca387c70f14a10066524801916a11c3e5b182af16851c1e0238045008227ca01bc033006e00c448c46a18d421c1a346c0470d191c2e10181fd14b91b063608a230256292a381c38509fe09a403987028e1307cc0f781f88d43035435041c185760702383c6a101b203444aa4705806600d4018890e8e070ddc64d46b38d6627720fbc20303ee2d2a37ac0430de91c064e4819915311bfe0ce89a488e30354238436586ca11c237eca93032e2b1237ccacd032e2a52277c12f09dd1a660fe8203167d0d9606c869886bf0d945f3835f17d10d961b5836517c91bde0ff8207174d1bd6022804113511b6602186d88de70abc55046ef855a0abc55b46dd803620e236cc041134d037e09980de8daf0fe433c46c780361ff2276c4ed00051b06098812f024e2a9a20cc41912991aee2ac8ac68d6b25dc2ac896e8d431a8406780d712dd1a864a680d316a9031e35089d5018e2532359caad034a2e3a357c199033627fa277c1350252289a26ac0c9140111c626a847113f113b627684ee8d5b2d542ac8b5c8d5329cc2ac8a6c8d4f275455281a516b51a8606780c911fd0fc62cb83f08d33032c4ee46919396066454d468d808226ca344c0cb01a223ea267c043099d1a1e0ce819914591a160cc89348d07157c4c646798aae03d22f6c55f15110f7e2978ca2868f0ddc74c405b87be016c2f683468ce7255c0bb8af48ca3256c57c817716e907ee0fd8bd303fa2eaa0fdc1ff04062e8a0fcc1f903f608140fb8bbe83f707e45db81fb17a907e60fc820704062eea2ebc2070bad190e0f281830d5917a64ec8aef033e2aa22e5c17302ee24320f2ccd103c90036130800c856309c41588193032e26ea138c5cb056209c22e5c9bd151e069457c4389916221ec416838910cd12c625889f711fe08e44f3450d964e2c042e58b2a864b08d4192426783b612cc1a2826687d30dec21842678162150c64e82670ca214341f4426f84de30a2099c133026e04e452545e5804202ea1a4c0e706f63992192c35f064a0f7c2f483490c861792338c0fd0d651996438865f859e000a158c195056119764e18aeb03322a4a32ac027004208ba325c80f021e2062293c7cf0fb21f1429387f48c93043467081930332273231dc7f7116212b446346318b861f82315cbb5055e2ffa313c16f02d22a2a30fc6150f02386c3ec46158c2a1e540aa887e8c2b054c0ac87a8895f12bc3ff88c50952233a007c1ff055e003a2fec1890306295a257c4af1b521faa257c4af11a50d3e6ec834f046608e44ba434f869e25922f7c985150205f45ba40679112019c43c45eb8bd6157c2ad8b348bd72c2c2ac8b128bc308d44c044b1896227a411a89008bab156c5f645cf806e00d40188960894b129465d45cd804a00ac11745cb86be0b7a2e3ca9f0332273a13ac27519da14722d4c2fb102116461cd839d00591066495819911fd0e5654082af17650aa60c4894e854f0a9c1548a808487088c1ca411781ce090c71f811683bb04b41b18e908167157c06c8418801b07dc67485eb0166002c00681dc8b0f337c250456b8ad62e140bd8b6c8ad705bc0b68c088a9b042c01381d28a6f00c401a80370066298c48783c914c11486042815e8a1f148c6288cc70a1d146e2a486d28a1f00d401b84d080fb12644664015802a01f2159c015056513ce00a8684837b00540de44eb802a329a1c7c015071d00b600a802c80f3005403c44cf825a1922229c54108a50e4e0ed8392896308dc11988fc894f0964114822702bd0e4e1c9863b09610a8626482a10d8103b600a838101d911fe1808c7a882f0db420b43e58a6e0f921d4c21f075108f62d2823c807b0a8c01e446f806a32b2229c58f094d07d629586268393145c0e441c183ea0702206c4a908a50d1e1af8346881712ec231408f8086023a1fec297060a19e21f8c5ab0d210f9e2d485ce87cb148432f43af812631aa1b9c0370bf90d060a985ca864f06544dc42df83ee33fc32a42bd95b60f7c56e426d809e01245c789e307be2e1a10dc7650ec216ec3ae41e388b622420e5c4f319a9059e09882af05a105760f18c5b089103ce07e86a680f723b424e87bc80d704b40958c0080d314cc114809f04ad019e206887a80cb094c12c81c503a900fe5b189d707be2d8201ec2f51c3900ee28d83d2802b) (ReplayFast.packedGroup 6 0x8e6492897104722e82495cbf517820aec5684925846e08cc4b1491d923a035406489fa923b2d5c06589de8ff70c8c48e831484fb0a2c111827d04a50ec615183b0841b08343fd491d85b20b5c03c483f867e02fc038883e8e4f14c428b839b1b2a1c9c195811700da0cdc6e384491237364408545719b8e37cc2b8491995622e142288b92922708d45a0490f981211445694815902a12743c4489d8f66127444e41298b76000a035c12900d62ac2211c425084601e2255c07509552436112802c921703ec6f448ff919e126c3de46b78a621ada202c08301520ef4044840491fb128421a88d88e8f1d1c55848fb91d210e43a848f5848a37b41db851c8e371c6c4f048eb878e15ca381ce010b761c0c476486d914a026441143a983220594432880f107a0ea443648e991d2295c4ad817115f123a64748a4102d6248a474c17d02d22522473c875059e216a471c60b0f79237e3dc878a91af151c364453f95c6358c59d432d8c02095c114832c8a732a544e2819915d9079e29c853f1b1a079c4584191911e217441188770322236a427c7fd0b761ffa204c5490811033e0678b5901a22562067c0d5019e25ca3dcc385070215d2381c16510e91ab629786ac853328840ca8b3a85270a4c14c80788dff054c3dd46d78a26145c2b946bb8a5e15ca1dac3b50ae51ab61ec85728b8f30cc6ae4271804632e20f6c31903d9081e65888d715c6066451041ff83fe09c42e3819b0dfd07b621b81ec840305c42f541f98402081c0fc8c7717391a9e35d87b883db07b42ab867909ea1c0c68a41ed8d4e07b400d84730dae1c04356843f109e17b236bc5570dae368a353c31b087e1a9c3ae42b181fa357a097cb69197d037e09780de83ff0544158416783fe059a37bc2030ded0b7e02282de87cf150c1f3462d8c5a21da46bc19b033a26e2469c197033a27323e0ce3f0f81232e62084c4918f20e42de883a91832d440988a48916b03ac21746f38de6288a455c5330c020f5a3e0c7c1189d17565f885d5184922863de85bd0f75226e26184c7072e124239bcb75172e063452b46998d322cf40ff8b508d7f1cdc35f48939b761d4240fc81f01ae03545f6481f96b603645c747518ea2207c0b781851291207e57c817912b51da606b80c914391d9e3b3876915f2061c59d476982da05ec5cb476796ea2c8c0b78c128ebf1da43af876714aa05b451f47678ece05ec518475f8ed2207c0bf875e8ed31da4526876714fd1da640f8b7302d22c82094c13502522b2a313c7690c4e2be40ba8a568c4f189c0c08a408ed32cec5458169172d1d464c88b3b02d62e5a0c7c7690ea2063a445c33309dd16462c884908e7f324c21346bf92360614542420b84161afc39f8937031628c239fc17902ea243239dc73b0e7e294239dc73b02fa06044c548798f8223723f9c1750fe51db643c876d032e066c54e487995ee2ac40d08b9690e724dc49481a112b51c7607d8d5e8e2f1c0434181790bd51abe24984a0859b0b3444641a7887610dc0d346a78e32156c2ebc71d17321c5c52c4037806e175a344c6af0d4d031e34480c68d5f1abc6428ac48d3b1a744398cb103361d1a439c873033a066c0c0899490e7322c0c58c968eab1d540b5816912291dc6391855f09c11c8e3918a3b0ee22bca391c7230ee205ac48e47238e462942321c64319811ee63dc8ac090b30614380484f83021eea2acc5590abe2f8a41fcd07080520de43380b1104d207e0c6876702ea2bba3fdc1c703d11f4e1c88d328f8314cc3fd477d8fa61f0417c87ca89c31384616455d8d5a17ac3be81690ab9201e0be82af12711afe35f820b02de0614485468981aa1a223fdc2450a391fd621a83d28fe7062c0c689408fd705c40ba81731305144600d8471911a055c46641a78a22069a1b2c47106c91f86121820904ad1f3e4f28afb033e2ad23e3c9f71612067c55f47c3803621d214fc313053d1efe5678a0d033e2c723c1c9fd1586067c587418f92aa063c5b746fd8dfa1e0a3a4c74b0e922dca35dc55f0d751ad60b6816915051a0e35a855b0d05126603e84988f73156c56f47b180c6018423b46a98b961b1a2f6c6a90ab617b23aec01b0f751c063df87b88d232aac3808195032626c22e5c65d0f86172c3d886908dfb1bf43ae8a508f7f157c3df46fd8dfa1e0a3e1c55f0cb91efe2ac8bee8f732fac2ad8c228f6306540c9855f1369172e2af85ca8cbb19743d88195032626aa3d8c9d5033e2a922e5caad13ba067c579455d8d5215742f6420b8b96082a3c1cb31150e05a45c646fd830205bc51d43278dfa19241938ce08efb17ac356877d02d2156c544450d8a1a272a3becb0b14da05a45aa477b950e262c0b88b308d5b2e44356476d9676064c5714725886e1c923b3c181030e05bc51c474f8e9e061c3b3474f929a063c5ac400d8256003201dc51500751d2e3a5874f130605ac590475982f6063c49b474b82da061c3a5471d8e3a2a340be89928ea3061c0c2897e8e331c643b681850302244a1bbc75106ed13863ac84e102d6244a3bbcb25150605c44c3477597c22d4c0cd8abe8ee305a40be89428e371c6c4d0476d92e605f45384769971a302c0c1898a8ecf060c4b9449989321ea23b1c485094101f603e849d0936226a3afc17315ed1d760ba8af2801b0aec006468d80861a3237ec6491539))))) (q (q (q (ReplayFast.packedGroup 6 0xa3436443b98b8e1af216ac2d51c150e561ca8bf887670a9c39a43b19496253c0b88aec874f0e9c2f743ad872238821d3c5fd12b605fc49143a5817e00f21d1ccbd1b16029404484928727375c29787f4801b032c006437f8a26145c2b6433d852e1782197c97914ea05c458a41f98dee07e45d681fd17a908062f682010d050bfe24e889e85e3038c156c491054f144c28b839117b10a8657781a1155109f64ec81a315dd041e083826a838b07142aa4237852e3862102c7f10fae0bd43e641f9840a07e2119cb6714aa0abc5a24211806600c448b41dd80ea01b421741d7842a075a016c0ff0059026604c877c830f106c6f940c997c2284c1308bc4817f147c6a340b9832a064c4d740998e260bc417f87de81031a1c4d14051810212bc0288081187202b2040c08100a20264646876711a21ef43b387a5191a1ea4185878d0a820c243c9858f0b6a1b8421987b305421e3a04cc08100a2054405f8c13172e061c0648cbd0172304c113871d0131061e5cb8c130606089c0648c5500da362c04cc9911a2e0262064cc1306122a2c39b878f0f260ab460187a50ce237343c040bf817e020402881dd11a219dc1198187046e03ec70381611b12022c1088303025e03243c04237889213bc197830b0f761e943d4878d0f1e1ecc2c784330a82148c2da84c90dca1b8c66486c3054e13420c3c1dd0e3a021404081dd0cee02fc028844902ba0cec01680fd1b76061c1998303103e2dd45408ad5025e18120c3cdbb0006112419d833d07720f2c1858309044e31bc0508d610802213c0c3812e83bb02fc0288cbc817f0204028849900f619fc2458dd30a2e0e5c184830b03ba08dc24c848b072e315425580bf04fa0c0e4af83a312c109f668b80f4846f0c2437689591b1507762248d29082601c41bf8d8b09c613bc3da87a50f3e1e4c1c9878c839b089c68b419192b61a14483418781ea15142d788c311da22dc43a883907262382084c3590ae902060288081021212bc24780ac8213020402882cd1646123430f40818102058a082c08502b903266098b75030a261205fcc1316ea26141d68c0c8133060c084408181ea0544028808109160e5c0568cbd0132000a056cda5118a1ffc25988b88133178404c888f11da208c42e88db070e087c15181cd1b9102660c885bb061e0ec2040c48b197a061a028c89b015a02fc04084c707f603241848c83017e020405684c707f6032418483db01060d0c0288c1116e62b4c605898318120db406b845103ba1e9440c869501323792028c4c707f6020c028830b06621d3c08283e90ff9041608283031032192c48c81831265041641088c310ea08dc087893280a31e0418580508193218413e85e10f4a243c60840b981720c2c1d28303103620644118453100902e63de87a50f520c2c229878c810302fc0568105108a131c1ed80bf015a0e9c3ff87fd0f021f9c3e285a7060630445b988f715a6284409b80c908a206ec604860f07de179c6058e57017202d420b808107c90e9e05680bf020a0c245eb830b00a20e8e4af83010606202a028c4c3098e128c3dd87bd0f4a1e4c3c4878d0b4a01442c7810f0a5608742a08d5d0a921a3c47886e509ee1bb43cd86a512661ecc1d383a307650fa618187c4820b131c1ed827d020a17846088b7314222f5c09b80c903760c54307825f1b4d0bde17b83030b510bde41082f7111909f607e813b0a4209f2082c2b9098e0f6c2f08104874b233446188ed08a620e2166c743074a0b32082cc1116e604dc5b98ad314222f5c064810503750e963a182fb0602210a1d0c83b0b7620e21c3c5231ae108ce47f88ec835b25440bc8aee815b02b444d4187852e1c9a056c95507e6128c05f84031906130c263848901ea339c18581870f761e24295815105d602b20c3c187102a1274181889910ca1f8c08783e91551061e41088c30ffa228c43a8099021e24a40c3892c815b1eec3de87a50f121e043c9879b0f1a1ecc2d2858f021e15046ae821d09921b9437386a519920e1c30683a50742134449681ad125e08cc05685650831100e18483f387e602fc0c8800287e702fc4aa83f301e902f605e878887e7131c67384a3061e05441d88815113a000c4a18dc51c010efe1df83f2817f130c4ae80be87d3061449640bf92aa02fc14b80f484fb13bc4718002817f122436080bf0cda09f443081098f76014602887bc817f122426380bf0e7a1c8419e841d0ff502fe360825307d202fc03a806d0ff502fe05f810887d300a43608531094e15c407d8448817f02fc1f48403107e258c68343e99be60fa44b1c02b00de07521d8c8c3111a216c47688390b1e0ec24aac955098501ee03d88a492c31e3c17f878892bf20843dd82fd10b525564aa805300da237419986ed02120f2c2638df901e925564aa895d898e089c36880f492b30a547154955810a131c29080fb02ba146c07a41918e0606424a1c85b0b7621724a0c85b10ba16f442b45e19282178417f8cc29283216c42182f91015178641082f111190ef60738941077908e611c8baf0bc22f724a0cd1d078d21161848c82902727bc55c8199168d1cde39b817f1515168e2d1881305fa2112430cdbb01163684277484787220e5c213454f8a9e211c17d88609273039c6c549319b2a1242406c07110190416082860e924b25ec49882bb12d1) (ReplayFast.packedGroup 6 0x5c08b81630ebe0c442db831309421d7c1e683c50ae60eec28e820d0fc215741f28d11012e000a016c231002e045c0b183231a62321c0718311062609cc2808e11005a128403e80a502ea008c0f481d50b7e081410c809e805b0c8c07181bf00c2045c189850104e616dc188801702c60514016409f82c61e0c04f84fd09a6084c42f8665038108160b18175040a0fa2109c6dd0abe360c1098b30813f1134001402d813e1124636833b044a00b2109c15502a60c04441420582c61cf4102817302ae298c15587ca828b038c0df8501024a38441398c871a6208c424a83c9078a0eec6dc85370806097412186f509fe07e409981630142051428885ea828b217c3e3871318a5028636387f8802f045c30d80170ca60c1c191814509f1005e0508251022e16dc1898e1105060dcc2508e0702c6186c03e8327002e084c1fc842686e7235c0738bd885070c4c708824504a223ac6dc861b1c0e058c1e382138d52041e33f83270ff1028630d8e07022e058c1918cfd028a0c442db8313004e008471286f705b6384408380a51c3207cc1098d11073e111421f84470142119400b865d064e1a4433f84ed0dba15ac3e7828303620dca00bc6c7002d045e26287e9022e1fd46b441178fd20c6c26280f519be15242988573022e16fa3f4c801060e1fa2400c7e9098a094412280f505ab0b543ed802300420aca3f4c4c502c61fa4400875f0fea1282400c4e30feb337c07a47e9898a058c3f4875f09421fb66f780f48fd30c8c2628cfd004203d43edccdd19be029200bc01700051f4601381d504a51d2e3fa875e802f1fa440087d10fb6005c3f6432f8e960cba403c4a100fa0bdc2d3480591b2110c67347fb83aa22aa050c0a11b2a317439747f58b521282233c467002a118a3f8cac3144a060455247e7862e13ba2fcca7314b629942fc8a6a8fc70c5c0f243a18742000a3f0c21709fe01d416d47df97aa166c5e8417b8dc6039c1ba817b048d1b8e2ba857306f205ee2a2835682eb1b8c0ba817b031a28da3ebc59b17f51f361138d1c8f8b0c640f2467f91ca126c46443298cfe0ca23e0cae5030228ba3cdcb570b3e2d423c7c5750ade1524214477d8b3a175a3b5c47508c519de33b865f101d072e2a2875903951d9e03683a28eb3145466747558b76239a19cc549067215ca02dcbcf179a2c1c4fa805b17950dbe2478203019e1014144812b1afa19020e1c531038507c6460836e839715d429886ad06b2095a0e1c1c30fc2072c0f8474f82d6263a0e3c0e5038d1d2e3a58177031228da3a5c91502e624fa3a4c749030605b44934749925205dc54741c78b522f620e1c1c70385141626f85048e8729d44bc818b17ed1cf60068b168e6f2fdc58b817712f91016558893302d62a72154c40517060aa2396c7370e5a253a39bc16d030624fa154c2a916bd1cb60bb8aec8e4f04e40988a7c8e27032c06c8a0c8dcf04c437346f7828a029a29bc1e10a6d0dae1b58ad68dcf04ac51446058c0a252a372c24504a214722d3c9830b4e2c82371cbf714f205cc58b400d953a2734587800d160506b63a4874b0eb206b2370c36d06c2307236ac181030a24221b8c9e1169a2ac45b3800d16b100d60198035148904ce099837118420dac60b46b5808e01042f78a1713d628543b58a1a8cff19fc48f816b147919fe0be816912891816302891102d628ca302c17d02d224ea27bc60515d511be27b867e86d311bc5c5836916f511be1b6836716f90dbe5a48b3d003211ba099c36d06dd037e06f81330d691b0e019803514bd192e5b8864b163d1af6015802706ae01d408546718ce22aa235acb65026204d452946a592061a944ef436f86ce0dbc60d45d38ba627aa1b8c36906e23062352c17d133d1a6e0b488068d1f2c7c4c0817114f91a161b6836718090116022804113e119fe3968b6e8cef000c42e883d02ca210a154c2a9149519c6514817d1259192e0b589808c2725fc58e816b16dd183e4a8891316a5183658e8a7b02e225fa302c173149117f610a81d289ef13dc0b6817f147513de579817314a10fa650884f715a50f961f483e48bdf011c0208a048bb30db42ec45c7933605a44e3417597ee2c540ba8a748b572c8c5408171130916a607286131b71169e0b88a7e876f0edc43c458f94d225b40b88b0880cb14cc032456d98da1122266ce3f02b9003e266800e89ef2f7c0068bc288130124027840889c702a464a80aa88a311445e944d192d62d440c28bd2891f123c268818502de24f2268cb0f02d625ca247caeb16b205e44a6441998be10640c2816f127d106620c8aec88a7114c247818102de28da247cd4314f1114e5768b6702ea292a228cb510302299a20ec41d14f22d9c0be897c883b32cc0c08185122910660bc894e880f2ee40b68183127910164bc840716bd020e2a4808319ca1012200c52f07a907065698bf7178607045d840178546055c24d82fb0866162420084191a02005a20cc6cf0d361b542d28433093634d21dcc2f307710c0618082fb1081105e00d8888880714cc0f083d288030a8c172c5ab05c90cde2a284f1066e0dd400243b18eaa0ec2123c32b0a62091c3e088f50dad02260558c4f077a36e4636852f01120f3a1f9c6bf17090fa61f4816d02e629621f4ca4302fe2bea1f2cb250d6a2dda1e5cb8d166205ac4c5428d8a96)) (q (ReplayFast.packedGroup 6 0x8c402d820b09c20ec4241866d04060c5415c8055194a031c14486410cae10dc077c3b101be0ca42cf82d280ab13841d88203041608c42ab844b0d421c8c14486410d2610dc1d880df06520db402a405b8016016c24886d701ce0a9a02dc00b06460c1c298824b192609141098315057236141188557098e112c00b805b0692039c6f68c5b082a3814285807706ba0d441ba802303f2037c35a81eb01de314c6ff891d019627942d089d681df03bc48e80030b3e1f7a077c0df191e17e40f8869502d2053c02a8b0680b7002c19183070a62092c649824504260c546c282310aae131c225801706ca03bc22d845f0592037c2208707082a016c121820d0512314c3148617000606ec70081530a1a0d9c2ec8b2880b7000c3cd8e01029e167c583815300b503be191800b060e14c464982450426131c21b8575062a08d4232802b0a0a0b2a01bc53100521c8410d803701fa18440af8d290046024403b852c806f03bc39d82310e3210741018557018e0a24320853106b601a40e7845908e61a3403c80370e0a095c003851906ce0d842b886bf16f100de10a85d7067e00da023c23f09ee05b40bf8a34800f0a2462986410c3a011c02080070bde174c4ce42438d32080c38581fd02d22bf211fcb5314d205a4584414f961a29ba034c475029d005e0058e0700d2005c65a8ddb18aa00a424480fb02be02441918307047e1adc07a423f898e12ac07a8235860e14c410cc6e308c9005e07a80170286370400586d7088a124200bc0f506460c1c03480170016111424883971c4e1b5c30084ab123508360fb8b8918a501a61068cb518aa03ec034420d9926002a034c32300e6057c183802303aa01a200bc00b01ea044c0ba861b06460944122820d042608140898175002e0cdc2a286d11bda1b22109c54b191238fc29d86d11bd9005e08981750da2005a106c1131925081603780731bf905d664984e2822703ec2904017898e381c00b843f08c9005e70386bd0225002e005831d002d045e08b87dc811303a400440178016022400b8174838316dc0e3417582c605ac18c832101ea16dc3a5408980160c641908163011200320b7c64b0ce6060c0b689448113002c00b80e50112194c083c29f01e902260058321002e0a2c11f8e1101ea0c442db8e07011236e4250408982c60284001861f020e17044738538802f002c0b18017011205ae19087c48113002c14e82971a3a00b4044401780160c6400b4139900a128200bc00b053a002414b802d014a058c0d6843905ee192c001861f0b3e2c52005c00b062e005a062cd9903ba0b6a008c0111af1005e062800b002e058c18f81e4818b002c18b800b063e005c0b1800c805b151c2a484c4801b11140d6400b802e002c00680c5005a0c1c0b18323065e03ac40682010006168c2ce8776805b002c18380c5001a002c00b8323005a03ac0a285b70d75031600583070189044e18a81eb05950316062800d00da042c013800b00de153400b832301ba044c07a8311062607a40b182f7094201f40008bb11b06260c59086dd105608d440e411381d6111422383d0818b002c1838017001a01b4089810b004e002c037854d018a058c19180eb01ba15d40a28311062634242228447087e0bdc03e8bb11822260c5088c0b0b9e2f7c39b8bc3027208d434282de828b03ac2ba86d701ba01bc03884c509860d4c16e4113884a14bc36b86ad08860f52016c163100d00360068273005a002c00b831b02c60cbc17b80cf8c121a3a006c00b001901960a283b0805b002c004800d860e0c8a005c01702c6002c01684a100fa0034032820b18f203ac46b80ce80cb0034036806f002e00b403e84a10016058c703810b01e20194089831b0fa1044e0b18419091e0c4420280a10c92027c070855f0795019603682310aae235c66e8dc101c2130420c832708960dba006c017005a01f4250800b02c600341058c79190e019421880cf8ef6157c42f831b0b4d019610585310a8e044c11b400d802e00b403e84a10016058c7038009062210642478313001a0284193809f0182157c1fa83ca801b10642478203062616dc06783110462155c46b823703860a24702863d07b60fd42f3832706e200340b58d73120900b600b80650636005c01681630762082c0abc437028b18241944065864634c4032402d802e00b4037806d0216009c22284470ff500b670385330016005c0b18009062216dc189802d088a1064366843f01420514193402d9c0e08c40b1855711ae337c0e18ca50982112c2228419087e00b40a2c60901ef03dc4a2818515e903de0b7817912ad00b6202832706de03dc006400b802e058c262800b005a12841058c8701ea14c466e878f02270c6c05ac2531c2a0962005c4c50016337407a400b802e13142618e0708960f6c1188163001200b4250807d0832123c067840501ea19e4101812b0a920a2436486410c7a0fd42ff85e7064e044c00580f7016a2732016c7ed0989005e0168307002d045e0ab87ee802f00b400b811702c605142f8875f062216dc7128d1d1b7202aa0a2c3230b6e038c68e8d6904e636e42b640a59a3a0222016c02d062e00b418d802d04a2005c08b8163062216dc0a284a111de114c5ec80e71bea02920a2c24504a2058c6dc88ef08a60f1c47580a58dfa157c04fc66510ad00b601685f1005a) (q (ReplayFast.packedGroup 6 0x2c012800f002e321c25d8d9b000e0c6c01f40698016009400784bd002e321c00c88b50976366c698800706360c4418982531ace082427f8445040200da012c00b001e12ec00b8c87097a026c1aa8019116a366c003831b06220c4c6b38c871a620354004880d1a1e07bc38b80368033005c64380070016003c25e85470032038c156805511ae029200cc00b001e001c00b84bb190e366c00c84bd0636009446b803f85ee1114077402581be370200cc0d5028612446e086d6802f003c19185b70016009400b84830031005e0058025002e001c00784bd06221cfc222803e80cb030c64a80c0807f1c8c27083b10abe19946498db2804b001c0058017001e12f425d8323062216dc0128d85007e12443e982a700da048403285cb014101963fc889f11ca1274193403f908e1b941de40258416106421f80030b3e03dc59b874f1725005e00785470646005c70c8306802f003c191803f0626151c1888007001612f425d8383002e009402ac3c51bd9005e1c18017077a039c123403f91ae0c1a012c025088a0192012c1031926142a00bc09b041612443e986d70956042c013838306aa10a40378ddd09f5001e005800f097a001c6438017116a009425d802906aa18646cd8cb51a6209c42428311062607a42f984fd006e1c042f6818d09da156460740378006217c438892b0fae000c438859f1255005e012800b001e12ec01484bd000e321c1aa8d9b196a34c413883110a8e0c4c2f9878b020a09c46e08e2d095615bc63080b5002d009618d80078646002c244800f000e16dc00cc6e5060d001e005848900321214183872104621a8400382ef04e200a400784bd09760c442db8313190633dc0128ddb18aa01d4092824106aa111c2e7868d0be609a43848133006e13441c48c53007e216434140378006239c00d809e804b1c6420e873b0abe19946d94019800e09c400584850912003c25e84bb1b3207742138c55060e0c4c29983d706f6104c20e83110c7217cc27e85d6800f002c244800f0a8e0c1c46b86e5000d005e049822e800f003c00584bd062633dc2a38311060e14c411b800701f60eba003c4bb005212f41c18355060e070c2988231018e320c2a38557090a122438c841d00d2080c144863f0bbe005c1cf83ad000e10ec1b186a5013a249441b87d4802f00a41c184ab1d1a34a2007c0f5001e002c01b801701c61404139801900aa35a473880250a5e337c371805988ca131a02ac00b006e005c0078019190e34c402a401981c606fc0308c870bc612442fb8c5b078a14c40118021010e0acc6f64017806e003c00b8019065e016417b80f101b2037413980ce81b30bdc2c7860d01b20cbc10182110aae044407980410e4e1a3c1b6828704be0c5415c859f0cb103ce17b80f3086e169a088c99b120205c44e340f38fe6245c0bc8a3881e3016400c8037001e005c17b8dc1029603be3478609065d037e64984aa81ab321c04d80b7992634a202cc01904a6345c36081c5046d00de0078037002e038c139805d190e34c4082805580aa1b2201bc00b090a1224014800f190e005c02c803701ba375405b82731be234a202cc6110a0211246eb833e806f003c698803704e2074c06a857500b2002c242801705ee1d0c2448029190e1b9c06f8dad07aa0cfa06fc00f1a6200dc13881d301aa15d427480590016121400b82f704221d0c64384a3075a11246cd84590972037c0018e0100f6149c2cc83a90b76079c69d40df8aae07ec5088bdf1816379c60440d5801e0b0c6438d31037a01640058485002e00dc17b87430052112419f8cdf098e1214224833f0a5e122423283570a8a0ebc049851d004e08bc18786770c1208e202cc037060d01562ba854509f500de0078d310032094c2988d8f094d006618d800f81ea005c0058037090a006427783070032002c01b8485001e339c2a480170e320e5c02a834307de031c1188557083a080c14486410bfe195c29884ef09460ebc3368241000e03c407e831500b20ae416982d10b320354700807b0b760ee441c40d58e361d1c11981990221001e1188de9048203f4382835b000d01a61f986bf149e062c4a940558a36003a01bc0f5002e00640f2800b001e0c1c2a4855709c20ec4101820b03ca0e5c25c82310a62090433686d1044a00dc20f83f507de031c14486410cae0c5415c80ef08ee10d43d8814101fe0cb201bc5311bf1006607a800f0a92006420d842106550066007854906461b24183400f81ea005c0058055090a003c38c8323098e112c00c8343018e155c242841d04061224183866d046214c418a82890572190432b85ff006e0d6c16982d10b3a175c2b083af048203c408a87470daa1bca01bc41d01fa18441d780df0ac21df416940198016015400b800f0646121424484c7060e19b467b8036801f03d402a83230016121424484c7002e053c46e823101ce315c49c852f0692155c29080f1003e03cc6c28029089601a4336817b076e108c18a856103e60ae400c816d01aa032c4f2899913ae276c4e8859d001d05b620a835b0512001c3208b7f0bfe04543e08d9706d5006620a835b0fe211441af81150856180c32d82d305a2167426a8018829f148401380f3091200a42638575060e19b411a86d3062a1ee426e82ca80ab015407a405b83961b4a02ac5570646002c2638017060e) (ReplayFast.packedGroup 6 0x163e188708003000418680f500a60014006800f0b52127c016400f80a6003424f8036801b003c0008309000a00346b480ab11e638aa006c00f001a336c000400f801e03d40088005001a01541a6401180020c141848005015202ac7128d69001a36ec0368021023a004472d405380020c3402c800d000a000402980e50f9a0bb2029c00d00a61fd4465405380020c34002800d00b200046dd8cdb00a50166000830d00020c1400680051b76014c46580f500ab14bc2a480a319bd014e6b480ab015201b40108e5b0612389408e8011802200fa009c54711d500360008005001a017418280e30f9a34c40428013090a19a40ea83210d95004e000830d01ea0004002800d00ba038c3e68deb07fa0c340ef84c5091231842a2805d052e37ac071808500a6042400940538236052c65a8104801b000418680f500020c34000800506120ba40068053052e015462c832280a70ccc715805280ab00041748005010a0ff414b87db0a620c8c26285dd1c4a35e42448d2d0a8a05742ba83590e5d011e2038b9e800b001401e8000800b0014007c30d0001001600780050002015402380890286370402c4047801e015400080051a62321c1908047037a01663ac82ec808f0014000830b039a0c840338309045634c40f480ff00b2011a033c005098a00dc66f807d0606169a02cc27300be051421b8590808f34bc023832e80ab003c00281e500020c2402a8059063a1bdc22e82ec80b31cb47144055800a003c0d681e5087218240b740118006239c2dd8877059e2172007c00106120c2c18b831b0632003c2228010808f324c00188e70b3e16ec43b886d124900fe29c803f13ae067c553403f832a064c4d640378b0e1312008c00502ae0ec2007c2ef0aae00141058419091e381c72d8203002213141ed8ce7087e01f4202832700d6010c1fa83fb0006239c007850f0ea500460028e5b0416381c2488c41072e0e740618047064d00160008005007a00362428763061a0bac0ef84c4800b000401e80110002073401b8cb5063e0c24190830b061a37541818743001a001436b803f0802011a01fc609182100166ea82eb1a62321c65a80eb037a00fc224800503be1e4419d84c70a8a0d5c232400588920e8421483ef030e001401581eb008e360a01fc2eb0ac2159c634851d07d61312006cd31190e0b0c6cd8459001a10ec2ba872509a6075c01f804780061d5403d403f97be2ec44c18a11180e302c1928c08806f000401b803d861a03d201bc011000207342778ddb18ca03ec1918303000600dc2b18569075d00461748000801f000c00786e10ede034c621400f983e167c5fe400d8586237a005c59d1649001e011801d004208a41594001801a00f4003800b001e05d40008089035a10e4008810105ee03d425e8c9302de06b424a84270c2636d43048db300ce02fc15182b480230034000829d001200f4005800f02ea001c008831d05ee05bc3048e28807b003c003800d000203ec62a8c651bb632d40898cf102be01cc03682f7020e000c01e8037806e1cca01ec5630ad2024a01bc59d0b362fd2007c00b00020a5c14a800f01ea16dc1d9400f801600340038001052a00240078011052e0a2c0b7800d0012001c70380010016028407a84bd01820c7416680030b3e00962bd8b5e802310e415681ac801f00340008295001233c46ed800b052e044c2448c5500ea03ec0af8091001e000c3908007031e00a4632827105220a2c70380f5097612f42db831106aa36d46ee826b0b8213f401b400f885e10c41df867c801b0004190800b0002001c006800f002200040058007001a0924007802503821d7a012c00b0002001c006800f01ea0a5c008cc9311e5003e000800b000e00341998297091203d42db8734801b079424284ee800f0c64000c00b000e00342f88001001e33f46328c9302ea0814013844503aa24c2000c00d000e002c00080111c4a009464980aa804b001c008800b007a003425e8313004a0004007875f008e015446b846f0ebe12542af88e510ae222441a8c93074900f600880010016003c3af8315090619b407a402580ea01dc16d40198b8e2762008c0070002003418b8311061e0b1400880f50ebe17dc708857509d20bdc29380031c02054c5778017952e06644e340118002001c18b875f058a003418880f505ae14c4008857504ba1b242a48545098e155401588df0431004616c82d701ce316c723841f07020dd402c4001801a14840428271001612142448007002e12ec25e801106223894062872f0626104c00182cd0be60c5c00084f50e52156c04b40118622151c71280111b16014c29784cd11ad005e07a800d0a4203f400f8271001612142448029000e003c00b8e25062a362c029854b044614bc0f08254802f0b5c16c801700321bb42978cdf079e1b8c263843b08c900662ba855504b9005e2118938801f0c5c003400d800e0c7c003800f18ca0c5c006400f800e005c1888e250292002c00787e2802f03d4003831f002e006401283070019009600c8017060e079200cc017000e002c00c8cfd088a12447138d910c01006600b87e3000d005e0038c650016003e242831f0fcd001e00780170636002c25e80251b0a0c4c0718501190e006445a8d31000e0bc424a84ff01420b343df8c930ab2019c6d98db5106a0e1c01e402580d2)))) (q (q (ReplayFast.packedGroup 6 0x17d4152821f0cc619840dc84950d02193c34581d9057e16742cf840d0f52349c3cf84b309ae115468987b481b30e2c25681590d3e15f42bc857f19dd025e254848080f30bcc67c406382e62dd2030c8930c4e040405e405f8a32145407086cc803b007406f4051803a014202bc01d0525013e00e80ec809b007402b404b803a13ca024c01d09d500fe00e838e803f01e400ec0d900c2017c0df801d003e03dc0b080f1007e125424586f101e600fc24e83910e8900fe01780f1009a03dc02f80490096081c243840902060e8c378801f003a057c02f804f0092012c0318191093e10a43a6803f04da06640c18096820712dc3a6404d809a1d9207bc02f0092012c0ff80f180021bc2026c3110de2018402f802f037e074400f801d06260c340af873902a601343ab87150e5501360268049009603c45488199138103c60268049009603c2079c0f3061a086a079c0f30de21d0438f80f70e1a1bec0a9821b03a2151c1888773046e1cc42748e0881ef1bc402f801d0462313c030801f02160c1c0af81bf03c903ce189877f061e1cc43a081650ef103c655189d3033e2ba206cc75b00361d8206ac5fb0bb6367c08a40c599561be40cd8193163101de2a0847c80eb0c6c57c406780e201d403b80668013037400440c195aa064c5ba40bd83fe381c06a40b795f22c8c0bf8183148225247038dbb03fd00660608aef1646381c0ce8018805f1ff400d87f91cb21ffc2a3802f0b7102962848dce814303f4691409986fe0ffa003c531000d022608c876a807f0af44dd40398a5e0e342a48cdf1c7e1cd46f04025814a23a2005cadd17fe0aec5e34005801600140788313061a00fc0128d1504fe00e2012c2970049019e08e8466807f002c017403981321f240ad87f6805f00043c040258142002e005831301e200140128039107209fc1fc802f04420a946a886630c6e324445b402f854a20cc4568221192200bc3194039804a002c466800b01e2001418988c3054a165c21984a91a5620e2017cc310f5e30f2012c31301e200140058025094612ec25e8839116e230c11080b10dfe096a012c00b000a03c4189830d1a2a1b7c00188e11072239416685348017006c0058311061a009407c802f015e04844488c83013601d405b402f81e200140058025092a17d4186802f007e215c18880f90a8e0a5c6d8806700721e1201fc495021a03c400282a51a9e193406280028073320c0b5402f9a7a0a5c05e402580160014078831906260c441868321004a345433a8553185204bc17d802f1b6234f2012c00b000a03c418e831906260c44186832104fe12ec25e8c290072009417a8856804b009433280888073128c13f82970072054401f80250cbe02264268607104900fe17a82f901e618940518808807300fc2f08089021e00e4303882e81132a5c05c8aa88073212c16788a8805f0a943c68221005e11a42f082970f6d00be13f86630cc218dc3278c910f3a1e8c6a5829701ee1e82005c0f1005e002c17c82fb00720bec04487aa80730a5c3c3400b805e00e4186861f001500e600d88c8805f03c4002831301b200bc08182a50006006c2c588bf007220d2081c27f07f2006c4598263106900be06c800501e20c4c2d785ad005e0fe4001801b1166162c41a869f0afa0b9a017c0f1000a16bc01782fb01b21d743d3402f8b2e00ba06cc30d067a03c40ac800b8a8e0c7418c831306220c84001800b19f62bbc58a89c701b2167c0cc8b23163e078c54b400b8b9206d458a8569001503ce17a82f910050016002810301e20c4c188827f01e60a5c43587d5104e203c0ac822105f214ac35582630cc6199c433862f0db608ec0fa8095092a125c6738864800b042418e83130622154c0028d15185221bc3ea8827000621a44338837096628242cf8106800b36c400241098622001414b8313097a30a425d810301e20c7418c8311064209fc3ea88270006203c43388370a860be413289d9140618cc2cf8c31141e1aac44880b8820f0f6c05883451852287c1268a1882070c4443a40f386220012078c311061a218c18680f101e503de2a38d1109ce072427883550b9a00b2078c4cb02060a5c07b831d06320c4c186832104fe041c3ec800101e20fe46d88829102221ec43f821d0a560f9a078c5950f2e20a440880f110f9041e36f8102820b01ac001410381ee0c3420b40f1843a076c29e810f01e218d432786b10582167426c4067838e16a403340f7861a2232079c8871a2a00043ca40f199ae0c8a061cd1f19e6030a073c69f0f510396110859303b60f8a06fc229121903660ce827c81ab035452b8999034628c206ac0d51346065452040d5833a065c4cb40818b861e640408884819f172419140bd85ee02f2062c58b1aad03060348b22813f00a404f406b80d6167c20740bf994a09ec13a40b585d20c8a055cb390b3e2c62052cd25074d028e058822104b5027e1cd8492813b03f4230811e80b3160402c401983ca394400c409785d2284a049c3290b3e0ec2048c15302aa2202044c5c10f59021e5788af3075624da040c1550c6101ee0a984da80df020464b406b80d62abc0ce819b136d01ae5708b9480d30a840cb819b152d019e12488f280b3164c22b405586c6133a029c88b0ebd00de07e8520805b158c69b40118a8e003e29783b50a39003628c85151215) (q (ReplayFast.packedGroup 6 0x4c03d4157900a01ea0a7c6e300f505363ac807a80b7016c03d4083810601ea06bc0d700f5052e36b807a829323f403d41479a2e01ea0a2c6b700f5050e2ab8db482830f7c03d41399c4e01ea09bc3fd00f504d62e8807a8267117403d412d836e01ea092c66d00f5047e369807a823b339403d411999be01ea08bc6df00f504562b3807a8223152403d410f8a8a01ea086c53100f503ee20d807a81eb155c27f40df8ade01ea06cc57500f5034e5628b11033e27fa04bc121024601b42f2407b9aa60c34069802f00f6354c188887111ca025c44440d3917e354c18983f900f611e406c88e4819f0564067401f842e007a067cc4b05c6140c0d540a3826a0ada009c52f002501ee0178d53019e03d4464807b192622fc65e84a302a2127c69388b3061a222418980a3106901ee6b5809b01be034c47280cf005e01ec44440f58036354a06fc2ff11c9034e472852311a9033e43883111aa500561918005802a001407a40b391da037c001407791da01dc4614059918622dc02c88e080ab1d642a2800e808f0c6c63f403d9b7602bc02381e48063022c6dd86a1001210e4703802f0122190c018803d0886324c1ec8d7507a6030c675807108c631cc059861f062e0c4c06284af04062ce454f8055165902ce22183d91aea0c2c061403d8a5e14cc01e830681170c6c004c0471c0e0024057802e808f00241778dbb008e022c0d6404780120bbc0238c65019d011e0238ced0d5e021e1e1809e808f002407d82ef1b76043c08681830ca22bcc069844308720da4043816f025a113c23584110d2a0f6c33d826f0166011a086ce070219043e0048e071b7605dc086c091005d03ee00482ef1c0e36ec3a4808b811603ec0af85c9004a0c0a085c4b70213000c2dd88b681cf03ac07340e9935e2aec1308abe81cf03a406e83388173000465e40178bd202e400b40d9805e235441a88b31192036444440538a7e039c0294107820e2bdc4f081a3172d041e469829881b3148c06c410582c61ebc57741039aca0c6c50940c1997a226202cc1db0a7a016205fc547000a15ca00fc385029a007a057c06901822c8a048c8730122065c0574091926a064c4a44081810211c42dd80908127024c193409f813e02fa07bc57506f2137c107878a81db03b400140f38d9e10b431040f18642013a076c67906261b742e080ed111a19e43ae8001005e0c4468a81530f86383447040ed861a19e204bc5970b4a0a942198583012e10cc6fb40e78342068c4dc40cd878e24e205bc769171e03344f140af8336249a03ac075164502660bf802c811b28ac0cc89a0802b005404d405780ae1b22042c36d1ab612cc3b7406f8a0e225a029c9cd034a2a72028c9f70abe2832027c22705da34c401280e3044e392c6c7802501c602141d1816080932fe456481a5140500b664b8687132a066c0374025861a089c6de80f4802b0c640288025052e0a6c1908053028e0124027837d070a0dfc00a80af11e50056028829b06420a5c0128053028e013c024838506fe0df414e801507a200b400080050916026424c84a518262e5c0c1899080a3000418c80250642001414b805300a2381c231402d88ea11cc0244025805e0c84000828f011a0cc401284391c0e0c740824025811a00942438321052e0a3c0008333016e00b418c831d06ee18e415440b78a2a14646e886551bd10096046828f06620a5c19983210002058c18684a119ca1f94012852f0cd203ec2218d89007e15941e9408d8642000404681ff1c0e0c84000808d0632018c002829702d623cc0418c930fc9018e05b80bd02d2018a046c001051e0a7470880bb18520e6404685490d5e318409c816a81cb32f4070c001013500e601c8ce681af109406b40df8b661c0a06bc0e3072502be29783ce814b21d409488768123024408b40939b76024a04ac8230b7a2082049c001012a024c703876d005d027e1fb827500be0fb204ac0090127082c049831b0b4e1fac0bb8920812728fc4a38101012a06242d3831b0415019e09b80d7082100ae1a5802b0a09006e1868311013600041fc801b0dbe019c0498003059a058c01786151646345401780af0c7612b4464886b0a6a21fa049c0670006006c04d82ef0002349436f83f9061a0c4418d83171a2a02bc04d80010036097c01780930202019405e409381360c1c033802f0c2a000468a85b905de000c00d825f013e0294708820b0126069c25040a5805e02c404d80bd137a05f4052824b11f102be45988b110ce14d443d40a58162273c4df84ad04f1027e12f802f07120ec40588e111389019e1fc80af09760c3404f83111b5e345421b840b1c0603f4033835680370c4c00d88350a8e16e4052802f013612ec25f8831105a055424d82e10d46199c188830d104e3514414401b8036029618988388137026c3ae87b681371eec05287bd01be1e54072878d01c20b3404d40e5814a0c4c3de40e18f7602943de87b30a46132406f87950a8e1e041fc8d8101ce1e7a06fc0a5061a1ef2052c60b00050166133810f09660d1402c409b8a8e1e9418880df046e000c2c487810f260a9405287b30a46026c24a8c9f062608843c6409b8f4a1e040878d27013619ac189878d044203940dc87b503b2139a052c2a50f521854254843307e20b9405240df8622151c00185890f021e4c3c48ca1021e) (ReplayFast.packedGroup 6 0x27a006c09b0012001c00a8c6502c6054401780d9027204cc2458019092a051c1d382cd002201fc07286711042228c0cd81b2800f03b404d8001060e0434004800d01fa001413880290026007412b8555060e0434004800d01fa37a4087802919a6001c00280d90352058c1388013003a095c025801f00e6075200fc4370139003618b8009060e004c0708017013600bc0068ddb086e1a72006c013000a00241838017018e08c4006802f01c2103c10182890c8a19bc035807f0b8900360048307000a005c017800d0d11005e086809f02b2047c0888cf6801b0014183810d0026002413881630136121438c8c55001a01cc2964013805e00240b18029060e00dc6dd824519c60944089831706b6004c1258699006a038436c82310d120064359855f02ba005a00cc0cd058e191a00bc14b06ca053c2458c53170210d45c44013862e0c1c128800919c6092c6dd80370226058c04d802f002e06740cc80e10d1200b4207881303022b8c24382c715ba157c05f8012802f026c0178009022600dc6dd8017030200040164017805e0c5c004830704a2338c12582451b7600dc089802902c6005c242848918ce02344fe8a0713da16dc157815b002708c4092847b062a190415c8012802f0d6c344802d081e081c0198203090e0b1c00b819b136a157c0a2814f07ba26ca00bc231011e28742af8145029e028c1b08a188027195c0b3400981da010407080090062026c01780050032007c00b8307048a004c24c8e51020d004e00f802f00260f040a087e500c1007e1e284a08033010406c8019002a010407080090062026c017830702b2047c09a8e11062a04440ff82c90fca02041d08b11139e09845824019808203840048031005e007c008807f0c3e233418b804101c20024166809b005e011458e810500322c7c25484ad073e019a00fc551003e036c16281fe8063026c000809b008200c40f28307041600244748005094200e407680fb022e1f9201cc77100b500c6020809b005e381c02880390136010403481ad060e08c4703802f012600c403280e104be0a2c00480910c860c5c13b831302f2061406880c503ee2ba42578a8f050a0aec225812b01aa18f201cc09b0082381c017806901260384004803900f901a67038041013600bc02880710082381c166802f0062128c0348009060e12842218533071a027c1e94071808201c401880650946002418987e480e3010404d8e07005e014600081fe8063010404d80e100121d4447480050942021c01840458082026c017804503ca36ec0008062808b026c0178041059a381c00080ae802f0104166809b005e06b43af8e071b76005a020c321059a0c6c03a831f005e011402081a3034a2c545848a970406032c703813d147237040198131163a0f842af8a470ede2c6c1b68347163d0116166831b00ea01c404d831f005e280c4fb89c7040606844d78e07027a266c6e08033026205c43898051141a240407183dd04e6282c50780f70b3e0114042407581c206bc166807500e2038404d82cd005e0c6c509819f15aa381c09e811b0b5501c606e827301c2026c18f82cd1b760c6c04580ee80af1264029401180fe2232004cc930012124c1ce8517091a30d4649809b005e0c1c0088dbb0746092c62d80bd00e201b4080831700ae01fc0a1885b111a1c3c3158153033a272a008c30704620c6461a8c93013600bc00880bd018e040418b88e909c202ac1d88335040601e414488b70c8a12dc2c640118632124c28b8513091a30d46498ced018602ac703843908c60c5c189830f04ee052c056862d0022050c00540ab860e30d4649809b005e23a43918079028622dc09a84b711d9002604d80ab1b7600240f240ab81360b34017806304fa065c00c407f8022026c0768001022d004600880f300fe026c16680c1025202ac33386db0a4a039445240ab815600ba060c12910b901e62518011013600bc03c8495093a03040678cbd091622641cb84b31129033e24a809b005e01f445e84b30c4600e607680388183026c03c849d092a128c16680110036039c06780c100fa233c3f285bd0231033e42a8577109101e625182cd013600bc03c801b01ce033c0aa885d096e21320aac7e5094603060178cbd02520302079c129119d033e00d82cd013600bc09480cf10b9039e00d807f8252223a03cc011005e01e443f887d096a12cc447855310f501e625182cd0022026c017807f096a01e442e80ad019f033c28f80f30b61033e017812d0183229429286cf085a02ae1a0846d10760c3c43b4079805e12cc1668011013601e442a8553109901e60a980790946199c36d85b10a3e045a03fc4a3005e22f4429807f0cce1b6c29280c080ff054c67c4011813600bc067801b059a004425184ad0952229c429887d01da04b403f88990cce1b6c073401182c206bc16680cf08f2058c04d849b005e055400080ed00062cec5918005094200441838317048a23ec0554161859a11e40b1802f013605540008074819f04a433c888f10ba00bc04d854f0936055423c8079019e199c3f286db0a4a229408cc0050231057e24e8cbd112d039e29484e480f7039c03d405580aa01ea05fc0bf00f5057616a807a81ef03dc03d4039807201ea02bc05700f5056e2ab894082b30a3403d4007800e01ea007c00f00f50046008807a8027))) (q (ReplayFast.packedGroup 5 0x7fc6dd830900160c2c00f8ca500be0bb40f6812d029212643b6401d805e07fc6dd800f0416026a007c02f03fe36ec002801f0136128421a803d1a1600ec0f6800e8027001400f802f1a62321c18d822b003a008c1618273009a009c07f80130942015a009c03f01ae03d40094027887210f4029802587a21262011c30908c6002a00ec31b0045002e017801d001607fc01e809a80170c3400e830b000a08ac00f84af005e34c418f81e90046034c01280eb00160534176400b8c5a157c0054025800a013c698822b061a074c1768d1d069e0032011c30b01ba1a5c05d401d8632004400f830d095e00bc185831b062e07fc6dd8023003a026c25088e902ae0192011c01f095e00bc030809a803f124c0038397008e03b400f40218612001a00fc09b18fe0c2c1848317005e007c0ff80f90011007e0028ca50296124a00ec02f118e22840ad801d0c860a0404a401d805e04ec09180970242009c01080bd00e601b40f481d3189e18141d884e104c21a6c15789d08037001405a401981da053200bc011044e0bb4184801900220054712801709460014012830d044e392c12780ed02ba0e8c3f240198022005c25180f0802f001404d802f06120044186830b0002013c0128dbb00c603b409b82090032005c4f18b5b169e09841d0401998aa1d9c38e4017805e005c04c812e802f31f43b382b0802717542f581a10d4d00461828006801b208c09488208013001c18683a1005e001c1868005001200440068013002a013c00b80b10fca08b47388901197a21b200bc1af1176214440b801702a20064457815f08fe32f4037401988f21f9200bcc7f0fc9004e003830d060a22e4017854310ba364c476882301720874452823d11b500360178007061a0014004801705d20c6c18280bd002602c400640178192284c10480b1072a2142008c007000a00240088108802700bc05e88e900c217dc05b80d9001a004c5ad8261169e3424362802300aa02a2009c033036205a43888b11163209841018b050dd600ac5964011805e12dc0588a130206268c174800d93c605a44e74009800e0bbc00a804f0605001e04d800701da004c000800902c600bc006801100fe000c31088390cce1ba400b831511da01dc2a08585011216d40df807b0215005e41c802f0622006c2a98d1500b221d2009c30f062601fc059400781360004003400d80fe216a003c009000e005465b80ed005e003400b82cd025d00360028009000e005465b80ed001a3194138809b005e17842fe8775025e1b0c6dd84ef074e19c4021819b12a229345a0860f01a2049c0fe8c5300262dbc1b6836716e210d45b54013822a) (q (ReplayFast.packedGroup 3 0xc3400b800d014a0e84001800b01c20c6c18f800506160c2411680470d72028404d82fd0092032407482bb034a27c2005cd310cd2074a001c94300050026003830b0612004c186800f0016381c00f809b00221f944748dbb062e03b400440118026007c008809b0016128418c800f1c0e00546dd80870ee204b200ac0ed023900460098011061a003c0058e07003e00bc04d806104161f94076808280270014184800b002604fc17685190a2a029c07680de80270054007c00b1a620c8464381bd000e0c6c00c82ec8017001c184800b08c600bc00981ff1b760c24005801f0046003c00e876d087a0092011c02f0026) (ReplayFast.packedGroup 2 0x136001c0018017000a0ba401780210002006c1858e251a06341c181812e800b00040044003800e00bc0708003196a0022001c0e10012005c02e830b1baa0c24050831b063e002c0708005061a026c001800d069e12c417e8d77034a1bbc024400b81c2002418583090412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21831 : (runProg 6 (evenMask 217) (s21831,get4 s21831 0) p21831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h106 h112 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21831 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5052 u79 79) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z6980,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2025,Z7723,Z2025,Z2025⟩,Z3427⟩,⟨⟨(R u1 Z188 1),(R Z5563 u124 124),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1186,Z7134,Z1186,Z1186⟩,Z2321,Z3671⟩,⟨⟨Z440,Z6721,Z440,Z440⟩,⟨Z1519,Z7326,Z1519,Z1519⟩,(R u53 Z2724 53),Z4143⟩,⟨⟨Z665,Z6843,Z665,Z665⟩,⟨(R u68 Z1862 68),Z7468,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2928 57),(R (R (R (R Z4744 u48 48) u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5176 u48 48) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z7031,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2066,Z7835,Z2066,Z2066⟩,Z3495⟩,⟨⟨Z270,(R (R (R Z5690 u48 48) u112 112) u124 124),Z270,Z270⟩,⟨(R u57 Z1239 57),Z7188,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2398 u78 78) u112 112) u126 126),Z3739⟩,⟨⟨(R Z544 u79 79),Z6744,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z7358,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u53 Z2757 53),Z4250⟩,⟨⟨Z718,Z6897,Z718,Z718⟩,⟨Z1926,Z7507,Z1926,Z1926⟩,Z3072,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5332 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,Z7065,Z1107,Z1107⟩,(R u122 (R u106 Z2179 106) 122),Z3547⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5799 u48 48) u112 112) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1366 u31 31),Z7232,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R (R Z2449 u79 79) u112 112),Z3835⟩,⟨⟨(R u68 Z581 68),Z6769,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1765,Z7401,Z1765,Z1765⟩,(R u53 Z2821 53),(R Z4416 u126 126)⟩,⟨⟨(R u1 Z814 1),Z6919,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z7592,Z1963,Z1963⟩,(R u64 Z3275 64),(R (R Z4905 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5417 u90 90) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,Z7087,Z1135,Z1135⟩,(R (R Z2236 u105 105) u123 123),Z3593⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1470 u31 31),Z7284,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2658,Z3882⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6798,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1825 4),Z7437,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2891,(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨Z941,Z6942,Z941,Z941⟩,⟨Z1986,Z7649,Z1986,Z1986⟩,Z3375,(R Z4978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5079 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z6989,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,Z7750,Z2029,Z2029⟩,Z3462⟩,⟨⟨(R u65 Z208 65),(R (R Z5568 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),Z7161,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2336,Z3692⟩,⟨⟨(R u106 Z470 106),Z6731,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z7333,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,(R u53 Z2731 53),(R Z4178 u124 124)⟩,⟨⟨Z669,Z6865,Z669,Z669⟩,⟨(R u53 Z1879 53),Z7472,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3002 57),(R (R (R Z4761 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5228 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z7043,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2078 u112 112),Z3505⟩,⟨⟨(R Z279 u78 78),(R Z5722 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1296,Z7192,Z1296,Z1296⟩,Z2414,Z3775⟩,⟨⟨(R u4 Z551 4),Z6749,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),Z7372,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2761 53),(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R Z729 u31 31),Z6904,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1933,Z7512,Z1933,Z1933⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4876 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,Z7070,Z1118,Z1118⟩,(R u106 (R Z2184 u105 105) 106),Z3566⟩,⟨⟨(R u4 Z339 4),(R (R Z5819 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u95 Z1384 95),Z7238,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R u57 (R u53 Z2512 53) 57),Z3861⟩,⟨⟨(R u68 Z589 68),Z6776,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1788,Z7411,Z1788,Z1788⟩,(R u117 Z2835 117),Z4499⟩,⟨⟨Z864,Z6924,Z864,Z864⟩,⟨Z1968,Z7633,Z1968,Z1968⟩,Z3319,(R (R (R Z4930 u48 48) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5474 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,Z7108,Z1158,Z1158⟩,Z2242,Z3613⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z5850 u48 48) u112 112) u124 124) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u95 Z1476 95),Z7294,(R u95 Z1476 95),(R u95 Z1476 95)⟩,Z2666,Z3886⟩,⟨⟨Z653,Z6813,Z653,Z653⟩,⟨(R u4 Z1833 4),Z7441,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2898,(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z964,Z6949,Z964,Z964⟩,⟨Z2003,Z7671,Z2003,Z2003⟩,Z3384,(R Z5025 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5108 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z6997,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u48 48),Z7759,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3470⟩,⟨⟨(R u65 Z218 65),(R Z5582 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1219 96),Z7175,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R (R Z2346 u105 105) u125 125),Z3726⟩,⟨⟨Z514,Z6735,Z514,Z514⟩,⟨(R u96 (R u95 Z1586 95) 96),Z7340,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,(R u117 Z2737 117),Z4194⟩,⟨⟨Z676,Z6878,Z676,Z676⟩,⟨(R u117 Z1905 117),Z7477,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3012 57),(R (R Z4795 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5285 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z7053,Z1076,Z1076⟩,(R Z2082 u112 112),Z3534⟩,⟨⟨Z301,(R (R Z5733 u48 48) u112 112),Z301,Z301⟩,⟨Z1305,Z7198,Z1305,Z1305⟩,Z2418,Z3787⟩,⟨⟨(R u4 Z560 4),Z6759,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1724,Z7384,Z1724,Z1724⟩,(R u117 Z2783 117),(R Z4364 u126 126)⟩,⟨⟨Z759,Z6909,Z759,Z759⟩,⟨Z1944,Z7527,Z1944,Z1944⟩,(R Z3183 u58 58),(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5372 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,Z7076,Z1122,Z1122⟩,Z2198,Z3577⟩,⟨⟨(R u4 Z346 4),(R Z5837 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),Z7252,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2585 u58 58),Z3874⟩,⟨⟨Z599,Z6783,Z599,Z599⟩,⟨Z1799,Z7423,Z1799,Z1799⟩,(R u117 Z2845 117),Z4607⟩,⟨⟨Z888,Z6932,Z888,Z888⟩,⟨Z1972,Z7638,Z1972,Z1972⟩,Z3341,(R (R Z4948 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5490 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,Z7114,Z1165,Z1165⟩,(R (R Z2268 u42 42) u48 48),Z3637⟩,⟨⟨Z387,Z6217,Z387,Z387⟩,⟨Z1505,Z7299,Z1505,Z1505⟩,Z2698,(R (R (R Z4024 u48 48) u78 78) u112 112)⟩,⟨⟨Z657,Z6824,Z657,Z657⟩,⟨(R u4 Z1838 4),Z7448,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2908,(R Z4702 u126 126)⟩,⟨⟨Z969,Z6961,Z969,Z969⟩,⟨Z2010,Z7685,Z2010,Z2010⟩,Z3413,(R (R Z5034 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5158 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z7019,Z1018,Z1018⟩,⟨(R Z2056 u48 48),Z7806,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3488⟩,⟨⟨Z248,(R (R Z5673 u48 48) u112 112),Z248,Z248⟩,⟨Z1224,Z7180,Z1224,Z1224⟩,Z2357,Z3732⟩,⟨⟨Z529,Z6740,Z529,Z529⟩,⟨(R u96 (R u95 Z1634 95) 96),Z7350,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,(R u117 Z2745 117),Z4239⟩,⟨⟨Z710,Z6886,Z710,Z710⟩,⟨(R u117 Z1913 117),Z7484,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u64 Z3059 64),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5296 u48 48) u112 112) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z7058,Z1093,Z1093⟩,(R u106 Z2175 106),Z3542⟩,⟨⟨Z306,(R (R Z5737 u48 48) u112 112),Z306,Z306⟩,⟨Z1341,Z7212,Z1341,Z1341⟩,Z2438,Z3806⟩,⟨⟨(R u4 Z566 4),Z6765,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1738 u42 42),Z7389,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2817 53),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z6913,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1957,Z7568,Z1957,Z1957⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,Z7080,Z1126,Z1126⟩,Z2220,Z3585⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z5841 u48 48) u112 112) u114 114) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1426 96),Z7269,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2635,Z3878⟩,⟨⟨Z615,Z6789,Z615,Z615⟩,⟨Z1815,Z7430,Z1815,Z1815⟩,(R u64 Z2876 64),(R (R Z4658 u48 48) u112 112)⟩,⟨⟨Z917,Z6936,Z917,Z917⟩,⟨Z1976,Z7645,Z1976,Z1976⟩,Z3355,(R (R (R Z4972 u48 48) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5525 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1174,Z7124,Z1174,Z1174⟩,Z2295,Z3645⟩,⟨⟨(R u65 Z415 65),Z6715,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,Z7304,Z1509,Z1509⟩,(R Z2715 u114 114),(R (R Z4114 u79 79) u126 126)⟩,⟨⟨Z661,Z6829,Z661,Z661⟩,⟨(R u68 Z1854 68),Z7461,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2920 57),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u4 Z978 4),Z6976,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2016,Z7694,Z2016,Z2016⟩,Z3420,(R (R (R Z5038 u48 48) u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5057 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z6982,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,Z7727,Z2026,Z2026⟩,Z3428⟩,⟨⟨(R u65 Z202 65),(R Z5564 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1192,Z7135,Z1192,Z1192⟩,Z2323,Z3684⟩,⟨⟨Z461,Z6726,Z461,Z461⟩,⟨Z1520,Z7328,Z1520,Z1520⟩,(R u53 Z2725 53),(R Z4167 u114 114)⟩,⟨⟨Z666,Z6844,Z666,Z666⟩,⟨(R u68 Z1863 68),Z7469,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u57 Z2929 57) u58 58),(R (R Z4750 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5177 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z7038,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2068,Z7838,Z2068,Z2068⟩,Z3498⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5691 u48 48) u112 112) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),Z7189,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2401,Z3741⟩,⟨⟨(R Z545 u79 79),Z6745,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7359,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u53 Z2758 53),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩,⟨⟨Z720,Z6898,Z720,Z720⟩,⟨Z1928,Z7508,Z1928,Z1928⟩,(R Z3076 u58 58),(R Z4855 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,Z7066,Z1108,Z1108⟩,(R u106 Z2180 106),Z3550⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5800 u48 48) u112 112) u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1367 u31 31),Z7234,(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R (R Z2450 u79 79) u112 112),Z3837⟩,⟨⟨(R u68 Z583 68),Z6773,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1770,Z7405,Z1770,Z1770⟩,(R u53 Z2822 53),Z4418⟩,⟨⟨(R u65 Z840 65),Z6920,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1964,Z7593,Z1964,Z1964⟩,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R Z4907 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5424 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),Z7091,(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R (R Z2238 u105 105) u123 123),Z3594⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1471 u31 31),Z7287,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R (R Z2660 u113 113) u123 123),Z3883⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6801,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),Z7438,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2892,(R (R Z4670 u48 48) u112 112)⟩,⟨⟨Z942,Z6943,Z942,Z942⟩,⟨Z1995,Z7650,Z1995,Z1995⟩,Z3376,(R (R (R Z4995 u48 48) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5081 u48 48) u90 90) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z6994,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z7755,Z2030,Z2030⟩,Z3464⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1210 96),Z7167,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R Z2342 u105 105) u125 125),Z3719⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6732,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z7337,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,(R u53 Z2732 53),(R Z4182 u126 126)⟩,⟨⟨Z670,Z6870,Z670,Z670⟩,⟨(R u53 Z1885 53),Z7474,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3003 57),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z7049,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2079,Z3506⟩,⟨⟨(R Z280 u78 78),(R (R Z5725 u48 48) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1299,Z7194,Z1299,Z1299⟩,Z2415,Z3778⟩,⟨⟨(R u4 Z554 4),Z6752,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1698 65),Z7377,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2762 53),(R (R Z4344 u48 48) u112 112)⟩,⟨⟨(R Z730 u31 31),Z6905,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1937,Z7518,Z1937,Z1937⟩,(R u57 (R u53 Z3123 53) 57),(R Z4879 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5364 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z7071,Z1119,Z1119⟩,Z2189,Z3568⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1391 u89 89) u123 123),Z7244,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R u68 Z590 68),Z6780,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1789,Z7412,Z1789,Z1789⟩,(R u117 Z2836 117),Z4510⟩,⟨⟨Z869,Z6926,Z869,Z869⟩,⟨Z1969,Z7635,Z1969,Z1969⟩,Z3331,(R (R Z4938 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5481 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u95 Z1160 95),Z7111,(R u95 Z1160 95),(R u95 Z1160 95)⟩,(R (R Z2264 u42 42) u48 48),Z3620⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1487 95),Z7295,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2668,Z3892⟩,⟨⟨Z654,Z6818,Z654,Z654⟩,⟨(R u4 Z1834 4),Z7445,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2901,(R (R Z4683 u114 114) u124 124)⟩,⟨⟨Z966,Z6952,Z966,Z966⟩,⟨Z2005,Z7674,Z2005,Z2005⟩,Z3385,(R (R (R Z5029 u48 48) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5111,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z6998,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2053,Z7763,Z2053,Z2053⟩,Z3471⟩,⟨⟨(R u65 Z219 65),(R Z5586 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1221,Z7176,Z1221,Z1221⟩,(R (R Z2347 u105 105) u125 125),Z3727⟩,⟨⟨Z515,Z6736,Z515,Z515⟩,⟨(R u96 (R u95 Z1588 95) 96),Z7341,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,(R u117 Z2740 117),Z4198⟩,⟨⟨Z706,Z6879,Z706,Z706⟩,⟨(R u117 Z1907 117),Z7479,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3013 57),(R (R (R Z4806 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5290 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,Z7055,Z1087,Z1087⟩,(R u57 Z2095 57),Z3538⟩,⟨⟨Z302,(R (R Z5734 u48 48) u112 112),Z302,Z302⟩,⟨(R Z1310 u58 58),Z7199,(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2419,Z3789⟩,⟨⟨(R u4 Z561 4),Z6760,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1734 u42 42),Z7385,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2789 117),Z4366⟩,⟨⟨Z760,Z6910,Z760,Z760⟩,⟨Z1950,Z7528,Z1950,Z1950⟩,Z3211,(R (R (R (R Z4883 u48 48) u78 78) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,Z7077,Z1123,Z1123⟩,Z2212,Z3578⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1419 u32 32),Z7253,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2613,Z3875⟩,⟨⟨Z602,Z6786,Z602,Z602⟩,⟨Z1808,Z7424,Z1808,Z1808⟩,(R u117 Z2846 117),(R (R (R Z4649 u48 48) u112 112) u114 114)⟩,⟨⟨(R Z911 u90 90),Z6933,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1973,Z7639,Z1973,Z1973⟩,Z3351,(R (R (R Z4950 u79 79) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5491 u48 48) u112 112) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1167,Z7116,Z1167,Z1167⟩,(R u106 Z2270 106),Z3641⟩,⟨⟨(R u1 Z389 1),Z6253,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1506,Z7301,Z1506,Z1506⟩,Z2699,(R Z4046 u78 78)⟩,⟨⟨Z658,Z6825,Z658,Z658⟩,⟨(R u68 Z1848 68),Z7449,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2909 u128 128),(R Z4704 u126 126)⟩,⟨⟨Z970,Z6964,Z970,Z970⟩,⟨Z2011,Z7689,Z2011,Z2011⟩,Z3415,(R Z5035 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5165 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z7020,Z1023,Z1023⟩,⟨Z2059,Z7810,Z2059,Z2059⟩,Z3489⟩,⟨⟨Z250,(R (R Z5680 u48 48) u112 112),Z250,Z250⟩,⟨(R u96 Z1226 96),Z7182,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2358,Z3733⟩,⟨⟨Z535,Z6741,Z535,Z535⟩,⟨(R u96 (R u95 Z1635 95) 96),Z7355,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,(R u117 Z2751 117),(R Z4242 u124 124)⟩,⟨⟨Z712,Z6891,Z712,Z712⟩,⟨(R u117 Z1914 117),Z7491,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u64 Z3069 64),(R (R (R Z4842 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5297 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z7062,Z1100,Z1100⟩,(R u122 (R u106 Z2176 106) 122),Z3543⟩,⟨⟨(R Z328 u79 79),(R Z5752 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1349,Z7217,Z1349,Z1349⟩,Z2439,Z3809⟩,⟨⟨(R u68 Z574 68),Z6766,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1743 106),Z7392,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2818 53),(R Z4398 u114 114)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6914,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1959,Z7576,Z1959,Z1959⟩,(R u64 Z3265 64),(R (R (R (R Z4887 u48 48) u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1127,Z7083,Z1127,Z1127⟩,Z2222,Z3586⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1444 u90 90) u124 124),Z7275,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,Z2639,Z3879⟩,⟨⟨Z644,Z6790,Z644,Z644⟩,⟨Z1816,Z7431,Z1816,Z1816⟩,(R u64 Z2877 64),(R (R Z4660 u48 48) u112 112)⟩,⟨⟨Z935,Z6938,Z935,Z935⟩,⟨Z1977,Z7646,Z1977,Z1977⟩,Z3357,(R Z4975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5535 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u95 Z1175 95),Z7131,(R u95 Z1175 95),(R u95 Z1175 95)⟩,Z2318,Z3647⟩,⟨⟨(R u65 Z418 65),Z6716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1510,Z7305,Z1510,Z1510⟩,(R (R Z2716 u114 114) u124 124),(R (R Z4116 u79 79) u126 126)⟩,⟨⟨Z662,Z6834,Z662,Z662⟩,⟨(R u68 Z1857 68),Z7462,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2921 57),(R Z4726 u124 124)⟩,⟨⟨(R u4 Z980 4),Z6977,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2021,Z7695,Z2021,Z2021⟩,Z3422,(R (R (R (R Z5039 u48 48) u79 79) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5066 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z6985,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2027,Z7743,Z2027,Z2027⟩,Z3430⟩,⟨⟨(R u65 Z206 65),Z5565,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),Z7154,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2325,Z3689⟩,⟨⟨(R Z462 u42 42),Z6727,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1528 96),Z7329,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u53 Z2728 53),Z4170⟩,⟨⟨Z667,Z6845,Z667,Z667⟩,⟨(R u68 Z1864 68),Z7470,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z3000 57),(R (R Z4752 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z7041,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2072,Z7840,Z2072,Z2072⟩,Z3501⟩,⟨⟨(R Z276 u78 78),(R (R Z5692 u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),Z7190,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2412,Z3756⟩,⟨⟨Z546,Z6746,Z546,Z546⟩,⟨(R u1 Z1663 1),Z7360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2759 53),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z723,Z6901,Z723,Z723⟩,⟨Z1929,Z7509,Z1929,Z1929⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4869 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5336 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,Z7068,Z1110,Z1110⟩,(R u122 (R u106 Z2181 106) 122),Z3551⟩,⟨⟨Z334,(R (R Z5801 u48 48) u112 112),Z334,Z334⟩,⟨(R u95 Z1373 95),Z7235,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R (R Z2451 u79 79) u112 112),Z3854⟩,⟨⟨(R u68 Z586 68),Z6774,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1782,Z7407,Z1782,Z1782⟩,(R u117 Z2833 117),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u65 Z843 65),Z6921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1965,Z7594,Z1965,Z1965⟩,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R (R (R Z4914 u48 48) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5447 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1153 u31 31),Z7095,(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R (R Z2239 u105 105) u123 123),Z3595⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5848 u48 48) u112 112) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,Z7288,Z1472,Z1472⟩,(R (R Z2661 u113 113) u123 123),Z3884⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6803,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1828 4),Z7439,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2895,(R (R Z4672 u48 48) u112 112)⟩,⟨⟨Z958,Z6944,Z958,Z958⟩,⟨Z2001,Z7660,Z2001,Z2001⟩,Z3380,(R (R (R Z5005 u48 48) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5084 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z6995,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,Z7756,Z2033,Z2033⟩,Z3465⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1212,Z7168,Z1212,Z1212⟩,(R (R Z2344 u105 105) u125 125),Z3721⟩,⟨⟨Z493,Z6733,Z493,Z493⟩,⟨(R u96 (R u95 Z1583 95) 96),Z7338,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,(R u53 Z2735 53),(R Z4184 u126 126)⟩,⟨⟨Z671,Z6872,Z671,Z671⟩,⟨(R u117 Z1900 117),Z7475,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3010 57),(R (R (R Z4777 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5261 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z7050,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2080 u112 112),Z3527⟩,⟨⟨Z281,(R Z5730 u126 126),Z281,Z281⟩,⟨Z1300,Z7196,Z1300,Z1300⟩,Z2416,Z3780⟩,⟨⟨(R u4 Z555 4),Z6754,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7380,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2763 53),(R Z4358 u124 124)⟩,⟨⟨(R Z731 u31 31),Z6906,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1939,Z7520,Z1939,Z1939⟩,(R u64 Z3173 64),(R (R Z4880 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,Z7072,Z1120,Z1120⟩,Z2194,Z3574⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z7245,Z1394,Z1394⟩,Z2576,Z3868⟩,⟨⟨(R u68 Z592 68),Z6781,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1790,Z7419,Z1790,Z1790⟩,(R u117 Z2843 117),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨Z882,Z6928,Z882,Z882⟩,⟨Z1970,Z7636,Z1970,Z1970⟩,Z3337,(R (R Z4944 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5488 u48 48) u112 112) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z7112,Z1161,Z1161⟩,(R Z2266 u42 42),Z3632⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7296,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2671,(R (R Z3973 u78 78) u79 79)⟩,⟨⟨Z655,Z6819,Z655,Z655⟩,⟨(R u4 Z1836 4),Z7446,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2906 u128 128),(R Z4690 u114 114)⟩,⟨⟨Z967,Z6955,Z967,Z967⟩,⟨Z2007,Z7675,Z2007,Z2007⟩,Z3390,(R Z5032 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5131 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z7009,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2054 u48 48),Z7764,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3472⟩,⟨⟨Z228,(R (R Z5656 u48 48) u112 112),Z228,Z228⟩,⟨(R u96 Z1222 96),Z7177,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2348,Z3729⟩,⟨⟨Z517,Z6737,Z517,Z517⟩,⟨(R u95 (R Z1605 u79 79) 95),Z7343,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,(R u117 Z2741 117),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z707,Z6884,Z707,Z707⟩,⟨(R u117 Z1909 117),Z7480,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3014 57),(R (R (R Z4819 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5294 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z7056,Z1088,Z1088⟩,(R u106 Z2173 106),Z3539⟩,⟨⟨Z303,(R (R (R Z5735 u48 48) u112 112) u124 124),Z303,Z303⟩,⟨(R Z1311 u58 58),Z7200,(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2420,Z3791⟩,⟨⟨(R u4 Z563 4),Z6761,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,Z7386,Z1735,Z1735⟩,(R u53 Z2807 53),Z4378⟩,⟨⟨(R Z779 u32 32),Z6911,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1952,Z7554,Z1952,Z1952⟩,(R Z3237 u31 31),(R (R (R Z4884 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,Z7078,Z1124,Z1124⟩,Z2214,Z3582⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5839 u48 48) u112 112) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1420 u32 32),Z7254,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2623,Z3876⟩,⟨⟨Z603,Z6787,Z603,Z603⟩,⟨Z1813,Z7428,Z1813,Z1813⟩,(R u117 Z2848 117),(R (R (R Z4650 u48 48) u112 112) u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6934,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1974,Z7641,Z1974,Z1974⟩,Z3352,(R (R (R Z4959 u48 48) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5492 u48 48) u112 112) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u95 Z1169 95),Z7118,(R u95 Z1169 95),(R u95 Z1169 95)⟩,(R u106 Z2272 106),Z3642⟩,⟨⟨(R u1 Z392 1),Z6493,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1507,Z7302,Z1507,Z1507⟩,(R (R Z2713 u114 114) u124 124),(R Z4050 u79 79)⟩,⟨⟨Z659,Z6826,Z659,Z659⟩,⟨(R u68 Z1851 68),Z7450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2910 u128 128),Z4719⟩,⟨⟨(R u4 Z973 4),Z6971,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2012,Z7692,Z2012,Z2012⟩,Z3417,(R (R (R (R Z5036 u48 48) u79 79) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z7024,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2060,Z7823,Z2060,Z2060⟩,Z3491⟩,⟨⟨Z251,(R (R (R Z5687 u48 48) u112 112) u114 114),Z251,Z251⟩,⟨(R u96 Z1228 96),Z7184,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2368,Z3737⟩,⟨⟨(R Z540 u79 79),Z6742,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z7356,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4246 u126 126)⟩,⟨⟨Z714,Z6894,Z714,Z714⟩,⟨(R u117 Z1917 117),Z7501,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u64 Z3070 64),(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z7063,Z1101,Z1101⟩,(R u106 Z2177 106),Z3545⟩,⟨⟨(R Z329 u79 79),(R (R Z5789 u48 48) u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1363 u31 31),Z7224,(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2441,Z3823⟩,⟨⟨(R u68 Z577 68),Z6767,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1749 106),Z7399,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2819 53),Z4407⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6917,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1961,Z7578,Z1961,Z1961⟩,(R u64 Z3266 64),(R (R (R Z4888 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,Z7084,Z1128,Z1128⟩,Z2224,Z3589⟩,⟨⟨(R u68 Z365 68),(R (R Z5843 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,Z7280,Z1447,Z1447⟩,Z2646,Z3880⟩,⟨⟨Z645,Z6791,Z645,Z645⟩,⟨Z1818,Z7432,Z1818,Z1818⟩,Z2878,(R (R (R Z4664 u48 48) u112 112) u124 124)⟩,⟨⟨Z938,Z6940,Z938,Z938⟩,⟨Z1982,Z7647,Z1982,Z1982⟩,Z3359,(R (R Z4976 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5552 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,Z7132,Z1178,Z1178⟩,Z2319,Z3649⟩,⟨⟨(R u65 Z424 65),Z6717,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1517,Z7309,Z1517,Z1517⟩,(R Z2717 u124 124),Z4122⟩,⟨⟨Z663,Z6835,Z663,Z663⟩,⟨(R u68 Z1859 68),Z7463,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2926 57),(R Z4730 u126 126)⟩,⟨⟨(R u4 Z982 4),Z6978,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,Z7719,Z2022,Z2022⟩,Z3424,(R (R (R (R Z5040 u48 48) u79 79) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5077 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z6988,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2028,Z7744,Z2028,Z2028⟩,Z3456⟩,⟨⟨(R u65 Z207 65),(R (R Z5567 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),Z7159,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2330,Z3691⟩,⟨⟨(R Z464 u42 42),Z6728,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z7332,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,(R u53 Z2729 53),Z4175⟩,⟨⟨Z668,Z6846,Z668,Z668⟩,⟨(R u53 Z1874 53),Z7471,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3001 57),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5215 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z7042,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2077 u112 112),Z7844,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3503⟩,⟨⟨Z277,(R (R Z5718 u48 48) u112 112),Z277,Z277⟩,⟨Z1293,Z7191,Z1293,Z1293⟩,Z2413,Z3763⟩,⟨⟨(R u4 Z548 4),Z6748,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1668 1),Z7371,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u53 Z2760 53),Z4314⟩,⟨⟨(R Z728 u31 31),Z6902,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1931,Z7510,Z1931,Z1931⟩,(R u57 (R u53 Z3116 53) 57),(R Z4872 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5339 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,Z7069,Z1116,Z1116⟩,(R u122 (R u106 Z2182 106) 122),Z3563⟩,⟨⟨(R u4 Z335 4),(R (R Z5818 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,Z7236,Z1375,Z1375⟩,(R (R Z2452 u79 79) u112 112),Z3860⟩,⟨⟨(R u68 Z587 68),Z6775,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1787,Z7408,Z1787,Z1787⟩,(R u117 Z2834 117),(R Z4491 u114 114)⟩,⟨⟨(R u65 Z849 65),Z6922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z7620,Z1966,Z1966⟩,Z3317,(R (R Z4919 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5457 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),Z7107,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R (R Z2241 u105 105) u123 123),Z3596⟩,⟨⟨(R u68 Z373 68),(R (R Z5849 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1473 u31 31),Z7290,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R (R Z2665 u113 113) u123 123),Z3885⟩,⟨⟨(R Z650 u78 78),Z6808,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1831 4),Z7440,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2897,(R Z4679 u114 114)⟩,⟨⟨Z961,Z6947,Z961,Z961⟩,⟨Z2002,Z7665,Z2002,Z2002⟩,Z3382,(R (R (R Z5022 u48 48) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5095 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z6996,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2051 u48 48),Z7757,(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3469⟩,⟨⟨(R u65 Z214 65),(R (R Z5571 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),Z7173,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2345 u125 125),Z3725⟩,⟨⟨Z512,Z6734,Z512,Z512⟩,⟨(R u96 (R u95 Z1584 95) 96),Z7339,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,(R u53 Z2736 53),Z4186⟩,⟨⟨Z672,Z6874,Z672,Z672⟩,⟨(R u117 Z1903 117),Z7476,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3011 57),(R (R (R (R Z4792 u48 48) u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5278 u48 48) u112 112),Z35,Z35⟩,⟨Z1070,Z7051,Z1070,Z1070⟩,(R Z2081 u112 112),Z3531⟩,⟨⟨Z290,Z5731,Z290,Z290⟩,⟨Z1302,Z7197,Z1302,Z1302⟩,Z2417,Z3783⟩,⟨⟨(R u4 Z557 4),Z6758,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,Z7381,Z1712,Z1712⟩,(R u117 Z2782 117),(R Z4362 u126 126)⟩,⟨⟨Z758,Z6907,Z758,Z758⟩,⟨Z1942,Z7526,Z1942,Z1942⟩,(R u64 Z3174 64),(R (R Z4881 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5371 u90 90) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z7075,Z1121,Z1121⟩,Z2196,Z3575⟩,⟨⟨(R u4 Z345 4),(R (R Z5822 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1398,Z7251,Z1398,Z1398⟩,(R Z2582 u58 58),Z3873⟩,⟨⟨Z595,Z6782,Z595,Z595⟩,⟨Z1796,Z7420,Z1796,Z1796⟩,(R u117 Z2844 117),(R Z4546 u126 126)⟩,⟨⟨Z885,Z6929,Z885,Z885⟩,⟨Z1971,Z7637,Z1971,Z1971⟩,Z3339,(R (R (R (R Z4945 u48 48) u79 79) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5489 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u95 Z1163 95),Z7113,(R u95 Z1163 95),(R u95 Z1163 95)⟩,(R Z2267 u48 48),Z3633⟩,⟨⟨Z384,Z5989,Z384,Z384⟩,⟨Z1500,Z7297,Z1500,Z1500⟩,Z2677,(R (R Z3975 u78 78) u79 79)⟩,⟨⟨Z656,Z6823,Z656,Z656⟩,⟨(R u4 Z1837 4),Z7447,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2907 u128 128),(R Z4692 u114 114)⟩,⟨⟨Z968,Z6956,Z968,Z968⟩,⟨Z2008,Z7683,Z2008,Z2008⟩,Z3412,(R (R Z5033 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z7017,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u48 48),Z7803,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3473⟩,⟨⟨Z242,Z5662,Z242,Z242⟩,⟨(R u96 Z1223 96),Z7178,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2356,Z3730⟩,⟨⟨Z523,Z6738,Z523,Z523⟩,⟨(R u96 (R u95 Z1633 95) 96),Z7349,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,(R u117 Z2744 117),Z4234⟩,⟨⟨Z709,Z6885,Z709,Z709⟩,⟨(R u117 Z1911 117),Z7483,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3015 57),(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,Z7057,Z1090,Z1090⟩,(R u122 (R u106 Z2174 106) 122),Z3540⟩,⟨⟨Z304,(R (R (R Z5736 u48 48) u112 112) u126 126),Z304,Z304⟩,⟨(R Z1313 u58 58),Z7205,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2421,Z3801⟩,⟨⟨(R u4 Z564 4),Z6764,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1736 u42 42),Z7388,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2810 53),Z4390⟩,⟨⟨(R Z780 u48 48),Z6912,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1954,Z7567,Z1954,Z1954⟩,(R u95 Z3257 95),(R (R (R Z4885 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,Z7079,Z1125,Z1125⟩,Z2215,Z3583⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1425 96),Z7265,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2634,Z3877⟩,⟨⟨Z609,Z6788,Z609,Z609⟩,⟨Z1814,Z7429,Z1814,Z1814⟩,Z2859,(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z6935,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1975,Z7644,Z1975,Z1975⟩,Z3353,(R Z4971 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5493 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u95 Z1172 95),Z7123,(R u95 Z1172 95),(R u95 Z1172 95)⟩,(R (R Z2293 u112 112) u124 124),Z3644⟩,⟨⟨(R u1 Z398 1),Z6553,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1508,Z7303,Z1508,Z1508⟩,(R (R Z2714 u114 114) u124 124),(R Z4066 u79 79)⟩,⟨⟨Z660,Z6827,Z660,Z660⟩,⟨(R u68 Z1853 68),Z7451,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2911 u128 128),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u4 Z976 4),Z6972,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,Z7693,Z2013,Z2013⟩,Z3418,(R (R (R Z5037 u48 48) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z7028,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2062,Z7833,Z2062,Z2062⟩,Z3493⟩,⟨⟨Z264,(R (R Z5689 u48 48) u112 112),Z264,Z264⟩,⟨Z1231,Z7185,Z1231,Z1231⟩,(R u106 Z2379 106),Z3738⟩,⟨⟨(R Z541 u79 79),Z6743,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z7357,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u53 Z2755 53),(R Z4248 u126 126)⟩,⟨⟨Z716,Z6896,Z716,Z716⟩,⟨Z1924,Z7502,Z1924,Z1924⟩,(R u64 Z3071 64),(R (R (R Z4852 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5329 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z7064,Z1105,Z1105⟩,(R u122 (R u106 Z2178 106) 122),Z3546⟩,⟨⟨Z330,(R (R Z5798 u48 48) u112 112),Z330,Z330⟩,⟨(R Z1364 u31 31),Z7228,(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2444,Z3830⟩,⟨⟨(R u68 Z580 68),Z6768,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1761 u114 114),Z7400,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u53 Z2820 53),(R Z4414 u126 126)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6918,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1962,Z7586,Z1962,Z1962⟩,(R u64 Z3269 64),(R (R Z4903 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5413 u90 90) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z7085,Z1129,Z1129⟩,Z2233,Z3591⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1469 u31 31),Z7281,(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2649,Z3881⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6796,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),Z7434,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u64 Z2879 64),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨Z940,Z6941,Z940,Z940⟩,⟨Z1984,Z7648,Z1984,Z1984⟩,Z3373,(R (R Z4977 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5559 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z7133,Z1182,Z1182⟩,Z2320,Z3651⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z6719,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1518,Z7310,Z1518,Z1518⟩,(R (R Z2718 u114 114) u124 124),Z4134⟩,⟨⟨Z664,Z6842,Z664,Z664⟩,⟨(R u68 Z1860 68),Z7466,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2927 57),(R Z4732 u126 126)⟩,⟨⟨(R u4 Z984 4),Z6979,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2024,Z7720,Z2024,Z2024⟩,Z3425,(R (R (R Z5041 u48 48) u79 79) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21831 ok21831)
