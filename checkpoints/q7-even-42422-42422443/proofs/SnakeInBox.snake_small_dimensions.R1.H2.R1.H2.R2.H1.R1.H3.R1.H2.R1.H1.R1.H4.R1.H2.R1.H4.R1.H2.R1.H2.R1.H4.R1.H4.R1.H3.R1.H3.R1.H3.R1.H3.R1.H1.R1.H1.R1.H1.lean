import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36656 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375389) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 6862999539014284247086) (lf 11745452171) (lf 11745452171)) (node (lf 12027736546106405347394) (lf 1022420481854636088) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 140202833862863) (lf 6936723451720333836310) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 113261375783055) (lf 3342673) (lf 113261375783055) (lf 113261375783055)) (node (lf 1369121227708629008) (lf 8265060181606887161914) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121509793849485) (lf 5903633720499123699724) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805189808295) (lf 8560280126788628873242) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 138553901154406) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619411) (lf 5903624714399380570126) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 7010591501604692099110) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013887651) (lf 138552156323916) (lf 12013887651) (lf 12013887651)) (node (lf 16980091067) (lf 1022431474689376278) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454455960) (lf 7010483405318030360596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024123) (lf 8117459208518689669180) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3457325) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 123156980039726) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 1044959920737026108) (lf 5973286983) (lf 5973286983)) (node (lf 53332690018337) (lf 7969849206241004863510) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14026940559) (lf 3440987) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 8486466156383682871372) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 8559982881516640485388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129196200) (lf 7010591498306157215776) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1022424876948422668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1531274456747098132) (lf 8117315068041846112270) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1728691) (lf 8191345251910836518950) (lf 1728691) (lf 1728691))) (node (node (lf 1368103) (lf 1785946) (lf 1368103) (lf 1368103)) (node (lf 1432213954964668462) (lf 1022438072027676698) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9224371956933029609626) (lf 6936768486617095995412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054703804) (lf 8560262132181328658494) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 9297996781644673400884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 1044959921408114758) (lf 15638077641) (lf 15638077641)) (node (lf 123710025212065) (lf 8191075029336124031002) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 12013723795) (lf 3424615) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 117661569302606) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609439694991) (lf 7969741114352389636108) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958115) (lf 8117450185926272122912) (lf 1958115) (lf 1958115))) (node (node (lf 1812111373) (lf 119858847760436) (lf 1812111373) (lf 1812111373)) (node (lf 9150418326558640242840) (lf 1022431474152505358) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 8191237152325639897102) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 8117540266714912718896) (lf 17114800375) (lf 17114800375))) (node (node (lf 1035927981531652258) (lf 139654620758136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819308705) (lf 1022439171941974048) (lf 12819308705) (lf 12819308705)) (node (lf 8389402717) (lf 8560136008302017871892) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 8191345269503022563398) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 9372080995515052818484) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698504387) (lf 7010402336126691033100) (lf 14698504387) (lf 14698504387)) (node (lf 1859747) (lf 7231970438291049119770) (lf 1859747) (lf 1859747))) (node (node (lf 10256777044238889312274) (lf 3539315) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 31339772796951) (lf 9298194958719975735382) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085573325) (lf 7969849200743446724620) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315497005) (lf 8117360116132747804708) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478164982626674442252) (lf 112162668904506) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 9224227824150619963546) (lf 1022424877485293588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120967257) (lf 5903651739295679725588) (lf 8120967257) (lf 8120967257)) (node (lf 8121032761) (lf 8191291218610912624696) (lf 8121032761) (lf 8121032761))) (node (node (lf 11879653541) (lf 112161729380396) (lf 11879653541) (lf 11879653541)) (node (lf 14161584323) (lf 1022421580158320678) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 8191345242015231868948) (lf 53332690034767) (lf 53332690034767)) (lf 3260681)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 9297969756748374245422) (lf 1417261) (lf 1417261)) (node (lf 118211393151171) (lf 1022431476971077688) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699579599) (lf 6936768487716607623190) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 2214731791) (lf 3490133) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 130306960662733) (lf 8117243009348296425484) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076843046387410583718) (lf 7969732118148251156512) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5973155865) (lf 3342721) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 9372081032898448162936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 8191020979543525720078) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7010609516003201613862) (lf 2023669) (lf 2023669))) (node (node (lf 3557072931) (lf 123159127523406) (lf 3557072931) (lf 3557072931)) (node (lf 12685058221) (lf 1044959918186889238) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 7969714097152671875092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 8191291220809935880252) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1188989886728962064) (lf 3178801) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1022438074443595838) (lf 7047028805) (lf 7047028805)) (node (lf 53332555800657) (lf 8191291199919214952470) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11879587985) (lf 3277151) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 9298140910026889052236) (lf 12550824099) (lf 12550824099)) (node (lf 52232238784527) (lf 6936696424625011425292) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007725) (lf 8191183119025716002848) (lf 1007725) (lf 1007725))) (node (node (lf 120409073868947) (lf 113261375242286) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639145) (lf 1022438071088152588) (lf 12416639145) (lf 12416639145)) (node (lf 52232775721031) (lf 7305739393590442262542) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 7010609521500759752752) (lf 16980549813) (lf 16980549813))) (node (node (lf 10847144907794660253730) (lf 126458870415456) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12819292335) (lf 1022407286104293408) (lf 12819292335) (lf 12819292335)) (node (lf 6510321755) (lf 6936804515414115024916) (lf 6510321755) (lf 6510321755)) (node (lf 2089087) (lf 8117459212916736180292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10403045515) (lf 3277113) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 113261777895476) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167996995) (lf 1044959922079203408) (lf 5167996995) (lf 5167996995)) (node (lf 123709890961617) (lf 6936723453919357091866) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 8486484171881704013902) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092566125297862) (lf 8117360102938608271372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859787) (lf 8117504229121800667168) (lf 1859787) (lf 1859787))) (node (node (lf 6241345549) (lf 136351522422836) (lf 6241345549) (lf 6241345549)) (node (lf 94905178124558541550665754) (lf 1044959917650018318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976533143) (lf 8117540248023215046670) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 8117414170323392626744) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825541159) (lf 7527082324569524437036) (lf 3825541159) (lf 3825541159)) (node (lf 12685025441) (lf 1022418281489170468) (lf 12685025441) (lf 12685025441)) (node (lf 8389369933) (lf 7969849205141493235732) (lf 8389369933) (lf 8389369933)) (node (lf 8389599329) (lf 8191345275000580702288) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 112161729912970) (lf 3260743) (lf 112161729912970) (lf 112161729912970)) (node (lf 131403384938639) (lf 8486421108292781178934) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 5903624713299868942348) (lf 44535388872717) (lf 44535388872717)) (node (lf 195720318058532) (lf 8191201130125690634266) (lf 195720318058532) (lf 195720318058532))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 123159932829786) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 8117450174931155845132) (lf 123709085556881) (lf 123709085556881)) (node (lf 138554371571884) (lf 8560118002699601379364) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 1022438071625023508) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509769) (lf 6936669407425293664276) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 8560289150480558047288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637815465) (lf 8265105209906579554348) (lf 15637815465) (lf 15637815465)) (node (lf 1613893) (lf 1022438072832983078) (lf 1613893) (lf 1613893)) (node (lf 69825498701903) (lf 7010456384819777716246) (lf 69825498701903) (lf 69825498701903)) (lf 3211535)))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 9297978763947629002798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 963883583378350274) (lf 1022421581634715708) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1144037465621446862) (lf 8117396137233185439766) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 3288473613) (lf 3473751) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 136351925076026) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121509793800333) (lf 6493947545257412608012) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047274537) (lf 7674593220167616217120) (lf 7047274537) (lf 7047274537))) (node (node (lf 14563877015) (lf 112161729380396) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 1022401787203895308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973368901) (lf 6125012664882062114830) (lf 5973368901) (lf 5973368901)) (node (lf 2007219) (lf 7969849215037097885734) (lf 2007219) (lf 2007219))) (node (node (lf 95119098552483) (lf 139651802185806) (lf 95119098552483) (lf 95119098552483)) (node (lf 1135011022429913260) (lf 1022413882771505178) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610379350227) (lf 6936714443421567451156) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072701) (lf 8191345264005464424508) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384601) (lf 3309873) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 8486322028001467220020) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 1022435875822960708) (lf 13490512069) (lf 13490512069)) (node (lf 53332555735073) (lf 6125039693076896153626) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 136353133035596) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609573945547) (lf 7969714092754625363980) (lf 122609573945547) (lf 122609573945547)) (node (lf 909355) (lf 8117414157129253093408) (lf 909355) (lf 909355))) (node (node (lf 119859250946194) (lf 136351119769646) (lf 119859250946194) (lf 119859250946194)) (node (lf 136901614297241) (lf 1022398488803180558) (lf 136901614297241) (lf 136901614297241)) (node (lf 103367511432038939215151174) (lf 7010609502809062080526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 7969840213335401267248) (lf 8121147479) (lf 8121147479))) (node (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 1022420480244023328) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369947) (lf 8191183112428646236180) (lf 8389369947) (lf 8389369947)) (node (lf 8523604031) (lf 8191291225207982391364) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 13624369291) (lf 3391803) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 9371909858729212428340) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107521091) (lf 1022439175968505948) (lf 6107521091) (lf 6107521091)) (node (lf 1013431976714764496) (lf 6936768489915630878746) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 98966248267922) (lf 3539307) (lf 98966248267922) (lf 98966248267922)) (node (lf 6936804533563976614036) (lf 126457662455886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8781650092566125265038) (lf 7969822179145682452492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 8560262115688654241824) (lf 1663147) (lf 1663147))) (node (node (lf 6241394709) (lf 112162400469046) (lf 6241394709) (lf 6241394709)) (node (lf 105016045559979) (lf 1022407285298987028) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061571222) (lf 6051207677487115059220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 7969849224932702535736) (lf 16577781943) (lf 16577781943))) (node (node (lf 7046766629) (lf 7527091331768779194412) (lf 7046766629) (lf 7046766629)) (node (lf 104466222612640) (lf 1022425978070679588) (lf 104466222612640) (lf 104466222612640)) (node (lf 139103322218701) (lf 8117459186528457113620) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162371) (lf 8560289170271767347292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1216014781417381898) (lf 3440973) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 8781442908838841073806) (lf 9371909859828724056118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 6936642381429482881036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13208400242012188368934) (lf 8191210137324945391642) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 117659959230615) (lf 3441021) (lf 117659959230615) (lf 117659959230615)) (node (lf 93696104730988573316399126) (lf 138553095848026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229322190992) (lf 8117504218126684389388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449927727) (lf 8117540260117842952228) (lf 7449927727) (lf 7449927727))) (node (node (lf 15100813457) (lf 138550948364346) (lf 15100813457) (lf 15100813457)) (node (lf 68723570860077) (lf 1022405086409916438) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 8117261028144852451348) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641107641) (lf 7969849227131725791292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959791659) (lf 9298140892434703007788) (lf 3959791659) (lf 3959791659)) (node (lf 112163609419970) (lf 1130506872374657072) (lf 112163609419970) (lf 112163609419970)) (node (lf 69825364418639) (lf 6789122477532624715798) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3260711) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 112161863598126) (lf 103915728511147) (lf 103915728511147)) (node (lf 1035945575865442498) (lf 1022431477239513148) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6510338141) (lf 7969840199041750106134) (lf 6510338141) (lf 6510338141))) (node (node (lf 5436219409) (lf 3293529) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 9372062984415078187066) (lf 3959873587) (lf 3959873587)) (node (lf 8117504253868195217548) (lf 7674539165976971395084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915945) (lf 6936768493214165762080) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12416458905) (lf 1409068) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 1022413881831981068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241853461) (lf 6493974567954688507918) (lf 6241853461) (lf 6241853461)) (node (lf 2056419) (lf 7969930279830390702118) (lf 2056419) (lf 2056419))) (node (node (lf 94569275629730) (lf 136353804124246) (lf 94569275629730) (lf 94569275629730)) (node (lf 69823216705583) (lf 1022424877887946778) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 6789149498030877360148) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050138345532) (lf 7969930293024530235454) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1138699) (lf 3473717) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 7527109350565335220276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 1022431477910601798) (lf 14027399365) (lf 14027399365)) (node (lf 6510288929) (lf 7010483408616565243930) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403094675) (lf 3506533) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782372) (lf 9372081008709192351820) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 114912858267791) (lf 6936714439023520940044) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941731) (lf 7969849211738563002400) (lf 1941731) (lf 1941731))) (node (node (lf 2214813717) (lf 102266661453876) (lf 2214813717) (lf 2214813717)) (node (lf 136901614280873) (lf 1022407284896333838) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748119) (lf 8117423154432903200782) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 8117423173124600873008) (lf 8523800631) (lf 8523800631))) (node (node (lf 819750800968704162) (lf 2031736) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12819341497) (lf 1022431475360464928) (lf 12819341497) (lf 12819341497)) (node (lf 8389369947) (lf 7674692292762348781588) (lf 8389369947) (lf 8389369947)) (node (lf 1148555360443678942) (lf 8191345268403510935620) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 3020038157) (lf 3522875) (lf 3020038157) (lf 3020038157)) (node (lf 131403519221927) (lf 126455917625396) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 5903597691702104670220) (lf 13758980235) (lf 13758980235)) (node (lf 1013431976446263456) (lf 7010591495007622332442) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12080840853) (lf 3391859) (lf 12080840853) (lf 12080840853)) (node (lf 9002857884217955877012) (lf 8265123247394833252438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396576851988690042896) (lf 7969840193544191967244) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893005) (lf 7969741127546529169444) (lf 893005) (lf 893005))) (node (node (lf 4093812749) (lf 1490998) (lf 4093812749) (lf 4093812749)) (node (lf 105015911276699) (lf 1022418280415428628) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 7010438369321756573716) (lf 1777753) (lf 1777753)) (node (lf 8121147497) (lf 8117459206319666413624) (lf 8121147497) (lf 8121147497))) (node (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 1022439172210409508) (lf 4765294659) (lf 4765294659)) (node (lf 138553297944780) (lf 8191291198819703324692) (lf 138553297944780) (lf 138553297944780)) (lf 3383707))) (node (node (node (lf 113811198697611) (lf 3178833) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 7969660049559096819724) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805324288199) (lf 8117504225823265783834) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 126458870415456) (lf 105015777091735) (lf 105015777091735)) (node (lf 712787) (lf 8560262104693537964044) (lf 712787) (lf 712787)) (node (lf 17114718439) (lf 6936768496512700645414) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476967587) (lf 123158993305676) (lf 11476967587) (lf 11476967587)) (node (lf 8389107765) (lf 1022420479572934678) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 6125039689778361270292) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521802424) (lf 7969876248729490063420) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550774955) (lf 138550008840236) (lf 12550774955) (lf 12550774955)) (node (lf 13691846853) (lf 1022435874480783408) (lf 13691846853) (lf 13691846853)) (node (lf 123710025195727) (lf 8117288050842128351254) (lf 123710025195727) (lf 123710025195727)) (lf 3277079))))) (node (node (node (node (node (lf 286731) (lf 3490077) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 7527082325669036064814) (lf 12550758563) (lf 12550758563)) (node (lf 12027736550504451858498) (lf 1022421581366280248) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 122610245099727) (lf 7010510428015306260502) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 113261375774858) (lf 3375445) (lf 113261375774858) (lf 113261375774858)) (node (lf 97318524526761) (lf 112162668904506) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510062301381) (lf 6936651388628737638412) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 8560289133987883630618) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841239) (lf 9298276032309361573990) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586627) (lf 6124985643284297842702) (lf 6107586627) (lf 6107586627)) (node (lf 16040714415) (lf 7674674288259443916838) (lf 16040714415) (lf 16040714415))) (node (node (lf 8338730055520019054755) (lf 139651667968076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 1022435872735952918) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 7231844334202947633172) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 8191246184813662093372) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3522861) (lf 335897) (lf 335897)) (node (lf 103915728511141) (lf 126455514972206) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1022424880303865918) (lf 7047028807) (lf 7047028807)) (node (lf 6510338129) (lf 8117423158830949711894) (lf 6510338129) (lf 6510338129))) (node (node (lf 10805715085) (lf 3473755) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 8265123241897275113548) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 6125039685380314759180) (lf 1695823) (lf 1695823)) (node (lf 1117020816129196200) (lf 7674674284960909033504) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6107127827) (lf 100067235512366) (lf 6107127827) (lf 6107127827)) (node (lf 12416639157) (lf 1022425976460066828) (lf 12416639157) (lf 12416639157)) (node (lf 1531274456344330260) (lf 6936768483318561112078) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 9224480056518695862450) (lf 6936804530807277813808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30239724216359) (lf 136354072559706) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325111) (lf 1130524463084568602) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 7010555462912068419604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054572732) (lf 8191345265104976052286) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10403029131) (lf 3178809) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 9371783757939645825076) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 1022435876628267088) (lf 15638143177) (lf 15638143177)) (node (lf 123710025179345) (lf 8560009910810986151962) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 9150548944137946316878) (lf 103916265447589) (lf 103916265447589)) (node (lf 131406606491847) (lf 8117315066942334484492) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056431) (lf 7969885240535582031904) (lf 2056431) (lf 2056431))) (node (node (lf 4093861909) (lf 123157382692916) (lf 4093861909) (lf 4093861909)) (node (lf 1531963) (lf 1022435872199081998) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 8117459183229922230286) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 8191345257408394657840) (lf 16712130791) (lf 16712130791))) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 12819243169) (lf 1044959918857977888) (lf 12819243169) (lf 12819243169)) (node (lf 8389369933) (lf 7231979442191768993812) (lf 8389369933) (lf 8389369933)) (node (lf 8523849849) (lf 8117540284307098763344) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 94567664820362) (lf 3162439) (lf 94567664820362) (lf 94567664820362)) (node (lf 96218744414351) (lf 102266795671606) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698504331) (lf 7674485122781442850828) (lf 14698504331) (lf 14698504331)) (node (lf 7046996005) (lf 7674692296060883664922) (lf 7046996005) (lf 7046996005))) (node (node (lf 1252047979033067543) (lf 3252619) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638441930791) (lf 136353804124246) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 8117423153333391573004) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980484301) (lf 8560081973902582349860) (lf 16980484301) (lf 16980484301))) (node (node (lf 10478164998020239933460) (lf 113262180548666) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 9224218816401005428890) (lf 1022425976996937748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 6125012668180596998164) (lf 8120901705) (lf 8120901705)) (node (lf 8120901689) (lf 8191327247407931654200) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416524453) (lf 9371864818334892130348) (lf 12416524453) (lf 12416524453)) (node (lf 13624729795) (lf 1022424878693253158) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 8560280123490093989908) (lf 69825498701915) (lf 69825498701915)) (lf 3293449)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 7896026214343152943150) (lf 33538393350181) (lf 33538393350181)) (node (lf 127007486173379) (lf 1022435875017654328) (lf 127007486173379) (lf 127007486173379)) (node (lf 1008928926708973774) (lf 8117360108436166410262) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 3288473615) (lf 3359063) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 117660227125306) (lf 11879702673) (lf 11879702673)) (node (lf 121510062301325) (lf 8191029985643268849676) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870067985174806694) (lf 8117306070738196004896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 1022395190134030348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 7010438366023221690382) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7969840207837843128358) (lf 2056437) (lf 2056437))) (node (node (lf 3020234789) (lf 1687630) (lf 3020234789) (lf 3020234789)) (node (lf 16980091061) (lf 1022405086678351898) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 8117288049742616723476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 8117540273311982485564) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253521) (lf 3211569) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 9372062977818008420398) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1044959920871243838) (lf 5973352521) (lf 5973352521)) (node (lf 6510321753) (lf 8117540252421261557782) (lf 6510321753) (lf 6510321753))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 52232104501263) (lf 7010483400919983849484) (lf 52232104501263) (lf 52232104501263)) (node (lf 893003) (lf 7010609512704666730528) (lf 893003) (lf 893003))) (node (node (lf 120409073868939) (lf 117659421818926) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416639129) (lf 1130524462145044492) (lf 12416639129) (lf 12416639129)) (node (lf 52232775720983) (lf 7674674275065304383502) (lf 52232775720983) (lf 52232775720983)) (node (lf 138555110105268) (lf 7231970450385677025328) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 10847144912192706764834) (lf 1835104) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325175) (lf 1022408385615937568) (lf 17114325175) (lf 17114325175)) (node (lf 68725987057755) (lf 7010591491709087449108) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800671) (lf 8191246189211708604484) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 11476787339) (lf 3309881) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 9298086853637220974644) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107537483) (lf 1022438076188426328) (lf 6107537483) (lf 6107537483)) (node (lf 123709890961569) (lf 7010510430214329516058) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 119860592590926) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191291231262545068174) (lf 8191147079233580695564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859755) (lf 8191291205416773091360) (lf 1859755) (lf 1859755))) (node (node (lf 6241624091) (lf 138550545711156) (lf 6241624091) (lf 6241624091)) (node (lf 94905178124558541550600218) (lf 1022399588717477908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068439) (lf 8191327224318187470862) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 8191201146618365050936) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046766631) (lf 7896017206044386557996) (lf 7046766631) (lf 7046766631)) (node (lf 12416589985) (lf 1022420480512458788) (lf 12416589985) (lf 12416589985)) (node (lf 123709890977997) (lf 8117423157731438084116) (lf 123709890977997) (lf 123709890977997)) (node (lf 1729451534465302624) (lf 8191345279398627213400) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 112161729937549) (lf 3293511) (lf 112161729937549) (lf 112161729937549)) (node (lf 131404458745999) (lf 112162400469046) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132727140365) (lf 6124985642184786214924) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892455) (lf 8560136011600552755226) (lf 1892455) (lf 1892455))) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 9298167939321234718810) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008921229322191048) (lf 8191237151226128269324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1957999) (lf 7010609514903689986084) (lf 1957999) (lf 1957999))) (node (node (lf 6509830169) (lf 126456320278586) (lf 6509830169) (lf 6509830169)) (node (lf 4094124085) (lf 1022439171136667668) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930391) (lf 7010456383720266088468) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 7231979464182001549372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637881001) (lf 117659287601196) (lf 15637881001) (lf 15637881001)) (node (lf 5167947843) (lf 1044959919260631078) (lf 5167947843) (lf 5167947843)) (node (lf 52232909938767) (lf 7969687076654419230742) (lf 52232909938767) (lf 52232909938767)) (lf 3244303)))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 102266258800686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035941177416278210) (lf 855787291548303420) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1144036915530088654) (lf 8560117995003019984918) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5435957261) (lf 3178841) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 6789095450437302304780) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032777) (lf 7969741125347505913888) (lf 8121032777) (lf 8121032777))) (node (node (lf 10805780629) (lf 113261241024556) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 1022405085738827788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973368853) (lf 6936669404126758780942) (lf 5973368853) (lf 5973368853)) (node (lf 2023651) (lf 8117423167627042734118) (lf 2023651) (lf 2023651))) (node (node (lf 99517413499043) (lf 119861129461846) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 1022418280818081818) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 7010501419716539875348) (lf 122610379350219) (lf 122610379350219)) (node (lf 8389501021) (lf 8560289152679581302844) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1646745) (lf 3326257) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 1022438074846249028) (lf 14027399367) (lf 14027399367)) (node (lf 6510321697) (lf 6493974574551758274586) (lf 6510321697) (lf 6510321697))) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 138552156323916) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858300559) (lf 8117288045344570212364) (lf 114912858300559) (lf 114912858300559)) (node (lf 614443) (lf 8191201133424225517600) (lf 614443) (lf 614443))) (node (node (lf 119859250946186) (lf 138550143057966) (lf 119859250946186) (lf 119859250946186)) (node (lf 12416622761) (lf 1022399588314824718) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 7674692289463813898254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 8117414165925346115632) (lf 8121147447) (lf 8121147447))) (node (node (lf 100617059360931) (lf 1884262) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 1022421579755667488) (lf 140200551866543) (lf 140200551866543)) (node (lf 761947) (lf 8560117993903508357140) (lf 761947) (lf 761947)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 119858847760436) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 1044959922884509788) (lf 13893214411) (lf 13893214411)) (node (lf 8302034753247350751392) (lf 7010555466210603302938) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10201768082) (lf 3285391) (lf 10201768082) (lf 10201768082)) (node (lf 9002857885867424759972) (lf 138552290541646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781650092016033906830) (lf 8117396131735627300876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 8191345248612301635616) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4093911053) (lf 117659958689846) (lf 4093911053) (lf 4093911053)) (node (lf 105016045559963) (lf 1022408384810631188) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 6124994653782087483412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 8117423177522647384120) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825606697) (lf 100067101294636) (lf 3825606697) (lf 3825606697)) (node (lf 104466222547104) (lf 1022431475628900388) (lf 104466222547104) (lf 104466222547104)) (node (lf 123160135155916) (lf 8191246162823429537812) (lf 123160135155916) (lf 123160135155916)) (lf 3416479))) (node (node (node (lf 9961593105863934074890) (lf 3457357) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8781505959783715651726) (lf 119858981978166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 7010429357724455305228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13208400242012120989734) (lf 8117450182627737239578) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 117659959222418) (lf 3473789) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322158224) (lf 8191291194421656813580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523735119) (lf 8191345250811324891172) (lf 8523735119) (lf 8523735119))) (node (node (lf 123156108083344) (lf 139650460008506) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107771) (lf 1022407285433204758) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930377) (lf 8191048004439824875540) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 8117423179721670639676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959808043) (lf 9371927868729675431980) (lf 3959808043) (lf 3959808043)) (node (lf 112163609419970) (lf 1022424879364341808) (lf 112163609419970) (lf 112163609419970)) (node (lf 12913153249393756520526) (lf 7010483406417541988374) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162391)))) (node (node (node (node (lf 106663500726410) (lf 3309863) (lf 106663500726410) (lf 106663500726410)) (node (lf 97318390292621) (lf 113261375242286) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 1022435875286089788) (lf 1646665) (lf 1646665)) (node (lf 53332690051105) (lf 8117414151631694954518) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9731956877) (lf 3342681) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 9372080998813587701818) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7969687071156861091852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093896) (lf 7674638256163890004000) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14563942553) (lf 136350985551916) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750364184) (lf 1022418279878557708) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 5973254165) (lf 7674566188674247294990) (lf 5973254165) (lf 5973254165)) (node (lf 2056403) (lf 8191291208715307974694) (lf 2056403) (lf 2056403))) (node (node (lf 98967322140834) (lf 138552827412566) (lf 98967322140834) (lf 98967322140834)) (node (lf 69823216672815) (lf 1022425977399590938) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245001371) (lf 7010510426915794632724) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664395965) (lf 8117504245614475083838) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006739467) (lf 3506485) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 7600896326860307644468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 1022435875957178438) (lf 14564270277) (lf 14564270277)) (node (lf 6510223393) (lf 7674566195271317061658) (lf 6510223393) (lf 6510223393))) (node (node (lf 12013707411) (lf 3539301) (lf 12013707411) (lf 12013707411)) (node (lf 11363464596172608782356) (lf 8043744299713359953998) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131406606508239) (lf 8117306059743079727116) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056429) (lf 8117423164328507850784) (lf 2056429) (lf 2056429))) (node (node (lf 2214813709) (lf 112162266251316) (lf 2214813709) (lf 2214813709)) (node (lf 136901614280857) (lf 1022413881966198798) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610110881991) (lf 7305793436785970806798) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 8117450194722365145136) (lf 7986798679) (lf 7986798679))) (node (node (lf 1035923583082487970) (lf 2064508) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12819341489) (lf 1022435873407041568) (lf 12819341489) (lf 12819341489)) (node (lf 6510321741) (lf 7969840197942238478356) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678910) (lf 8117504250012521594950) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 5167521805) (lf 3162431) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155279) (lf 138550545711156) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198019) (lf 6124958620587021942796) (lf 13893198019) (lf 13893198019)) (node (lf 1013430876934635680) (lf 7969822186842263846938) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9298140915524447191126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632502259728) (lf 8117414146134136815628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 892973) (lf 8560036937906308562980) (lf 892973) (lf 892973))) (node (node (lf 6241296397) (lf 136351656640566) (lf 6241296397) (lf 6241296397)) (node (lf 105015911211163) (lf 1022420479438716948) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288983) (lf 7969669061156398088212) (lf 6510288983) (lf 6510288983)) (node (lf 8121147481) (lf 8191246182614638837816) (lf 8121147481) (lf 8121147481))) (node (node (lf 11879653543) (lf 9150422824656682041388) (lf 11879653543) (lf 11879653543)) (node (lf 5033746499) (lf 1044959919126413348) (lf 5033746499) (lf 5033746499)) (node (lf 138553499295948) (lf 8117540251321749930004) (lf 138553499295948) (lf 138553499295948)) (lf 3178761))) (node (node (node (lf 95667176464522) (lf 3244369) (lf 95667176464522) (lf 95667176464522)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724082829) (lf 8117234002149041668108) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288167) (lf 8117540254620284813338) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 136354475212896) (lf 135802505339063) (lf 135802505339063)) (node (lf 745555) (lf 8191345237617185357836) (lf 745555) (lf 745555)) (node (lf 16040911055) (lf 8117360117232259432486) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 8389107757) (lf 1022421579084578838) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454570648) (lf 6493974571253223391252) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9187586568371679461560) (lf 8117450201319434911804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1022438073504071728) (lf 1630279) (lf 1630279)) (node (lf 140202833862875) (lf 8191075027137100775446) (lf 140202833862875) (lf 140202833862875)) (lf 3293463))))) (node (node (node (node (node (lf 548875) (lf 3522845) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 8486313017503677579310) (lf 12550758539) (lf 12550758539)) (node (lf 12027736550504854519879) (lf 1022424879901212728) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 140202699612375) (lf 7674593214670058078230) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 7896134307331279798330) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 7010438364923710062604) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 6936714450018637217824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825475609) (lf 3244417) (lf 3825475609) (lf 3825475609)) (node (lf 135802505322663) (lf 139654620758136) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602707) (lf 7010429358823966933006) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8117396146029278461990) (lf 679987) (lf 679987))) (node (node (lf 1351717) (lf 117661569302606) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 1022438071759241238) (lf 139100906021045) (lf 139100906021045)) (node (lf 52233044189211) (lf 7305631310497920057364) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 7969930291925018607676) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3408175) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 136351119769646) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1022431477373730878) (lf 5436416069) (lf 5436416069)) (node (lf 53332689952801) (lf 8560145016600784257046) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456909) (lf 3490139) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 119860458373196) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784583) (lf 6493974566855176880140) (lf 52232238784583) (lf 52232238784583)) (node (lf 136355079848104) (lf 7969822190140798730272) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 6107389979) (lf 102266258800686) (lf 6107389979) (lf 6107389979)) (node (lf 101717107974313) (lf 1022431474018287628) (lf 101717107974313) (lf 101717107974313)) (node (lf 1531274456746983444) (lf 7674638246268285353998) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16980582645) (lf 8117396151526836600880) (lf 16980582645) (lf 16980582645))) (node (node (lf 56628540203047) (lf 138553095848026) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325103) (lf 1022439171539320858) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 8117360107336654782484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548160517701820) (lf 8560280146579838173246) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11476770955) (lf 3211577) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 112162266251316) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769540) (lf 1022438075651555408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123710025179297) (lf 6936714446720102334490) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12013756563) (lf 3260777) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 9298122896727891165262) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609439662223) (lf 6936768482219049484300) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 8117459193125526880288) (lf 1958091) (lf 1958091))) (node (node (lf 6241345557) (lf 126455917625396) (lf 6241345557) (lf 6241345557)) (node (lf 34638710399003) (lf 1022438071222370318) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415255) (lf 7969930266636251168782) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 7010609525898806263864) (lf 16712130775) (lf 16712130775))) (node (node (lf 2751782949) (lf 7527055302971760164908) (lf 2751782949) (lf 2751782949)) (node (lf 12685090993) (lf 1022408385884373028) (lf 12685090993) (lf 12685090993)) (node (lf 761933) (lf 7305766418486741418004) (lf 761933) (lf 761933)) (node (lf 8523849825) (lf 8191327260602071187536) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 112159850864778) (lf 3211591) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015105904783) (lf 9150422830154240180278) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 8117206980551277395980) (lf 1679437) (lf 1679437)) (node (lf 195720318353476) (lf 7969840201240773361690) (lf 195720318353476) (lf 195720318353476))) (node (node (lf 1252047979033059346) (lf 3449251) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638441930775) (lf 138552827412566) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085573265) (lf 8191210129628363997196) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484269) (lf 7010591500505180471332) (lf 16980484269) (lf 16980484269))) (node (node (lf 10478164998020239933452) (lf 117660227125306) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 9224227823600260169882) (lf 1022431474555158548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769369) (lf 6493947549655459119124) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 8560262128882793775160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15637749925) (lf 7896134299634698403884) (lf 15637749925) (lf 15637749925)) (node (lf 14161600707) (lf 1022431475763118118) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 8560289130689348747284) (lf 53332690001999) (lf 53332690001999)) (lf 3326217)))) (node (node (node (node (lf 1161964990027153418) (lf 3178789) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 26941055082509) (lf 8264961095818015064110) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044291) (lf 1022438074040942648) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144037465621479638) (lf 6936804516513626652694) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 5435957263) (lf 3408215) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 119859250413626) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323533) (lf 5903651734897633214476) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 6789149504627947126816) (lf 1908841) (lf 1908841))) (node (node (lf 10805780631) (lf 100067101294636) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 1022398488668962828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 8117243010447808053262) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8117414160427787976742) (lf 2007267) (lf 2007267))) (node (node (lf 3557138469) (lf 136353267253326) (lf 3557138469) (lf 3557138469)) (node (lf 16980091053) (lf 1022407285701640218) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 8191075026037589147668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 8191327249606954909756) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384593) (lf 3244337) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 6863008549512073887796) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1022425980218163268) (lf 7047094345) (lf 7047094345)) (node (lf 53332555800609) (lf 8560262110191096102934) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 14027202705) (lf 3342687) (lf 14027202705) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 9298167931624653324364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644899552838074382) (lf 7305631306099873546252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 892971) (lf 7674692299359418548256) (lf 892971) (lf 892971))) (node (node (lf 102264984453258) (lf 123156980039726) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622839) (lf 1022439170599796748) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 8117396132835138928654) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7305757426680649449520) (lf 8523817079) (lf 8523817079))) (node (node (lf 10847144912193109426215) (lf 136354475212896) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 17114325167) (lf 1022413883174158368) (lf 17114325167) (lf 17114325167)) (node (lf 6510321755) (lf 7969822183543728963604) (lf 6510321755) (lf 6510321755)) (node (lf 8523800639) (lf 7969930296323065118788) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 13624270987) (lf 3326265) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5167996939) (lf 1022439175700070488) (lf 5167996939) (lf 5167996939)) (node (lf 123709890896033) (lf 7969741122048971030554) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 204821) (lf 3457387) (lf 204821) (lf 204821)) (node (lf 103915996881045) (lf 9150566958536455831630) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781587041621250719886) (lf 6936804511016068513804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 8117540257918819696672) (lf 2056395) (lf 2056395))) (node (node (lf 2214764557) (lf 139650057355316) (lf 2214764557) (lf 2214764557)) (node (lf 94905178115550791936065562) (lf 1022401787740766228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 8191345238716696985614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783927) (lf 8560136028093227171896) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 855787295642878112) (lf 1022421580024102948) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 139103322218715) (lf 8191210134026410508308) (lf 139103322218715) (lf 139103322218715)) (node (lf 211114689265760) (lf 8560280160873489334360) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 117659958689846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132458639373) (lf 6493920523659648335884) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 7969849208440028119066) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 100065759912082) (lf 3391869) (lf 100065759912082) (lf 100065759912082)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 8117459182130410602508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735143) (lf 8191201135623248773156) (lf 8523735143) (lf 8523735143))) (node (node (lf 1297089471455625232) (lf 1523770) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 1044959918052671508) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509721) (lf 7674539170375017906196) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238745) (lf 7305766440476973973564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 1022418282294476848) (lf 565315) (lf 565315)) (node (lf 69825364451415) (lf 8117261029244364079126) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 9150422825756193669166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 1022424880169648188) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843297) (lf 7010609507207108591638) (lf 1843297) (lf 1843297))) (node (node (lf 3288604689) (lf 3227993) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 6936669403027247153164) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757367775272) (lf 8117315077937450762272) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12416393365) (lf 119858310889516) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1022407284762116108) (lf 1515577) (lf 1515577)) (node (lf 6241804357) (lf 7010456380421731205134) (lf 6241804357) (lf 6241804357)) (node (lf 2023635) (lf 8560145025396877279270) (lf 2023635) (lf 2023635))) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 1022420479841370138) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 7969732111551181389844) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389500989) (lf 8191237178713918963774) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1646761) (lf 3375413) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 9150404814656219037748) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 1022439174357893188) (lf 14564270279) (lf 14564270279)) (node (lf 6510288977) (lf 6789122479731647971354) (lf 6510288977) (lf 6510288977))) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609573945543) (lf 8191075021639542636556) (lf 122609573945543) (lf 122609573945543)) (node (lf 13355992209000642461738) (lf 8560136014899087638560) (lf 13355992209000642461738) (lf 13355992209000642461738))) (node (node (lf 981886983751221386) (lf 139649654702126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 1022401787338113038) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 8117414147233648443406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 8191201142220318539824) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833775) (lf 1022424878290599968) (lf 140200551833775) (lf 140200551833775)) (node (lf 68725718605901) (lf 7010609506107596963860) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310257855) (lf 8117540277710028996676) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 9371927873127721943092) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980291) (lf 1044959923018727518) (lf 13758980291) (lf 13758980291)) (node (lf 1013431976714764448) (lf 8117360110635189665818) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 98966248267922) (lf 3482023) (lf 98966248267922) (lf 98966248267922)) (node (lf 9002857885867424759956) (lf 139651802185806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412365) (lf 8191183108030599725068) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 8560280130087163756576) (lf 1941613) (lf 1941613))) (node (node (lf 6241394701) (lf 119858981978166) (lf 6241394701) (lf 6241394701)) (node (lf 103916399648923) (lf 747678910258659348) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061472918) (lf 6789077440436839301140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957162926262) (lf 8560145035292481929272) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7046832169) (lf 7527109346167288709164) (lf 7046832169) (lf 7046832169)) (node (lf 104465954111648) (lf 1022435873675477028) (lf 104465954111648) (lf 104465954111648)) (node (lf 138553499295962) (lf 7969930269934786052116) (lf 138553499295962) (lf 138553499295962)) (lf 3449251))) (node (node (node (lf 1216014783430656015) (lf 3490125) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 123157516910646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 7305577262904345001996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777095) (lf 8117459189826991996954) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 9298276025712291807322) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 8117540246923703418892) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735087) (lf 8560289139485441769508) (lf 8523735087) (lf 8523735087))) (node (node (lf 2617548835) (lf 113263388508236) (lf 2617548835) (lf 2617548835)) (node (lf 4094074925) (lf 1022413882503069718) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930329) (lf 8559982885914686996500) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 8191210156016643063868) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 13423386818) (lf 1022425978875985968) (lf 13423386818) (lf 13423386818)) (node (lf 12913288357932668993614) (lf 7674566193072293806102) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3211543)))) (node (node (node (node (lf 204817) (lf 3375405) (lf 204817) (lf 204817)) (node (lf 103915460059301) (lf 117659421818926) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1022438074309378108) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 8191201127926667378710) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10805715087) (lf 3359067) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 8265069198701746569292) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898132620) (lf 8117261023746805940236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080093864) (lf 8117360113933724549152) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14564139161) (lf 138550008840236) (lf 14564139161) (lf 14564139161)) (node (lf 94300641405253634983526424) (lf 1022420478901846028) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241689621) (lf 8117288046444081840142) (lf 6241689621) (lf 6241689621)) (node (lf 1859795) (lf 8117540261217354580006) (lf 1859795) (lf 1859795))) (node (node (lf 98967590576290) (lf 139652339056726) (lf 98967590576290) (lf 98967590576290)) (node (lf 1432179320012849198) (lf 1022431474957811738) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9224371956933029675210) (lf 8117315071340380995604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 8117540274411494113342) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1812045835) (lf 3522869) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 8264979113515059462196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 1022438074980466758) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212121) (lf 7969714100451206758426) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (node (lf 11363464594523139899412) (lf 8265105228598277226574) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122609573945487) (lf 6936723446222775697420) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 7674728328156437577760) (lf 1941707) (lf 1941707))) (node (node (lf 4093911067) (lf 113261777895476) (lf 4093911067) (lf 4093911067)) (node (lf 16711622825) (lf 1022424877082640398) (lf 16711622825) (lf 16711622825)) (node (lf 135804653084887) (lf 7674728318260832927758) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 7969930285327948841008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035927981128999074) (lf 2080894) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12819341473) (lf 1022438072430329888) (lf 12819341473) (lf 12819341473)) (node (lf 8389402717) (lf 8117414150532183326740) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443547838) (lf 8117540278809540624454) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 5167751181) (lf 3309887) (lf 5167751181) (lf 5167751181)) (node (lf 131404458762415) (lf 139650057355316) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698537163) (lf 6493893502061884063756) (lf 14698537163) (lf 14698537163)) (node (lf 1892579) (lf 8117396139432208695322) (lf 1892579) (lf 1892579))) (node (node (lf 1252030384833749010) (lf 3473779) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 8191201122429109239820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389501005) (lf 6789194542823244169252) (lf 8389501005) (lf 8389501005))) (node (node (lf 6241624085) (lf 138550679928886) (lf 6241624085) (lf 6241624085)) (node (lf 9224227824150620029098) (lf 1022421578950361108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901719) (lf 8117243013746342936596) (lf 8120901719) (lf 8120901719)) (node (lf 66528440164409) (lf 7969930289725995352120) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12416524455) (lf 8043699245025388494892) (lf 12416524455) (lf 12416524455)) (node (lf 5570617411) (lf 1022413883576811558) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 8191327227616722354196) (lf 1826911) (lf 1826911)) (lf 3211529))) (node (node (node (lf 113259362508938) (lf 3260753) (lf 113259362508938) (lf 113259362508938)) (node (lf 11215841098488869093392) (lf 9298276005921082507318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793849541) (lf 8191020978444014092300) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608413863) (lf 8560262112390119358490) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (node (lf 680003) (lf 8560280119092047478796) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 8560081975002093977638) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476983971) (lf 1671244) (lf 11476983971) (lf 11476983971)) (node (lf 12685107381) (lf 1022424877619511318) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962432152) (lf 6789122476433113088020) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531562716496056) (lf 8191237177614407335996) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745452195) (lf 9298276000423524368428) (lf 11745452195) (lf 11745452195)) (node (lf 56630687948871) (lf 1022439173015715888) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025162959) (lf 6789140491931134230550) (lf 123710025162959) (lf 123710025162959)) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 98967723868206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486189767) (lf 1022425979412856888) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699612367) (lf 8117315072439892623382) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1140973581) (lf 3473749) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 113262180548666) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724033677) (lf 7969669056758351577100) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 7231862355198526914592) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5972959257) (lf 3309953) (lf 5972959257) (lf 5972959257)) (node (lf 135802505322647) (lf 139654889193596) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 8117234003248553295886) (lf 14430134467) (lf 14430134467)) (node (lf 1666398940255895602) (lf 8560118003799113007142) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 3020202019) (lf 119860592590926) (lf 3020202019) (lf 3020202019)) (node (lf 139100906021037) (lf 1022439171270885398) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608357357961290) (lf 7674566191972782178324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 8117504244514963456060) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3457327) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 1022435875420307518) (lf 5973286981) (lf 5973286981)) (node (lf 6510338081) (lf 7969930271034297679894) (lf 6510338081) (lf 6510338081))) (node (node (lf 14026940557) (lf 3539291) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 9150566957436944203852) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 6789122472035066576908) (lf 44535523106831) (lf 44535523106831)) (node (lf 909421) (lf 8117396142730743578656) (lf 909421) (lf 909421))) (node (node (lf 10404369013426299748362) (lf 112161863598126) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 136901614297269) (lf 1022435872064864268) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 8117360104038119899150) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 8560118009296671146032) (lf 16712114357) (lf 16712114357))) (node (node (lf 10846928735012546469922) (lf 139652607492186) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 17114325179) (lf 1044959918455324698) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 8191147083631627206676) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 7674737355146901635140) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13624254603) (lf 3227961) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 9371864822732938641460) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1022439175163199568) (lf 5302231115) (lf 5302231115)) (node (lf 123710025113761) (lf 8117306067439661121562) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 8265123242996786741326) (lf 101716973625493) (lf 101716973625493)) (node (lf 131406606491791) (lf 7010555458514021908492) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958059) (lf 7969930276531855818784) (lf 1958059) (lf 1958059))) (node (node (lf 4093861901) (lf 1474612) (lf 4093861901) (lf 4093861901)) (node (lf 94905178124558541550665770) (lf 1022439170734014478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 8117504219226196017166) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 7969840217733447778360) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288670247) (lf 95669054717996) (lf 3288670247) (lf 3288670247)) (node (lf 12685090977) (lf 1022413883442593828) (lf 12685090977) (lf 12685090977)) (node (lf 1024093) (lf 7674701299961603538964) (lf 1024093) (lf 1024093)) (node (lf 8523817057) (lf 8560262142076933308496) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 918828891648401546) (lf 3227975) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015105872015) (lf 8265060179407863906358) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140421) (lf 5682263784414951669772) (lf 51132727140421) (lf 51132727140421)) (node (lf 195720318353444) (lf 8117414153830718210074) (lf 195720318353444) (lf 195720318353444))) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (node (lf 65425170178103) (lf 139652339056726) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556937) (lf 7674728317161321299980) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 8117396144929766834212) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478164998019837231116) (lf 119859250413626) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1548349) (lf 1022435872601735188) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 6789095454835348815892) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456473) (lf 8191345261806441168952) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416589993) (lf 8043744281021662281772) (lf 12416589993) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 1022435873809694758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701911) (lf 5903651740395191353366) (lf 69825498701911) (lf 69825498701911)) (lf 3162383)))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 9150404811357684154414) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023109831) (lf 1044959920468590648) (lf 127008023109831) (lf 127008023109831)) (node (lf 1144037465621479630) (lf 7674674279463350894614) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 2214731789) (lf 3424599) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 123157785346106) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 6125012663782550487052) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121032807) (lf 7010510433512864399392) (lf 8121032807) (lf 8121032807))) (node (node (lf 12416393367) (lf 102266124582956) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 1022399588180606988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 981902380672499858) (lf 5903651735997144842254) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 7674701309857208188966) (lf 2007251) (lf 2007251))) (node (node (lf 10773132750418941878306) (lf 138552290541646) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139100905971885) (lf 1022408385213284378) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825607806998102042) (lf 8560009907512451268628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 8560262131081817030716) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646737) (lf 3260721) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 7527091336166825705524) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 1022431477776384068) (lf 7047159881) (lf 7047159881)) (node (lf 6510321745) (lf 8191345243114743496726) (lf 6510321745) (lf 6510321745))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 126457528238156) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 7674566187574735667212) (lf 114912858300615) (lf 114912858300615)) (node (lf 909387) (lf 7969840204539308245024) (lf 909387) (lf 909387))) (node (node (lf 119857170497674) (lf 1425454) (lf 119857170497674) (lf 119857170497674)) (node (lf 136901614297257) (lf 1044959917515800588) (lf 136901614297257) (lf 136901614297257)) (node (lf 52232641372183) (lf 8191183109130111352846) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7674692308155511570480) (lf 8121147495) (lf 8121147495))) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309487) (lf 1022418281220735008) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 8117396136133673811988) (lf 6241869901) (lf 6241869901)) (node (lf 8523735103) (lf 8117504248913009967172) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11476885643) (lf 3359035) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 9298122882434240004148) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107553867) (lf 1044959922616074328) (lf 6107553867) (lf 6107553867)) (node (lf 123709622460577) (lf 8117315074638915878938) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 434197) (lf 3506539) (lf 434197) (lf 434197)) (node (lf 134702322458773) (lf 9298140911126400680014) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092566125297806) (lf 7010591487311040937996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056363) (lf 8191327234213792120864) (lf 2056363) (lf 2056363))) (node (node (lf 4093911061) (lf 102266795671606) (lf 4093911061) (lf 4093911061)) (node (lf 94905178124557991190806554) (lf 1022405086275698708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 5903633724897170210836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7674701319752812838968) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825541157) (lf 6863008545114027376684) (lf 3825541157) (lf 3825541157)) (node (lf 104466222612656) (lf 1022424878559035428) (lf 104466222612656) (lf 104466222612656)) (node (lf 139103053766861) (lf 8117450179329202356244) (lf 139103053766861) (lf 139103053766861)) (node (lf 211114555015264) (lf 8560289168072744091736) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1215997189231337482) (lf 3375437) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 8781505959783715651750) (lf 9150548930943806783542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 6789068428839538032652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012188368966) (lf 8117423161029972967450) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 117657945956498) (lf 3416479) (lf 117657945956498) (lf 117657945956498)) (node (lf 93696104730989123407855654) (lf 9298194960918998990938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 7969930265536739541004) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927759) (lf 8117423166527531106340) (lf 7449927759) (lf 7449927759))) (node (node (lf 15100813465) (lf 136351925076026) (lf 15100813465) (lf 15100813465)) (node (lf 4094124077) (lf 1022401787874983958) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 7969687075554907602964) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238713) (lf 7674701321951836094524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154485291) (lf 119858310889516) (lf 3154485291) (lf 3154485291)) (node (lf 630853) (lf 1022420481317765168) (lf 630853) (lf 630853)) (node (lf 69825364451407) (lf 6125039690877872898070) (lf 69825364451407) (lf 69825364451407)) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 9297996778346138517550) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575865450695) (lf 1022425979681292348) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 53332690051153) (lf 7305757412386998288406) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5436088337) (lf 3277145) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9298276008120105762874) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132676) (lf 7010456379322219577356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 8191102054232423186464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14563877013) (lf 123156845821996) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 1022408384273760268) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241853509) (lf 8117261024846317568014) (lf 6241853509) (lf 6241853509)) (node (lf 2023603) (lf 7969876236634862157862) (lf 2023603) (lf 2023603))) (node (node (lf 810742502202319010) (lf 1753174) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216705591) (lf 1022421579353014298) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733439131) (lf 8117306064141126238228) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389369917) (lf 8117459209618201296958) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 109962438312080) (lf 3424565) (lf 109962438312080) (lf 109962438312080)) (node (lf 6936768500368374268044) (lf 9297978767246163886132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 1044959921273897028) (lf 15638012103) (lf 15638012103)) (node (lf 53332287299617) (lf 6936696432321592819738) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 9298276018015710412876) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967751) (lf 8560009903114404757516) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958125) (lf 7674701306558673305632) (lf 1958125) (lf 1958125))) (node (node (lf 981886983751221386) (lf 100067638165556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622837) (lf 1022405085873045518) (lf 16711622837) (lf 16711622837)) (node (lf 122610110882003) (lf 8191201123528620867598) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 8560136023695180660784) (lf 8523800663) (lf 8523800663))) (node (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019321196298414) (lf 1022425977802244128) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869901) (lf 7231970434992514236436) (lf 6241869901) (lf 6241869901)) (node (lf 140203773386943) (lf 8560262135479863541828) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 5167489035) (lf 3506491) (lf 5167489035) (lf 5167489035)) (node (lf 97318524477583) (lf 123157382692916) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698520779) (lf 5460875833932270125068) (lf 14698520779) (lf 14698520779)) (node (lf 1013431976714698912) (lf 6936804518712649908250) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 12080816274) (lf 3359091) (lf 12080816274) (lf 12080816274)) (node (lf 9002839869819446395028) (lf 9298276019115222040654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553310987325458780586000) (lf 7010609501709550452748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024109) (lf 6936723459416915230756) (lf 1024109) (lf 1024109))) (node (node (lf 6241624097) (lf 123157516910646) (lf 6241624097) (lf 6241624097)) (node (lf 103916399583387) (lf 1022413882368851988) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798001593970114710) (lf 6936651393026784149524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7674737348549831868472) (lf 2039929) (lf 2039929))) (node (node (lf 7046897705) (lf 8264979109117012951084) (lf 7046897705) (lf 7046897705)) (node (lf 103366442483872) (lf 1022438072698765348) (lf 103366442483872) (lf 103366442483872)) (node (lf 1135030266232520908) (lf 8117504222524730900500) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3514795))) (node (node (node (lf 96216999387275) (lf 3408207) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 9150620988537844842550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 7674512144379207122956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407277777063) (lf 7969930273233320935450) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 9372081016405773746266) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 8191327223218675843084) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119))) (node (node (lf 11208532131) (lf 117661435084876) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 1022418280549646358) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867454570696) (lf 6051252713483388846100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933496) (lf 8560145037491505184828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11611234467) (lf 126455380754476) (lf 11611234467) (lf 11611234467)) (node (lf 13691822274) (lf 1022431476434206768) (lf 13691822274) (lf 13691822274)) (node (lf 123710025195735) (lf 7969714098252183502870) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)))) (node (node (node (node (lf 335889) (lf 3440941) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 119858445107246) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1022439173821022268) (lf 5436416071) (lf 5436416071)) (node (lf 6510338137) (lf 7674701301061115166742) (lf 6510338137) (lf 6510338137))) (node (node (lf 11879456911) (lf 3391835) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 113263388508236) (lf 12148170915) (lf 12148170915)) (node (lf 8707854107422429315212) (lf 8191048000041778364428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108541313192) (lf 6936804522011184791584) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7969822190145161576596) (lf 139649520484396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289750265880) (lf 1022421578413490188) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1531274456747098180) (lf 6936723447322287325198) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1859763) (lf 8560262118987189125158) (lf 1859763) (lf 1859763))) (node (node (lf 98967590600869) (lf 123159932829786) (lf 98967590600869) (lf 98967590600869)) (node (lf 1432213954964701238) (lf 1022435873004388378) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9224371956933029675162) (lf 8191102047635353419796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 8191327250706466537534) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1812062219) (lf 3408183) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 102266661453876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 1022439174492110918) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212113) (lf 8117288053041151606810) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 8486466157483194499150) (lf 103916265447603) (lf 103916265447603)) (node (lf 131405666967695) (lf 7010510422517748121612) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941675) (lf 7969876233336327274528) (lf 1941675) (lf 1941675))) (node (node (lf 6241394715) (lf 117659824472116) (lf 6241394715) (lf 6241394715)) (node (lf 16711622809) (lf 1022425976594284558) (lf 16711622809) (lf 16711622809)) (node (lf 122610110881943) (lf 8117450176030667472910) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 8117504237917893689392) (lf 7986667575) (lf 7986667575))) (node (node (lf 1035927981531660455) (lf 138555109113976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819308721) (lf 1130524463487221792) (lf 12819308721) (lf 12819308721)) (node (lf 794717) (lf 8191201126827155750932) (lf 794717) (lf 794717)) (node (lf 1148555359906676926) (lf 8191327255104513048646) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 9372062981116543303732) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893197963) (lf 6936615359831718608908) (lf 13893197963) (lf 13893197963)) (node (lf 1859779) (lf 7010609509406131847194) (lf 1859779) (lf 1859779))) (node (node (lf 1252047977019793426) (lf 3506547) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 34638441930803) (lf 9150621006130030886998) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858317001) (lf 8560136003903971360780) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389500973) (lf 6936768495413189017636) (lf 8389500973) (lf 8389500973))) (node (node (lf 6241624077) (lf 139650191573046) (lf 6241624077) (lf 6241624077)) (node (lf 9224227824150620029082) (lf 1130507970007253012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769431) (lf 8191029990041315360788) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 8117504242315940200504) (lf 8121032793) (lf 8121032793))) (node (node (lf 15637749927) (lf 8486421102795223040044) (lf 15637749927) (lf 15637749927)) (node (lf 13356277955) (lf 1022418281623388198) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 8560262109091584475156) (lf 53332690034775) (lf 53332690034775)) (lf 3227913))) (node (node (node (lf 927837190414786698) (lf 3293521) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1369121227842846736) (lf 9372062982216054931510) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 112713566560397) (lf 8559955859918876213260) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 8191345245313766752282) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 679955) (lf 8560289126291302236172) (lf 679955) (lf 679955)) (node (lf 17114718415) (lf 6936804525309719674918) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 12685107373) (lf 1022425977131155478) (lf 12685107373) (lf 12685107373)) (node (lf 9150593986187843141784) (lf 6936696429023057936404) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121530463204868280) (lf 7969885255928744820796) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12550791339) (lf 9372062976718496792620) (lf 12550791339) (lf 12550791339)) (node (lf 12027664488512367419458) (lf 1044959919931719728) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 140202833862871) (lf 6936714444521079078934) (lf 140202833862871) (lf 140202833862871)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p36656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35e60f98fe2994738c465181411af1086610c86d2a26314042f68588a25f3ddc3318f6aa25b44ac65481411c6d44ae09c814d192944a65ae8b1f029a2eca893c78703e60e541a351258c9e05ca891c2b9116f22dc46a8838903f22d4472881ea243209c42a5011a0221c1a88fc5fd0cb144760e28beaa2370cb41d1830aa2331d142b58774a22f0cb43a38776a22b0a8c185511391aa22da337c6ed0cdd1f7e47187df0051444626d90efa1de00a2887c8b511ca23c2886c2550375442e44987f391ce1fca884c575006d441e46188a291b323bc46c8706a1fb43f43fb4aa38b862a8a882c0b301bd440e8818aad8b5216bc556510395d616ec554510184fe0c7c87fc84710592106472884091b7239446d8706912b238c44a47e791ce1f9a87ec8e3101143a687e90e915b543f62f685f1159d43ee39a86ed0aa615442ee83fb0f66428c33748918e7614c4448866ea1f3046c0548036a1ef10fc3ba50f5815600da879c8830a4143be87787dea1e3137444a90ef91c621ea876c0a1006d240e08e8036914b1e343c7813082671cdc2f685010b122294457885712060d2c35887b2826304c409950eb8ad61542098c00f026143a62f78ac4a1cf07c41b8834aa1cb0c4c18590e3817e438608780eea1bf07340c750dda196168c369850d0a1607ec0fb801aa14f0aac15490a6a1631e2c38090b090b3216443088a6a1b71e2c3a486f90f7542f685e87ba911f239444750d9815a00da382c787024a16dc38250d790c2216286ac4410d49434e14282729187235446150918f0e0e5c84850d1a01a23aa863c78f218d433e85086d2a19b027c03e50cb8d921c742d150c987fa19ba863c35d0e221e82862c78f05460e8c1b250938546424a861c453092d430621e80369faf1e3c7ea83631fae0aa4856c2ab215940063c787a30f4a1c4480047e18fc200a27eac78f0da2080c1028fd4908f238c423484b9156212a85fc5010a65207633e86a08fb31f6440e50bd8e2e0d72466c8cd0d6942ee2e687a30e1e1672854c78f0e420aa415590a90b4923b63c7859f0e420d923e9c7d311d942e63c781ff074a0d82805d0a70da5227647d889c8af71e3c095846320161e3c102812b06c515de017803302e503ce05f80f28aab15dc019857a8a9f155438a854ea16f117c22d801aa16b1d2c3dc50b399ca05647ba50b187661eea1dac3b50f7542be32e8661037523260b7832b07a1209635a824d119223bc41247d78fae229244fc8ef113d42b623190a8a157014409490a988c2006a853c45908aa006a278c4f1113d429600b812ea147230447f50a18cbe198400d487391aa21ca7f9c5d11fe5427e3739052a13b13ec2d78586a13707fc13948c191ca230284cc1f30499425e1fe86729123230c46a8890a12b1ad445188d51199424e36386c307460d72848c299068d423e0f98299069d423608880eca11713e42985089913a23ec475482791aa209a843c0830102003c01580eea10b06e437e81bca10706e437e9032a1031d1c196877aa0ff0c7c01488490fc3234c3f0507d854e1c8c061830ca0f70f7c20950798cee41de12c81ba85b707640bb819a85a30b4438882daa0eb076c12a81b8a0e708a403150718a0a167a837c0bd01761c8a836c29d06b941ae076875301dd41a614d830c81a30a6c15380d0a0cf1c9c06c469d8ea21a72832c433096e13ba831c7170e421532830c63509b5417e08a80368cff197433f86d2a0bb05dc0cc505b83ea07dc0dd43f38cbe0fca82cc1db03b208e282bc17d040d41562188433092d414e3c781f90da5413e08e8443209d414637d84530da5413e0ee8036a09b02e4068504b83a60c62824c12d025e0d6c2cd86d2a08f02e4822c11501a1410e00c8414a08310cc25a84f2a07f10dc01b503d845e018a81dc0b9058e034281cc06300ca1b9c11c503786a604b2407c8e9101d40ce0ec9032a06b0f041e583c71e5140ce0bb81bca0630954817c1db037d40b6002802907fe1f6c431c8e710c540ae3c58741204940a62738036a04f1e042c5889d0fb223ac3cc50258e020eb43dd44738f0e112c09284730fb2213c44e8705869a1c142c64473900221bc2398164a04707e411f823906c64086021901f814a019280ec18d06ea1f5219fc33d067e00da80dc441006d40663c1873709f2405e8098799202b23ac46bc7d911ae1c1a809c6ad0e0e0d1c808c8db11ca214a7f5c0b701ad3f963c685f91fd51f562e283ef00ba19a445a87d5103e21c47f286b308e9403e0158578919f21d435a87d7119d3f7e282878d1fbe16942308412a01b23ec42744f18fa623f2275c4eb005e13c2805c7210b493f4e7e985a4a013102400d50079ed6335c2348f6ea00b1e3c0fc837f06c13f963708fe4a0071b941c6823ca0031afc1ae44738c7611ca7ffc29d05b13ff644e84fb07de1f64441851e9ff71fdc47187ea9ff31d4c3914ff78f1a115c2d14ff58f121b8c22b87a70e1e168a7f9c6e30f493fc619b82d49fdf10ec3ba4fed8f1a14143018feb88ba16727f4c78d0a0a180c22e85a49fcf23f4428c8ef10a13f9602e82149fc70a5c1a34fe18fce239c43c4fdf88ba14142d24fdd85320d327edc78509f616c42c34fd987be10c41fa48f991f623e27ebc5a30e420d8a7eac5a31fa7142c286801a8d3b197437e81b70d151a6e34d80350d39) (ReplayFast.packedGroup 6 0x3c22867c12b02520d6c8675219863243fe87f8280a42f00ac27a5215853a0b52909c353026108c611886d2a423043407645138a26236a907c297069948360f8834aa4171c0c369520983f20d72903c29d0e4543be87784d8a40b012c041520383f247fa900c04500c5460622b9180a3ff0df483651fd8e921be43dc51fb874a47028fcc86110f5222e88986648a630fbc36c84f90a3e221c441911311161994298868d07f61a0a8fbc17b032d47d606783790a461e6444488f4a3e70f7c20851f18db2156c27c85bb07de147c2378873110d47be280855d22e146962e891a4a3db15cc34b877480ef080403b8272a3d7077c0dc51e982fe06e2835c0bf20d5161e44f8586a3cf0de43cc51e5886a10dc3ba51e38fa622328f0c7d711a145c61f79170a3bf012403d51dd8e4a45e48edc4430ef1476605f91d7821e03b28eac0170825474e535901d13a547461dc87a0a39f05c419f51cd83d61a7a8e5c1eb0d454726139827503fa06f28e3c531111e22828e2c6ab0f31470e41887e2a38307fc1ae51bf802204b289dc18d227546f602480829da33a4c3368ed0a3771f8c418827ea3731a3c87dc6d921f53da63b1875f1ed13f3e7e78f62a2e316bc8b888d2a36f174432b51b591fa227c46951b3a1121e628d8c6df0f31396e72d87611cf946be39382d4a35b03848d5c7f30fb546a60188571234f1a7c3be51a58dc61e7a8d1c04921994686024807ca33f1af43cf519d8e821ee28cdc28b051200da8ccc7012169465e1d691958e021efa8c9c6650a3e222445c51918dc6173c3cf518f8e9640928c5c1f32315463622e85cd0b39462e1b9879921a20d2a8c4c0a10101461e37187a0a30b1bfc85a4fcf8ec23f3a8c1c6e30f4936560c68d94a303172c2ce517f8dfe18043dc517d83a641fa8bdc1e1033d45e63928776a2ef13ec8bac44f0b0d45ce147828d006d45c628f916f910a22828a8c4132293005c0765145817e03b289ec7e310620a02898c54f0a9a1424076512b8bee14142ce511b83d21a7a87dc3ef0cc9439e36b8798a1bb02a40b950c983d21a8a85ec74121771bfc3dc509d813e0202265c6c50995423e1ef8414a0c300343ed48d38896234a81dc78321f511ce2db8472a06f1e3486e50238f1e408a80bc781202d404e15391448e0b112c38241338f0e04ca7e9c78d1fa51aa635490129fbb1cec8644d798f1a42ea484c78b2179241e21590608fab1b843ea48fb8e8a4542477c71522790ed63c583b491d305448a448e7829e44aa472c7871af1238e151911a91c31e0c89848df8f0e439a46ac395211d234e3c2909c919b045481d48c5808640da1a5c787069522f63c38fdc916723bc45948af91f622f2445c8fb1115206646988189023234c408487d91a62312417c8d3105d1fb646987ec90d3234c43e486791a621a240bc8e3102d1fde47187f690c3238c433483d90c220f2411c861104520164308804911322bc4444875915e21d2401c8af100522d646a88cc906f239441b488591ca2212456c8e51169217e42f88ac9137217c44d488190be2202463c85f121121b642f886c915722ac463485d91562172418c8ab1061206e455881a91bb22ac48347ff91d21ffa006c8e70019216e473885a9027239c409470791c21c1a468c8df0e0d232e46e87068d6b234435a47e591961ad2014c7e500511f8e3f180288fbb1f7401447db8fb600a28b6c3ef0db211d402a823f030a19a21a3c787068d0d3e3c3834e86931e1c1a4434d8f0e0d323ccc7810f311ece3c187b28b171e142c5458f8f0a163a2c3c7850b0d16263c285888b1b1e142c6501d8dc2407285ac78b216941e60ed9078a10707648415073814a41ca7f9c7891fe541c63c69070a0db1e3c83650cb83b24172812c78b20491ef63c587bc8f771e2c3dd47bf8f161efa3dcc78b0f711f063c587c08b431e342d0459f8f1a167a1b2c78f06c916963c685a48b3b1e342ce45a38f1a168a7fac5cf1fe91e8e3c487a2830719840c143e78cbe0f9a345c65d0d151a2632e86888d0f197434346858cba1a12341c65d0d050d763c7835c86bf1e3c1af43618f1e0d821b1c78f06c51e9e3c487a68f4b1e243d247a18f121e823cfc7890f3d0cc63c083308fa31e34865400d8fa200328b5c099083e44428b4c07b0096459e02686d2a2cb17ec09851638b2a04c26f3c4150cbe0f943914c819902353c0a08de6a2c31c8c064915ca2bf141c284801a9f0b3e1475686351d5d3e1631d86391f09457636586c900a642828adcef91e460ba470446718dda19c28acc0a10966454a8abc3e30825455638687130ee912c62588612a2a7013403e42118db6063410843318f0a1e0c57b432f86620cba8a8c33101d20c3a8a7c7450aa21c3c3bc477f9d82198c745477d8efa1c243bf514da212196a8a5cce31b96053475d51098ae64422554c5c50b662aa28a4c139029a32728a3c111021e1de28a2c015017e06ec189432f865e00da8a1cd871a02129c6c24dd9995636040ad8eba9b8b34146e384a71b89374e6ec8d09094e374a687cd0f18b2050468051418b8a0fbc89fcdcf1ce60504674484f8de21cf40d286708fb31f64427513d8e1e14e43bc513b916220d433382b90d1a0c543bb51398e8242c289bc8391043235441051358e221dda899c44f1fb53f8e0a08b8a9c6338cc6bd81411949)) (q (ReplayFast.packedGroup 6 0x1a040de53cf88ba133a9e6c80902d94f2e0ee81bca79305dc0cb53c7814a018a9e2c24b1df14f0e0ed81e90d1132f615187510619320e65e82ed19054f06154820306b94efe08980d4a77b1a2c8f58682a777391465c81411b214ee6373823e9daf3bac76b82ed1bfd4ede08b904ca7431d049d0522f815648ba9dac0a309394ece04e91de925324a42f4892ca763115c2e585a0a1531c8485453af8da2080c1028fd2a75b078c0cf53ab802a066a9d4c74706194e9e08680eea74b1c842c885991faa0d929d1c2950e7e235a9d0c3a70f754e7e3a587bca73b17ec930539b874e4982854c5a508c642a29ccc5050a994e5e0c99366a72b103c3a7854ca5271d1c94951e387024a2a828c65d20a114ce8f18532a5271e3c949539387120b4a9c8c5f720e14e3e0dd830aa71b17dc8c0538b854241bc16c538985460d729c3c75f0a3d4e1645a88caa4fb1d1c93e50bd8c0242f29c1d113114521d6332846f10ea22e27f7c3f9087a3fba9c0c5fb0f714dfe0f2819ea6fb0e2c3d1537b862a15643bc537987fa22429bbc29b0e454dd60f88346a6e71b8c93d53718ea21c8a9b7c1770371430e27090c2a6db079434f536b8e2e0b4a9b4c5f70a994d9e14e8fff05a604540695365888213ca9b1c747064e41a29b0c1170af147a634c91e90d154d7e27584f50142134a9aec0c101864d6a892c0ab22494d6e3b687670e45039e00a800f01ce4b929acd06f26954d5e12581a6a6ab030c0608722a657010404d806300ca4bfc03d84530e064caa9a9c86d0fe14d4637e826ea4bb1adc362849a89431a7c92e86a48933128435e8498a69f125424086d2a69b0aa41018362a697044c06941a98cda06a29a4c2ed0cda06aa9a3c813034e4d16121807aa687024c3ed46798cf2150420a534182320274860533f888213d299ec77308861a8299dc0270046129c1ff80e309a321b43fe44cb8996134299cc6f90f8109f63f1883104f94cde018857ea66b02b427a5333805615fa998c0a709e54cbe06e8007034d4cb635b86c509394cae3739270a653046c2bf5327806a00b427953258ee61a8a991c4230fbd4c8614d92f6a63f1d343de531d8ea21bf40db8684a6371af43688238a6331ca43d3531788f612343694311839e03ec3f0430986221c5c1845315820602cc29680e0a627230c4655311854e0a841a0530f818a1c8a986c17b03350b3e0f2801520de0b3c0cd530b802e0fd2984c0b901a50bd618082f50e454c1e24183f091531fb44545305896a1524208530380860192980c03b00e54bfe020809b00f94bf638f8713061d4bee02280a700c94b060f0819aa16f42dc96052f983c6066297bc74706154bd607c92ed016a1fac3fb80de80131f8401487f910da038400483fea5e714142a852f1a0222392977c299202d3a6e04580891d354bb601f8070a5d7025c0468d18a5d310ac6244be798762f9c3368c4ea5cf0be407845f58bea217e42f87fca5cb457c2a852e38e2e1c842a8508f8862423a970c175031d4b7e1128198a5bb0fd424b52db8f1e0a8c7fc52d9822e036296bc1f906c14b5608d857925a700bc0b952d1956a297480e89faa59f0e0494781f90e220d8a966c2ab06c54b2e0ff90c4a593156c06784f90a414b1e051806aa58b043407852c3813a0202960c6fb0da54afe021812ea57b1bd43d952bb906e0aea95cc729070a0a743d092b78d7e0d8a95ac0cf05754ace529901d13dd42c61c092b087670ecc0ff90b10e2e0d92958c2a307460d7a957c37b23614ab615183b1252e4a62955c35f06c21c5c36387ba8cd31b6433452a983fe0d92953c44b08e94a960678522a547295c0c689f4a543031c2878013025d48861d99220a4ef1d1c93b529f817e03ba94ed0130376004409751af864e46ba94dca8709aa2a0a94cc74d07621eea94bc6c706c94a5637287a0a5270a8c39152778e4e49da948c02b01a54a3e372928d871a1e82945c2a307460d72944c6fb0e9e103c341528788861a92333c18d0ccd4a1614a88daa35f0a6c8d7528387460c8c1be83d0a5030dfc904527f865a0f42484c3a70702489448487a0876b1d3438083b4a4fb0cb439287788e5f1cbc46d527b8e520e2c3d05279854a06ea356c6ad069949de1938778a4eb0a6c19382d2a4e707d4139527183ea1b4a937c4fb0b1119a61f78668a4db291426a8a48a4d71f4c3cc44ad889e1bdc256526986aa1c8a43fc83110fd499e2b59254a4471ef43df8717244549963a78722a4c70e4c3de52618e821ef292fc3a706fa1efc363906ca4bb1d0c345525b8dea288a099c125026549663a1924ea4770e9491d5257874a0a141e952558e8a493a929c741249d48de14c9236a4a3157428f524f8e4e0cdc3bc524d8d8e47fa925c73d0e7e2b72924c9bd248f1f144d55245821603b2921c73d11b52c163e287c9160949063e4923f8f862bfa57dc7c515f548f61028360a47707fc8ff5239806a00c42c04a9195222a3a91bc295147d3fc63938ff0a46b1b4411e523385320d22918c11101e12a463e48a90a45f028c24d522d907a296c1b58a92907b0de41b98a3e8e0f20f4383522b88a6182a914c1dd037d489e016803102e5242635b86bf1211489638487110f76488e363835c944b288451287c9144d488638081ff1211487e90f837906ea27e290fca5b243b0dec4e6521b834a) (q (ReplayFast.packedGroup 6 0x3b7aa97c43921e9547e5f88bef0386548c791810f209e547c79880b72a5b146c6d0552b88ca54a60518064aa47075c79b801729823cac05b8da12a4654a2a93c4030a4e03c2a91c1cf1dbe075c79b8bef17e2070c00a81c91df206f433d935505b61c9c943551f86821dac3b89354aa3b3cdc0cd81d11dbd546605b904f01820b54a918f370e4e36840e1951b0d49413ea8e81c317de2fc482782fd0ea2545677c9515038a3b7a827c10f2a3a030c5f78bf1209e3be40e2951f1dbd413e05b8da1017e3944827934182723a62827c1c3016e548c79b8015210a06e46d083c12a4e02749a0904f2a3154a628d8f30aa4f02dc6d080bf1ca2003c9398141198a54960518062aa4754740618bef17e207440e581d71dbe3be479182fd021e547e160874f01e154760e180152a3a3cdc0e581d71df25204791551d816e36840e18bef17e2547c9aa87272a39548603e8d22aa3f02dc6d080c103861c2416a87692a3b1a84a8dc443087a546679895178a363caaa8ac0c3002a544e160819aaa2306f477c550f8a360fc4795550d887615e2a85c3b50e02436c9e5826eaa13107c1ff550783d600daa82c0dd063e540e42587faaa0326ac4dc87c9137553fe305860d0dfe53f63a687baa9f7021c03854f9a6aa03baa7bc303060e1c8aa7ac435082153ce4dc94f18f8626eaa77d32b1a4553b6020809b00c953ae2438064a9d302dc07754e78dfe1efaa72c7b11379538e0e481c51e460b1c76f54e1808640e2a6fc0b929515346a6880d2a9bb41bc06942c185920b0439154db883e129426b54d9805600bc2c054d7887e02ac27654d591b222fc33954d381aa5346833906ea99f12441f854cd8e8a1d0c20a54cb8582066aa64c6fb0d09531e1629044a98b011402386d2a98712a403854c1887a0fd29e4c1d9279152fe2538070a97b0f643368400a977044494f51858136018a881c0a3006d12ce25984bf0da52aa6304918495472aa488185bd15452aa62d8910284bf171c554425384a6097c369447b8a5a037a033c0a708f6011c0335465839251928abc4370cfa455aa5cc64102e552de088853f01dd52d63f194b390960c62a58c81b035552be2a380c301dd52b605f908ca957073c1728318a953045c06954a7898a1042807c02f201d5296306861108ba168aa51c1bb002201ea9e6c0952799406e056901aa943109c3f0549f85964fd2473c8e718ce04f4638549d8e52066a946c6e50e1a4a32a3ed47d02a604f4588501f8472407c11f549b8d961984a468065005a02940cd8238a93314b45c448b3916622faa4bd059221a0c340de54958092428297ac08925e9524e5cf863717395236365948ca9230c9ca125469a8d22f2460082b716b1523e0448b40a91b08fca3b823ca9172d3c0818bbaa91303dc05980dca8cb0b8c18c4ab18cba51941f78ab0a8cb1a3c1f78aaea8c7518c61b842518914476a32911d17b5063e003818ea90f0adc9705485820e03fc5b354838d961c7438f865d0cc21c3482c81bd05b6428416a82fd0191520617e81bca8ff026c020807aa8fb2e5409d8b1ca8f730040a98b1aa8df1b2c38f86610e1a08f411c93e528dd51e63f0876510920c82a3bc661258151d608b8580a8e702640458b40a8e310ec1fa546f85aa066aa36c10b016e034aa35c2e916f951a6a348b5b05622d42a34c2b3056a2f2aa33c48b00c951960e881cb1789518e2168429185d5186a30814f027a2d32a30cb5b02722e52a2fc08f012e2c92a2ec49107ed5156a2a8b1d029a2d6aa2ac14f28a92d4e36086c909922d4c5b55407a80e2d3aa2dc23928b30b1ca125457808201faa2ac1531619514ea298bff038e2faaa29c1d503962f729ffc43527fd5146a288bbb178218745dc5451a8a2310c3108c46a8a318dc3128c4ca89f2d9c31b8b64a89b047421a8580a8971fe406f4b538cba2db45b28b5316c612943368ad0a89304e45d25447976a04e45cc5445977204e45ce544387de2a7aa20cb630a5a2d2aa1fc247169150f6628813f17492b7632e8adca877146c5b554398c9a1e7aa1bcb5d0a36308aa1ac11301b150ce4018856a86302e406b542f8d1e2962a16c0870fc150ae3f3806ea8531fcc06e5427894a43baa12c661170d508e3478af8a843403441a541f801e0192a0ec4b90825506e3318bb4a83303e406f5417812a44f2a0ac7130e3a197432f85530aa212d42095413a8261d7c3b08c0aa827303c3b18c4ea803500431b863118955006622862d18854ff69fe9400a8230d34a07c6b30b195036330940b83ca066a8b7d16f0a41464e36c83ef23255026a028bb4a80f2ed428d8bbaa80b18ec61754038cbe0fd2a00cbb90c6a2eea455c8ab0fc54ffe32e865f0a7610529fec6390c76310a9fdc48308720fc29fcc2e916e14fde21c83f4a7eb045406c53f3a7ce2f0a9f8d3f1165205345b453f182a2055458653efa7c21dea9f6cbc90cc630129f3cc53027e4f9a9e6c7df27994fae16d826ea1ef1c4c386844121ed4796389870d23c94fa62f88988970f078c0cd4449987e31342968b8687d71b641f5844908e945ae253916aa7cf2e9c629815102aa2db459793e581724f8e02190a0a7c319749efc03300621a7a9eec70d0f3d4f6e45390d706914f6605684f2903b10dc40e53d7a3f2135a9eac6b70d7e09ca9e9c4350af920760ef881ca7a3) (ReplayFast.packedGroup 6 0x21404e9343205a348c3f394beaa27033479b84d91e5e10b408d8025034610d48818037198a021404e93431a461f9c01d948129863cd2a40c435023614ec3228578a1eb368440ec0bf1ca254d405f8e510236028c0a28f330c9605ca012cda101ee382405f8e51004a54d226cc43f103900966d080f71c12040479181031e6203fc74c801d004a03d40668f37001e00540519103086a10ec21f8f2d1e563cbc87a952b2902218c43c84d8a9030f64a5e84011df219aca4054cf821a04648ad53d1890e0fc299dc2b506414c4625c807c8593192c08d8580819b0b246d08bef17e2033499d8cc50282056c7288f33018e0314a8d93111e62192c08d935b0b014c46a8d801726214dc61fa8f2aa677003c051806504823cc428d85191e561244799424188864f42066c0cd034602c4007801717de2fc474c8139029a05447288cc51e6602fc06380c504823824a8d92651e624d6ca678f2b26763cbc21287e110161fe4a0c85270aaa18540b6533b814e122c97d9038a4cb146ca8784911e55090604280972606122c7974237846e1afc120515f817e394409c81411d3233140869102a1eb128c2539520a09f53bc662481d823643d2164cda1002e0b24a9e8f30859300545f78bf10886066c15082c88cf71fcc07042c985922072180c0e1059f134420142c98542110c00780150ee6413c16486a122be49920d1c1a31e46075c79b9371088610f47988f2b2a5a0c0470481a31e46075c79b9371086e3cb42218f310a5a10f479583d908823cbc01781cf1dbe072477c80270046070c058800f002a2fbc5f882cf0cf606f416e80e10ff24cec4338d2307fe128c03e54e38c6e05b29b8c1a31e46075c79b81cf1dbe072477c81c3002a2fbc5f89371059e19ec0de87470d414dc60d18f23039e3b7c0e1801526e2066a7fdcffb01b94f4608d9102a6e3068c79181d71e6e070c150881d85aa1c9c35242ff8b2a1752165c015037206ec153937083470c047048023003e070c058801703460b2c6d094c11e56146c798811d0ee6413c22185270b0200dc30a81712a250b2e0d193d105420bfc0e1801517de2fc405e82cb29c61c8c77c867b0379068e9e881a31e5a0bfc0e18015002e3cdc40e81d103961c5476f8ef9058e06f40dc90851b4219ac3a1874f0332547c798953b0dce54caa9dc2ff03463cb49e88015103a1c5479b81d11dbe070c0e58ef9037242141638da1037a19ac3a1874f0332547c79881f517de2fc411e953b1d32005c5f78bf102a23ccc9a795338a360fdc795551f83ea009c011801f17de2fc408e857d0aaa10fc21d86151e5e3cac1ec951f047a54cc0b68e992a770f049959272aa672fbc5f8880710c6100425394eeaa3f1af437382330dca3314a8f814d1d31547e322864b0b3a097c799551d801e018a9e8c1c3002a54749e882ff0386545ca8f8f30aa631fcc23d551f8386005400b8bef17e2066c76f81c51df206f433d906f2a7d545e08e877306814f460d182ff0386005400b8709103a1dbc1a08033023a04547988da126230fd4a8b481d83863cdc0e58ef90d0306f484286828347070c00a81a30d023cdc0e88edf103a1c9c0cd481d8346070c17f80150d023cdc0e58ef9037a1d0c0e88edf17de2fc4837819b03460a847f846818346005c5f78bf10ed21dbc3b9906f2a7e3cc2160c67d0379068e16093d11b42547c79882ff0386005c0d18e9902324c44340881d1df11a060e1801517de2fc40de86810e46031ca998e50a7a30bfc0e1801517de2fc408a906f0682538c9e88ef883470b04a8f8f3105fe070c007801517de2fc40d1915f2a763be40de867d0e9e3cdc39181d1054254c2a9dd51f1e62005c40ec1cb2a7a3cda0d1c2ff0046007c00b881d02da201c3f981a30862545a40ec6370c423cbc79a8433096a1042160d51f1e620bfc011801f03860b041a08033022a04646d08e992a7620740d1c3011c1202c40d18f350a5650620d1c0170822128c1808e090046007c0e180b1002a529c25a8d231e5e18dc06e816d100e1f9c03a8243034655060dc8ef8aa773cc41808e090046007c2939105103b1fcc403863902d90b06387870917de2fc41608edf038a074477c881d1e6d547e1808e090046007c0e180b1023a10d4a2680370afa18540b885272a273a649c5d41921fb43f40b642ff801e005400b8bef17e20a9ca898edf038a074477c8f3705fe4e2c33e953722be1c8c3b7881ca7173cb4a898edf03a23cdc16e83011c12009c01181c30162005c9c58443209e149c07087f907ea219c79583d9080619ac992538b9e62544c76f81d11e6e4e2ca8f8f2b0a3654eaa8fc01729814e2ea898edf038a3be417f81d11e6e005c5f78bf127160b2ca9f5513802e544c17f87531df2072c79b904f1e62547c163953f9b4254f628d94c11e5554ee9fa8da0aa6f10dc20a5513838600545f78bf12a6e544aa9cc16d1d3154de0e18015017a14240638da11ca254cc798819b064e155409c81451d32192c7995533801e146c7958139028a3a64a91d5191e65547e0e193aaaa33050466280a32a2b1244032504f823a1dcc221857c8603070c5f78bf1209e546479182fd06025452a8cd5190392073c77c82db1dbd413e05b8da1017e3944a918f23021e413ca8f8f2b268254cc051953582823312a99c1c3002a4304a8e55318336)))) (q (q (ReplayFast.packedGroup 6 0x136413054a1807a394405c95211b4100f607c80b1283200f43fc42c182ea069a066c4250fc100f6012802d0346003c00b813b027e3314799806509163cbc04b84d90fc1009601280b91ca200f474c80cd1e5e0b047989371014e04ec66242c1a97e00f474c82c11a4602240668f2f004a02dc70480f9017239440d180b1002e538c796813f1e664fec795842729421f6c3fc87e72a3d538e01e8e990582348c0448025016e382407c81a3016211eca67c421235552fe01e8e990582348c04480cd1e5e009405b8e0901f2068c0588433087e10e47968f311e5611eca5087f885830334797802501420b0479593711e6252fc66294ed091653baa5fc025007a3a6405c813b1ca14dc608b843f006d0b060668f2f004a00f474c80b91ca2005c9fd813f1e65033600b802509b200f474c8097016e382407c80b91ca2068c05887db0fc21f9c3f9880b01be149c0668f2d0582348c97684a3082210d4a718f308583009405b8e09007a3a6407c801709b2025c0d187db019a3cb405c8e510276331404d82c11e62045c200c435006d0b0605881a3004a02e472880b71c1200f474c801709b204ec662809b01f2025c3ed80cd1e5a1fcc06f8527001e2fbc5f8852b1e6a04fc262806500c63ccc20c9457092a07d424086fd0da5033601280b71c1202c401e8e9901f202e472887f301ba0b743f3886305823cdc00b84d90276331404b801508f6033479881172646348c04d803708763cac1ec840109464bfa991c03f297d0b0600b8025017602f426c803d1d32025c05b8e0901f2068c0588bef17e21f6c3f982c101be3cb4293847b1e62045c221935b0af90b0621b80b1004a02e472880b71c1200f474c80170276331404b80f9002a1f9c3f980dd01be0b7429382c10822456c251905f25da026c69144d988364dc201ec025002e044c26c8f2f264600dc8818cc5007a4dc62129370807b02e472880b71c120274691803d010a02f405d81a317de2fc4a678f2d297e05243f58f330fbe03ec07e8f231e62527c32594750e461d1480754cf8172394405b8e09034602c400b94cf1e6203f43ed87e70fe6547e97680df0946149c20854cf816e382405c8e51017a02ec0d1801717de2fc4a408f3509524bb43f587df01f63c8c0a48f330c96527ca3a94cd0e454c8ea6793231e62110c79b951f0ec23c8aa8fd3231e6210ec79584431e6e0094a1a82c70cc63b7aa8dc68f136554463b5877120dd533e9918f31005e00940898173221226e2991c41b005e13647978025022602dc70493231e5a10c479594cf0a563cd40b9864129df145c79954cf816e382407e81a30162413e06f87f9209e1f82991c025016e382407e84d91e5e02c4a9880b71c1203f420d81a317de2fc4a8d44d9804a044c26c80ab2a5e3cc479585171e6640b63268172804b003c6d08025017e3944991902d1e62146c79585192a454d0623283f6a647009405f93079ca24d046d053018c8e05ca932c433097210428afd4ef08663cbc049808d198a348c26292fe90db120c799447d90da00a2130c7db0fe64412066c66b0cda5442012ce09019a3cdc8168f31085e00946d081a3016200548af8f2d0a5a499474c952d1e56098404280a3013a02ac99187db198a348c79787eb10c61fcc2539301080a0384121866d05ba5502130cda1001e005c1308f2f087253ac662815b260e3cca130c0cd1e6e40b479880251b42003ca8f8261198a5454a958f3284c3033479b902d1e6204647918033085e00946d081a30162005400b8bef17e2056c9a18f330fe6038416e94cf05ca543c84281b91e5211f424782610da5547e21781a3001e14647999515198a024c3f0889702e618543af8566a4cb3cc4007814d02a2547c9328cc51e6611140179514a2bf457c2188f2b2a5b40b4a968f30aa6718540b9504f97de2fc4049904ea2bf40b47988da124ca457c74c5265802e05340a88cc524ca3cca8afd15f0a4e38240668f37205a3cc421780251b42068c05880df0ff61fe442587e1010a00dc08c8f230eca033c190552ba05a3cc428c8da0a2bf38248af80170822033479b902d1e6210bc0128da10346003c3fc87fd0fc2226c042803729de3cd4295952b1e5e12e46918087198a019424585191e6554ae21780970c3a3a642b381190eca3c8aa77c411096a529c797808d1a45457e00b841508221bec2518e09019a3cdc8168f31085e00940d180b1002a037c06e852b05ba3cd425a94a71e5e348c04687db0fce01d412181b90d0a533487ac75f137140b601280cd1e6e36840d180b1002a005c5f78bf1205a3a6487a8f2d086a54ac7978097085a457c0a68e09198a1f6c3f387f301be037429382dd0822105425186fb2a6606e4121807529dd54ce8ad8685023a1dac2be552b9b4240b474c9521801e547a87ac00f1b4240b474c90f51e5e547e0a68151198a3ccca33c0a728cd544e25e80a100f94b4e33681aca1eb00948168e99019a3cdc04b81a3264620248168e99012e009431d816ca05b00940668f370346046c26c8f2f085a544c796902d1e6a191487a9103006e3314042809d2686348c3f384a7007601c287ac11b25a540b6a898f2d21ea38240668f3709b23cbc216811b004a068c5f78bf10a5e1294816843b1e560f641ff88632a371f6c9a1904f811a413a816c4a50a5e068c8818037198a) (ReplayFast.packedGroup 6 0x9b2ad7d3bd0d8a0f9aad6c2d528da41a2476c8ed0da21682ad5c0cf14b956a6831908d0aad569e009807cab4b0aa4ac483649e774ebc85483648e0b3d046d2851b1e751ad622586b5116a435c45187048b0f161c47e55a38e524a3c95c95892b3d56860218068ab3f0a74acf80b91ffe4be416a559f853a4d9c0cc803103c6034c16a559d83d610dc352536b8e124daa8ccc5ff2331566e22b85a088c7118c00d55998a1611842ce43e580320f94abb55978e3a1b4a814c4e9205156560fc8238ab2756249a6559183d61a92ac7c7410f755636347884ea71307e49c4558b886e10429c6c50527194ee637393b9258208f2ac4c011002a04baac3c7a50f461adc38487ba9af31e9435e8d78ab0b00440fb901eab0701741ba8cb8a18f1b940fc90c6a1d717fc3a090eaa53b0a5c1b49374837f4a740df555f88760fe285bc65d216d433e3c790ceaab71084aad54b3839e52ca79bc0fb1e6d51be35c946ea9071ae4a4151e98e2e47a2aa8c1092abd52ae2159550a93703e4a5552d383964b4a165d0af05954cf635c949a9f9f07ac99e4f699ed23f3a8d4c033235155e614c9578aaef1be4abb556581fa5592ab0c4212ac14e4e1919392891b122c2465323811a4c8aa61c08d298552f621494bc88f703f423d4fbf88c23efaa43c1c5290d06a60e581a8a64b07ac99251ed8e8647b292bc37f24ad560621d857c920f0264483557f897a4622a8fc44121912fc61c2951e88b311645f854cb83c6532aa74c10b29d1545e0f59516a9af193ca6b52e1838a4b82a46c6b929194c8619393209fbb1bbc7ee4679888619e2982c433260950ae2e392aea5bf078496f4e9b811a3a6a975c09925d54b9e08792e6a31b17e48c646718e6a19c2882c0f7220919be39a866ea21b076c88648e38e8e238a46ac78711a920a6045827f285620a2ab1c09b2ac546160209184a6df07649b7557d82264c22a2bc09b28ad55ee21d9402a6731d2499c51f3886247ca841c177210541ee218907aaaf307c41cb8346aaef1d249de557587624e22a9dc2a12a7555ce42c834caae313c43d9556f88861602481c1e7120555b60f08196aad71104ab4c1e90d49559e053806aaacb14b405a80e0aac7010497f870300f5558629484a507fd557e3b2831eaabb1d3c344555b8a5a0022aacc01b036a03b2aabc0a1097a4682aaac6bd099d554e38184ccaaa3187425484d6aa9f034c06c800f006e0654031554d814a3c8aaa5cfe109ad552600890792989551e01584f2aa8b02ac0b95543814e122c9815541823605ca892c11b2249406e35b86c7047101460f4901a809f014402786d2aa7f02b40f48290aa7b02ac27a54eb814e53aaa9dc29f003554e67e981290035481e3c79206aa6b094c04f916888df111c237539385364e4aa98c725234954be8f38295202954b638787150ef123be2a7874511de1532a95c65f0cba1c74389854d2a4710cc2095521933a26442f589a69ff74bb405a8ffaa6671f9c3f980710002037213ac02f266509b613a86c704d9547e83687290d7e1e9a6a5c7471a9554661d4830caa1f16842d185050c2153be2df85c7135d538e14e837d1fe112363c6848d00861f44a62481d903a125aa5fc2a307464a028afc10d22be03bc286859ca8530a8c1d18d4aa3830a8c8e053498cbe00cc1fa530f813a46828afc10d295e4a7c2d1515b8a0a18142ce504f864641a205ec11301a64c2405e85a29f7f004c00b850b025a168a798c71106193cb61b583489e57028c791c04300c53b7e672815b1b992bae2e38aea9a970cb41864bf180be2fbe0fd80529123352c7e284a71f7d207637380630931202e38a870f0ee913661fe868f1121068e08782f901d903963f088970acd00f601a80310af100960128e09016e368405f8e51001e04e40a28e991e665464795851b103a3cc2012c025006200d45f78bf1007a149c07280f701f603f46d08f231e6254442be40e5807a149c0128031006a005c0728f310afa202c0d194cd1e5a14bc79a83d70c8a489a0d1c80b1e4600f42938025006a00c40728f310afa1d5c06d81a301622fbc5f884d903be07943b6915b1dbe41bc6d082b51e6f0c74797d4291085136601e8527004a00d400b8f371e5e13640ec904f1dbd3cbe405803d0a4e03947988f2d0a5e3cd40128035006215e432283d6901700f42938025006a00c40728f310afa00b419f44d98822532420a4261818e4c3a072c03d0a4e009401a81a3002e1564296852b1e5a3cd4208915f294e128c25a8d231e5e10ac0728e510fc21f7c40587eb10f601c401d8cc504c23e14a9c40e5807a14ac79a852d1e5a005c01280350a4e104425a8f2f0856529c69184a322be068c97687df0fd500f601e8e9909b20394791486d810e331226cd3491e6203f405880df0ff6212c9a48f3101fa136401e8e9903461d8c19082af10da50d46d0486d804a00d400b851b0a32543c4368f2aa69300f474c84d90c9e489c01252d384964b4a072d035004a077477c81e31dbe05d40f58f3709b200d40d1801705da03943fd881b03564d249ab866b1e5a507469140e58162039226ccf2f09b203ec791802503d63cdc0f18edf006a005c827c3f50cc63caa26cc1a30162005c26c904ea943087c3694261805a4c0c91384650c2a135a01ec1a3002e03e401e8e5101723684a508f2f012e)) (q (ReplayFast.packedGroup 6 0x5b1eb6c96cf0f861ccc3c396c70eba296a4f8c397246655e409289f0adb35b3c1b3838d07165b4a379c6f30bde1ecab69c73305321e1cb698853106e46e4b6bca532dab13ec46d56d3872e48ccabc96d1824a2452b67c7c313760d9c1c586b18b9a0e5c14c86b1272204841a48853106e46e44a346b18b9a0e5c39982990f0e5b3c919909102421ac4b68919f8b3e1684387919eada317743d988ff106e236c27c96d0ad9f214c41b96cf2da346e449f56cf90a61ccc14c878709f2236ab66c6f30be21ecab65c343072146e614c91b8842707c41098840ad93089c1eb4a09999a3a7c09d8e568fb30dac5044227805a00ac1a042138fb2084a10bc217044e1b4a83ac3d720ea0f42b63c7c313495b16461884eac270fbcb09567bacf659521a7c4fb0b6657cc808834ea4e307ccb61444d8e0649c2006c4ff0132111c226800d10f2136ab58c125133d5636b58879ea3730c5c15dc0cf06d60aea459d58d116646e2aeac60708ba5754b2c56c3868e43468688798ad831af42d156bf906e0ae2869c70121a55af60f3905ead7700ac14856b9853a0b6405c9366ad6f0c5c14a83792569102620483e6ad6b04640b956b38882472a95dd2bb11e159ae22b85cf2cd65ac6387859c90830dbcabc42ef834a214c42082ee8ebb16cc3ae56af91fe1ecab56c01502595aae1c683d2ad4f033c46b96a6a47f48fc4d7540f8b8e0dcc80b5033a06609ba1a7c125281e0d3ab54d43101ae0aac1af56a7906a0aeab52c11302e55a8e865830e903f207c108565b8ea60eacb2d56a1808654a2b08c3a32c212a060c68667116e0af24ebc9d7203a2a02b35c6e32cd55a7e14b81f1031a0d34a1082bc92f340744bc4d91831a0dd46c85433a866059a45ac8b510a95a7628292daad37013c09650f389f2157446b90f2ad331b943d256978da209ca9c3c3ef270e43eab4ad00d116157be14d83230615425684a95ee91bf0dc446f91b0ad271d34b48c7bb0f7a1bfc305568f89f61e048f096348ebb13ec0678297024a0dac3ae858d0d6640441a6568d8d8e08f2b45c0cf11e222142905611a4060a8cb08837d0e124f04acf835e88c75664231859c8ce71bb4339568986460f42b43c5ed13295846a5f82a306fa0c8c827830b28da5842b42c29703e60d323aec29711421f5c44288370a420aec3ae88d0a2b7115c8ad535183ea0a149a85683813a01f2b40c0a92cff076c148567da1960b4ab05c2a52c150e3e39486e5071e1e82b3dc6c52ce959e603495a1008e168a42fc85f0be559de3a5872291bf434446f56758a0a18142d25673a2b61b14b2a567180ba50c4ad08c7aacdf1c5c3e048258de20694412566d8b9e460ab35c5cf0f4d59a60ec81baa7d34fa44ca44f189e245d2b33c43b0b01599621b854eacc71c3c2ab56618aa2153c2838412ac33154438d871d0a12141cb0c565f825604a4850565d8e96596e30287bcacb3181c85d56578e524642b2ac60521690d5e1ab86d2ac335864369565388a6126a09bc04f026d59460ac8c8cac9f56ec9de56498d1e27da2d4c5a92c9149c6372928d24e1593637b88cf919e11baafdc4fb2bf5592e04e9168ac9317848bb517189f645c2afac4f92be9591e22b849c81d703ac28480c8ac8b531403455e7893a579c24f56438d921c8a80bc299202d590621780e4abf31e0427c95f8ac7f11742d0501789f2405ab1ec56b0e8a4bcab1dc0db03420c4ab1cc5eb226558de3a38727064e1deab1ac5b124dd58ce7ec84c8ac6310b43ef562f8e1e168aa1bc1411965309ea1b8c26ac5b109c072562b8e861a0ab14c7110e2e1dea45ac4471169405e39f9016ac4f069cb12c8190ff14bbe39992eeac4716c44d055ef89f657bab10c1770375587e015941eac3b41bc06b561b88ba17e42d05619840207f400d52758e4e49d2b0bc51b1d99585636d8664ac27147c44488d0ac23432c168434b824a4c7442c834aac1f1414391560d8bee4e62953c5af254d582e153801aa4a313e492856098e0611743694135804a04e40a68e51198a010c09a559d87ea126298ec1252ba51a7698e959d0d39504644e900d2821581e00780d2ac0b1c0c2645603806600c4352560190ba1feaab9d5732ba557fe27d81252bf557f609289a6abf757ccae955f98e76236aafbc6f90e921a12afac55d0a4157ce3c391e0aba716bcae955f189f616ccaf7c44f0b1957b635e86d1047d576e22995daabd717ec9d855e98026005c09655e789ce0fd209bc261026d084e02e86e10425368e0f08198998f368c7298141198d57966de8cdb029a3ac20d1c0bf0345578e0ac815b1d61578608a9308abbf050c71a55dd83f20a741c18362abb7138426755d983fe0d829d7d3af21520d8aaebc68f1601575638a85a48927369472a8141199111fe23f84930da5574e27d95caaba33974753813b19a5573e889887322d957360a7815318fd572e225858cab93531403255c7a03e010c11f55c3814a01aaae0c6b70d8a125a8a5d5c12b8605448a551c18e861a121d7c3af2381429600990a4ab8b00a444084d6a297570c0a28e329bb3452c6ec815102aa31caae1cd65027e35eaae0ce9d1b4a04e472a55bf9b5e39740a08cd2ab7b045c06a55bb881a006aadcc1dd037556de0538f22ab6b09bc1368703234156ce08880eea6a306dc9a85597ab2e1672ad8c23d29da) (q (ReplayFast.packedGroup 6 0x5bd44dd517191a645c4451875f222643ea9b4c70f0e124da2b7dc38904715be698d96f78dce125ab7ac7c30e4d5bce7998d35048e3c32b78c131260607e411e4a158b4a19042d14a0f941e0e5c50a563b8a3636d229ad63b0a695bbe4758798addb44cc2d891b2a04f16e41b99026919f0fbc36c85bb119d44be8978eea919f1354467481190222122848c7830532404484856eb8e124092887c0ad09dd1c9e39389b88b87170c87d910f0f315ba614883d4adcf11742d256e188ae1692b6dcfd70c824ebab6cc37d06bd5b361d3837d24495b1629f8554ad1f10fc9ec55718bda55c4470567587561ef2b1ec0330062469a8eac43723a947c61b38ff0888f135422391f0915722ac34a5609899257fe21a8414abf31d4c2a955e387565a4aad2c4412a0d45be19687470ef116a62d480cf09f645baac6c11b006e10d421f84caaaa311048e6532f88ae59d240bc1db02fa093c0dc47f78fee205c99754cb807601baa55c22327914d4607880ed0e8a4d52919c7250f3d482e114954ca373044c826519985560d928a5c06900d65684ae192c7001e00ac06a914aa247329c0ad8d7ca1e7003c01580d4a1a307fc90550c78a0217ac8ba5063829a578a57bc2032b492b963c6960895730234a554a4783ae5542501c7372d9927ce1d493508ce71cd433949838bee58f2333c6db0ccd25ee1c390c6916b05eca65488b86665b82399c2852db11bde01686a488df1b6c333818d22450d3e1a7846f0f9226acb7285fb23fa1bdc2e383732c9a280c36e879911e223ac8068a5505325b6cafc8a228def5b941a7846f2cba59542e383930d8a59d409086f70dba0dcc86892328def0d3cb72965d072611bc3e489ab233217ec8fe90f3155e28641b9897a88df11bc879873305321e1c45a86f7135616fc559888b15c922d6b72834f0c0a22d237bd0f3069e5b9423785fb0ded22d6879846f2dca1bde8fe9197130226dc459893288df0d3cb7288bd13561bdc1b788b50e96595423786b724f522d62df873305321e1c5018997111713e444546f7869e5b9445e89ab21e616fc39982990f0e260c4f9846f0e124a3c48c446f940616fcb72834f2cb2409437b91b9107211bc4c546f78f0e281c52486d903e6295437b88b4940743cc4be49f38b7e1e1c1b581ed148a4a3c1f786d90e1259648128a4920c6281a4c1c38f24f6278435b888b2caa13e44f5497b8e66295417788550ec25b12177c29905de295245ec5fb0b9a22f43cf958d0e121b149c048bd8bf61adc35e87d5a7021c542ce434f869e2682397c74920490d3e1a7968f0e6643cc00682992bfe260a1a7c9a105321cccaff87d521e62604879873309f616cc14c834f072a0e4c86d81250f0e1d7445e87bf0bba49bc450872f12f522f635b870124f6280a3eac00d134e27cc3ea8733053257fc27d90f3001a1ccc14c878713c607c409288bc93e7003457990f3001a1cccb75878715720e3c3ae8a468fab43cc006873305321f5457b836f13e52bdeb74836f13c51f56879800d04125b9cb758af706d61f52b75c73305325ba63c384fb0b5e222ab73cab9071e0dac52352ef8b62170c55252638d8a1672276c43f09d9222eb0983ef0db2222a8dac7bd0f7e1c2435b87a0a1e74bbcb7290f30f920db44d5968f0b8e498a7edc4fb0b6240543cc86ab11b622847ed50f3adce5ba44dd89ab2dca4bbc39982990f0e26848da80cf0b7e43cc4cb56e9adce5b9497796e906d646e441a900d14aa2694b268932add35b948d2870f2dbe2682b73c78725de1ccc3ae52efa5de251ab71c4570dc6173cac652efa5de26ac3e4937313754bbeb7196e52d1e171c1b99263934217ec8c084f70e2a498c977568f8e660a64092834f2d1e0e542ee9197125d5b9600689bcadc757ec4dd48bda02222f2b70c1e505a15b7e2fd9180adbb16cc56d56db943a5b5e1b98a54ada712ac4c251278066449ab67c7492cb15afe0f083d6ac9b17ec8cb55fb8e5246928b6c6e322d94df6394937ca6330e5449751b58b9e456a237c6d907de21cc237516d87164c62467c447119d11be26a846ea24f00ac277506389aa111c0f9964c9e5b1e2c3a587230aae418c088935501d9295614c912693e307cc1a347d593e60e3c52a46f395fa178c57846b183ee06e2349c60300f913c60928f2c88eb11742fc85a4889b0a6418b818d253a0da4b5f885287d71e24226434f8f0e0d3a109d1b50f65061e37985ef09e10036a78821324f61b8c4f887c70e525b3c947800d0e660a641b7818684271f1c4d589f1001a07b437287a50b9a3fcc399829906d62914aff8a5283db0dbc1b589cc801b27c435881ed0e5249ec94787a30b4e1b8c36a8733053200340c3c9ef13c25b44afd400daaf2214c39982990f0e5b54abc8853110a215443991130f8e2a941f787d50426017487d9387030e0fac23a84770d2600320f6c7c713565b5cb6986b12db6424435981ed072e48cc4f88ff32372049441c911310e627bc55286e50b8a45b2b6dc853106e46e2b6bc6b1072e1ccc14c87872dae48cc0928940adaf5b5c42956d38d620824b6946b18f8e1ac44d556d983ea08e2358c9f10f8e5b3c39486b0ad9f1e8c2e689aa9af317346bc55cb8b6e572a445c8cb0ebe222a4f8c9f12d8f1f1c4d549f186ce1f0c39982990f0e5b3cb6c96c707122bc427d901113e1) (ReplayFast.packedGroup 6 0x1974386869b03be476aad4c4430d3d476e8ed869eaaab1c4c3868776a87f2d24615824b17d54d9e016869ea57750fc5f5529387520f52935d4d9087e13ca928c75307625bd2920c4412ce948fe0678a5ea12b425431d86391f8543b64dc90a98f92575a84acecd0c6a3b22584c0f722792c1658289b9160f1f1c91f4b05960a49045834b05935a2c1458450618dde4252827c43f21d93fe600c81b508253f0635b95548b5316fc2d44bf1a5761e62457d60b1ff119ce3a093808cd33f246a684a71f81148e22e967c8a170efc3dd44ff886a10fc26444fd875a18048ca4355823a15e20c2c1dd0371015e827896d00ae0d544de89bb0bba0614205c3811af10d564de85dd06aa13f44d589bb24d63fa4094812b214214143c690650e4a4a4c205872289fb0d544d585e913150d564dd85cd06aa4e4489583530d7a1e921aad38d0b9a2fc49c8912b128e25f485580cf0b8a4f041c396711231015e02b904f12da49249c689bd0bba25f436e84fd12b20d5426c894706f20a5457888f1106e5adc95a89b9062a15acb7e877c86ab13fc282835521521cd227fc74503110d56094812b214225649c6897d0a0a227c903829306b20d5415484ff128e50c41fd95bb06f22bc44d980cf1b6a23cc47888c3106e19cc17192b489fb015c282896d0bba0a8c3a984fd2d3a597c39a44fda09e25b44de85dd00ae49243a9818909b2251c0678379271a25f44c1856b28da4e647ec83ef203a36dc1bf891888170aa480484fe80af413c4de8057030b265c2f389aa80af413c4b689bd23e211743c685dd20c204a409590a1132e015c14e840b2b32167438a818509c2148c27e83830a15148e24c932d2c6513f6270932b1e46576c265802f0df610520c2c97d0dba0a742e384f9030a0fbc45c88ad111223c492885230f3213f44dc440b937a418402b84d9025604a48f8845d0bba172c2cb866906ce0dec9b389190326584491d801b12b224bcb88818507ce22c41fd840b115e26cc0d286728cd325f436e85c70f3223cc889818592fa1364334818506fa5ae202bc5c70242251c1bc95a90b96015c4be55a9928e0de4067812901ae171c6de83532dbd46bea7491aea3e3265c2f8898aa0c31774830837d275d41864cb85dd276225f44a384f90b8e1b741f791f489ff1c5cad444fd819647c20c4c7c31371015e0678af111ea200c0b3805700b6058c478888511e6444c36e83ef0b8619a48fa852503a210bc0c484fd09fe041c83056df8f62372a9cbc6e721854ce63a982a50e4549ae3a290658f8e26e2827c96d074e413a285d0a10f1a1364391850b272e006a827c96d2cba413c83285dd132e26ac45e89bb267226cc2e39195263e1ef4911892f12b21c541b381a52dbe3de44be88bf0dba49aa832c5e5132d413e827898a8b1f1654306445188a2163a257c43320ca13bc25786d2ae5715844d65245816e4912b94c22707995b6614e96d8ae4f3dcc67181591b955c960e99416a203074c88044f1852e13c2906c36f2419441e8838f789ef73dec6de851b1f151bc622984e109990936378824ca3cf0e347f946ad8d5a479ab8cc1e705215c561cb9016adeb17fc3de56cd844e0f52b4cc14d19ad48f603d91df247959f637f84d2ac8707841484ce199c2187c6725433852e033ca19834ca41f10cc20a4f798e763de239ac78d2c861692355c7350f650bbe39e82ee88ef0dac092920e88e311dc3558470aceb1974350560fa1b606ea890c3ab071e1d3426c838b064659f4af743e38d161a141f1958a849b0e5452a81a522420932af1c1eb06814b360f28198a17f0aa41018364a12f5314839504f8bba539a7bcc6ef212d0af606782bc9603035ca1892cc95e3172436e91e69597010c00d489f8f1a583a394c38d2d311c9e1d5931e89b31c9c26c8acb113e160cb6685272dea1ca4b8a95e32e351366394889f15e21c24b7a9659113e13643948ad2913f227c3934aef8756413a26cc72709b2227e3e4889f13552bb66dd851d1ef1136639396cd0aba13e4b7a872916022bb44d585e509b22a4c1d38aee96031c9c394834f15da2574b6696f50e521c9c2ae89ab09f2179426c83ab15df436c5804aed8e4e5b342ae84f92dea1ca4384971915da13642ee967495db2bb42fd967495db5c045774acb913e2b2cb8c44d98dde1362565d6f50e1245fcb6684f90e4e157439483ab2e021ef43dd85dd0dd62b4c26c89b6913f5c64b7a870922fe1c9cb6687310aba2b2c1d5904f0f7a036c2ee90bf111a227cb1c898a95975b3427c87270aba5bd4384917f07565c043de87bb0bba17ec3758acb09b22bb2b8fc5fb0f795c663938959069e5c544b656cdae3e5c64b7a87272d9a25964b2834f12a55c7eb8c87272e3e2564b91c34f12d95c7eb7a87272e3e1f244d585ff24bd5c7eb8c971eae430d3c4ae571fadea1c9c39496cd2e355c764b3834f12a95c6e53c834f15255c66b7a83ab2dea5c644d587090f7a17fc4cb57198e4e1f2439489baae2f0dcc2e096c2ae2b5b34b7a5713886e104ab88cfd907ee0fe4009802f09c601ec265570f8b96115cb86849f09d23c8ab86c4570b96125ab85c05524b95c261be83b6ae0f0df41b157058da2125ab7ad6f51379425622790949a9334743228d48ae070d3c54a57018756436ab7fc39912655bf634685c28ac315844d556f58e52))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc03a8be30016203c16181c710ca2ed407f8c2f0046472c1238b3d04861f7c43d91bd0946501426d51cb804646ea432c47b17e601d45f183c11846091436086cb04de1c7c35c870d078e30541ae87a1144e0dcc509482b828a056c5cc930316411fd61e38c1488f711ecbc847dd8c8206aa23dc47b029a2c8223dc3c50cc24b7c5e7807517c6002c4078c15290e08249e3804302862e62161cc2f0cc20264046809317e62cf4590978f25be5e4c60a8bcf0412521a03ac023185e07748578075013202345f982571679008e20d802280eb01d4bb082fd16fa03dc0ee90af04861f7c3f0882d0ff25e840d48bf280eb077485782430cc20b0c3fc87ed08f62fcc12b8b3d299601d459084a3094e4b7c6168bcf2d72074461b447baec219740e681d5179e30dca48869a80171fd400582c3af3e5d82005c7f517c6002c5be80f72f3220ac3ee82c310ca30ba161c00b16fa02cc16187f5087e10cc618847b1859219604c80972f222fca161cbe300162df407b97990fea20ac3ee87130e3e1c6432e870d10ca30c4a0a8de7185a0b0c98a486597c6002c5be80f72f321fd441587dd023a219429397a3186a190c2bc4865816603dc07082c385da308c1df82c317e520ae5be865d0cbe106c0118815105630dc2118c2d082a149c882482b83d61dcc920481588361c4c38f87190cba1c346188421282a5e32011c65d004630ba005c00b184620541df8bf2902b002c611881505870254161481597c6071c0058c23105620543ee482b8cba106cbb197a4902b03fc161c3c11769008e2159463264a30c2005c02317c61b2c38f8393001609145f982c3137a0e6c1cc83c506ba253a161c7130d821eea005cbe310560b0c5f981c7001630bc0d4c09904fd002e5f186c10726043c01187130cba1eec4de87b1186a002caa88c3680175d8c40a88650cbe4c14616866d0352002ca9342c387960f145da814f1829008e5f187130d82522417c8c2300465e220d5cc3518461c4c360978680470be461182dd102a19740d5802301fe040c5da8c31290252dc616800f05863f3c61b42c3a5a619b459e81ad013a4d120d5c2f918460b7440a866123965e64bcd8c372ec65e740d58175179e50940f181990586480c60a9357167a022c04397a6a6af197432f949517320d144b5866d185a13142a4841883574d5c0d581a7167a19b41218081098a30b2bcdd1cb05f2308c08782dd102a07acbd48bcf02ea4d5c0d38b3d0486091403d8bf3008200dc590841b2f361f72bd4c1eb0cc2524401b9241083630bc3ee809301325e9e59092df17e55e6633081c5038e2f3c5f9822325be5e6459051cb8cba00bc8e581cb2f4b473461b51cb810a00bc17c8c2305ba205432e87dd2ec630dc8e594910ee62f3c618817508564d5c61780a11679522616e87f529115e8e293865d0cbe14ac2978c312bfe30b2bd0c1e70cba19840de979f85fa0b74a44d48916f95e760e587dcaf33056460a579187962ed2b9ed7992f220c540d087130e3e1c34bce87772e7a30dc32e978114ed28d65e783150e3e1c345b082d7056a28d2bcec65d22360c54389865d0e1a110cb88579b81260144617576388365d8c2119735ae6a30b2bccc2e30786308aa3bc71f0e1a088c16a9476af2f5e4418e579587923052bc8d7910eae5d2c221876318615e4e02093c6af231d8461b578f808241cabb5cb9929be5daaa7dc3932f0d530e01d865d0cbe530ca7d8c2f094612aca918c2caf1b379c616578b83920ba40d35789986a5e1e3e094e4af0b022404a8b3aaf070cb4bb051db8e261c348ed8776af031a3c4dc577f96ea02dc5ab577d974e04ec597577b85da2ddab19c7130cba1c34b198776a8f7197433081db03794fe69fc8bae97bb51ec5ee57798cc2197c02480b900355dde18b89b8aeeb0a64bb9c1f12d8551ee1748b74971f053458a4a9b8cba19840ef81bc94c32a6c530837314852a6e1bc836b15352dbe5c78b6f05d22e4a5bdcc0317c20ba45bd53f9a7f22eaa600cc01175e053ca3d93e516b15dc6221976f8cba446abb6c6c10d960f141dc826eae0729ecb8189b8aed718e461857698cbe1c348d283f6aecf5d9c61c5765aeca2eda974d2e9085e10b462152e9a5d2313a9fdc65f27f55d9e624866d17c95d965d5866d17855d8e214842f18615d8632e866127955d7e32e865f082a180c2094bd1985a198c5e8575d97aa146c5a8575b96425d66593851b16195d5e16293f4aeab506c5e156fdadfa2fe2ba9c139172144de89b8a5caea319748e656958cba1a6a94ec6672d2a4a72ba7c0a5006d3f8e7f1974d829a04ec5a6574b83d259d2ba4c6611b455d1e58e8c1508d230622e1c6d70b855d160cc82c304795d0e0ef81baae832ea45d782b117613f8e7f18b4eae7f110cb3a573d87860c2ab9dc1cf03a62f1ab9cc7130e1a1de2b9bcbdf0cda301ab9ac65d0cbe150c20a5733978a198c5f1573185b60c2ab97c7130e3e1974330830d221a4bf2a0dd41b17515cb602090a0ae231de434d56fd96ae146c5f956df8cba4d9e0179366ad73197432f9712844719841118da2a26f06344fd42b9852e07c40c68211226e0ae2b5bcbd70cc630cab4ec6c90d72197c21c967d893a0fdab38cbb5164204ec5cc56338ef2110c88d55dba82626e2a4ac0bf2929575e0ed83d4ab77027413951db8e26) (ReplayFast.packedGroup 6 0x18d44d6877910322f3c8e885d690331c4c462870d184630bc6188635135a1de40058b610d921ae424b88190ba92316556928d1846002c5b086c90d721c343cf94a9118a174c0079409093626b403196df15b52ab62e086c90d72175461984971559308e6118fcf17e630da8aecc31215310fca3a4fcf8eae5a52611c75700162d846118c371f9e30c422194749f9f1d5c32e87630c6a3014b598c2e9847002c5b0865d0ec2301456c90a897e71974a114b07960e26f2091c1232d8e26f205bc0b721412ab62d88aac97c7581c0314bcf8b6630ca091c12313712b6e3898ad922f1048e0058b610246555456c85ad8b8216b42ea8c328b5b16b42dc8afc95b31ae43868819aeae1e82404c00b28da2d82091c5c100b2002c5b0865d15b230c42218fcf0d3e446c60291db038607945f98be3179e05d40918b3d048e202407d82e92f160c7c40c88488247002c5b097791732048c56d8b7d01f60ba4a824adb816e52da56cc00b16c21c4c32e870d0ab21de48e6843715b2493c7f54ad98ab20164389871d0aa6183254dc00b16c21f8c83f884b05ba0c8454d82af17c63faca3545c18b8230cc2ea85c1186626ac4f48bb500162d8494688a9164255f4a1a8b990716051c60a49e9a51a05a44f48b21281228d6245956693d3002c5b0813b2ed522a605180630feb003c9a545c18b8216fc57545f38d724f722e0c6b90b4e4f7202cc059186617cc5cc85c102922c822e0cc3500b230cc2f98b990b0a1b2438e859d00162d8438986b90cba198432f87f500824614a76801b251a125c05b8b7d2f4617042ab84332839170656c85c115b51fd62f98b9900162d8438986c10d921c7459e87f50946133c26980a70316149ca368b7d0aa24bd408b817317691fd60058b6128da17cc5cc8c3500b230cc2c286c90e3a1674389865d0cbe2df4bd1899f1326185c2a88557185e10fc20945f380162d842f9867ba7ca2c822f9c0591866002c5b0957d02aa2ed202ccc3500162d8402c867b29be17ca33dc71f0e1a1c4c38e873500b230d40058b6122ba189c5da45f38c3e30c202ccc350cf628d461887f500162d84389871d0e3e1c3402c85830e6a550c59097790be62cf23fac5270a52062c61645f3986a197432f85f32a562af420c84ab185917ce61a84a3298622a42f9418b8cba197c9074059946a30c433d8c3500162d84389871d0cc251b42ea8c2316fa20542a8928d16425e8c07e87f513d2225c02c87e10386062c0cc8bce946b19ec0058b610e261c7438f870d29be1cd451a8bb522bb50d42ea93730ba528d60058b6129be28d45cc4c238916174a51ac13b0ba6122c590467b8cf630bc61a800b16c21c4c38e871f0e1a189430e8bb51862537c51a467b80162d8433d8bb5184655f45cc4c2380162d84389871d0e3e1c340908a358e6a2312508c0b52f46037a506c113016e457404e8172918b1b2435c934b0baa174c007928d093648bc031467b80162d8433d889581f22026a368b7c8cf730d4617809700162d840b6880710121fcc44a867b186252a4415c00b16c202c405b8b7d2f46506233dcc2f085619ec3fac5610acd19ee61a800b16c2149cbd194e916f90b0eaf08c048017002c161944714222c845da81511866550c0d5d4051355002e1618bb502a230cc0058c050e261c340d5863d262906ae30a81ab05862ed40a78c1502a230cc3fa8bf3012a002c602944714222c840808353118a458c05880bf186a2df4bd1938a858719ec0058c050e261c3499282c30cf6284459080a30d921c7435c8c3302ba05144158c151732125c1a986470b3a04c2161c67b14222c8405186c90d72308c3ee82c31866125c415467b94222c8405192d30fea2fcc0058c0502021c4c36086cb0e3e28d4611922702e642bc086811b17c609bc1858b7d18620914171946501662834421855b0cf528d65088b2101461fd40058c0501961c4c38f86610e1a489c0b990af077a043408d8be305aa2df497e8c310ef2066c1748763146928460a68159176a30541de800b0fea05045cc814d176a4d148868be302b630cc0ac8c1517e6301438986c10d961c7c611826f061609141718a0d0f7626f43d887c5186a28441c09162a21b489c857c6c10d96197433081bd215e44341d495baa68b056c619814d176a002c60287130e1a4c96325931598624c163bc91cb8ec626e2886c7130e3e05cc08695188feb1fd4590814d02b25e545da47f58016301432e8661014a4c14b9e8be3221a076c0de87f518465cbc8e5810d185e0b0c0b95305976a511c0a7920b18291fd60058c05019651dc5e782b5260a040432e866103b606f416e972f0fea1f8442497968feb0294389865d0e1a106cbb187f5006e30dc61791472a3d4c160058c050196074c0e78bf328ee2f3a969c00b180a198415782b505662f3c60a822f0339472e0058c05010a02640468093012e2fcc59e8b21176a5cf40208be304ae01ea432c1db04ae42ba3fac41b0856107cb9a8c308fbf00c40cc447b8cba070c0eb8c3708821a7a011c661259a0e24a06400b8016008c5da400b801602ac1e08c232d6a0b0e38986c10c8e53ec61a40238046002c0a681511642550c619407584b6477a011cb99288e050c3fa400b8016203c03a8be3058611ec5f981c710ca2ed407f91cb0486091c59e947f00462194b38402388f6)) (q (ReplayFast.packedGroup 6 0x2b24347866d159a2fa4b1b81bc824f002c3f48a0d0cbe049cabd945d153a185c23289050015185e38e87130a9a1c7c38687350d921b0403684cd0c2e30e461d8a851fc22ae230bc6171886311429485851575185e04693230fe2220455c94db0c2e312a54ec71d0e26153436486c100da13345cf8b9b173a2e8429486170ca22af254dc00b0c53197ca2e4127974a30fc3f48c47083e023438f870d0e261c7439a86c90d8201b42668a0d0cbe55eca2e8c4d18a218a454287f11102135c2328126950b0234976412798a2311c62686290ca2049a506c65f141a0fdc350c7e9173a028c389870d092231140a28b652af6044c3508c49087a541c508c7792d291a86621868d0d41283632e84a320f6129c4c6cb9b120a124461e814b028a305c5b194032af630ec389870d087a3104bab877b180e1d944dc49058cbe0fda3f4c65f08724f42243c06d00161b04364865d0fd2121c4c6804329d624124f4cc51187a14bc5c2498d801626344f2d69d28052636036800b0d821b2432e93fb120b133c83d890500b3016462384a7187d2416005957b0cba41ec38e87130a9a22542248ac08d27002cabd85a7157a5da43494449920a1122349c6cb0e3e1ae4562869306e60dec1b38a8513ca0d741e1823c920b2414294852b16fd241661d852f17052256086929e8d27197455f8ac50dae1e6447991130cca1a3434791551371121e3f4869300da002c38986c10d921c7432e8bc1169e121c2678bb920f612a45db957b177651442a685290cb22af23fec0bf27c5121e32f843927f60fc45de84870ff91fa600587e9105710e4a014809969e2ef43fec15b16251fa6349800b0ffa3f6440487e9102b15dca0147e98d921b0403684cd0cbe1904322940307ee530420d969d08ca4f8c05f8b4b17122dfc5c08b830206129c04687e890131b24360806d099a1c4c38e865f01b6500c1fb94c12af600bc019841b0aee11942a994b92ed2202440a8b65188614646224815a2aa0234253881516ce313c07b87e8902b036c296862d0b8e2b12404cb631876146461e47fd801655ec3fe47ff8cbe53023fec00b0fbb1f74a0147e98cba2b4434890ee8fbb10f45e18bbb0d431c4c38685ac8d27002c161c0b9058518b66298b850ebe14b4571458fa48a154a161d403035700cc0694127953a16dc5634059895212ac61c400b824e01645cc800b29be2d8202cc1ab1866016409f8bb480b3049c02c864f0585049e0d58c3300162d842c78127001e02e45cc813f0292052c5da8b21182a50d4055862c824f06ac0058b6118664d2c5da8127027e2e62093c1ab00162d849a58bb5024e30ca2c7c1ab0586196c02c42c383561ae436484971866002c5b0870d017a1e7c12f41ab80b206ac5da864b0fba163c1e08c048357002c5b081ab1732537c16145ad8eea43d2161c00b16c2163c16141ab80b206ac31e858f180a002c5b0813d2eae30522c7cc310e261c3418a93048357002c5b0946d186a163c0d5816916fa28443fe889b186a2df4bd18c3100b2185432e8659102a159c3ab87630ebe3014b598c368b1f06ac02c861500162d8432494a9185e20ac04b90fc8357002c44a8b60824710fc2bc40598246002c5b086c90e3a06ac02c8c330b4616b4093c00b0b1e2d8202cc127024601640058b610e261c342ca8b990d2652a43508bb5027a3054a6387788d4352a4389924f277d1a4e02c81230b2a2e640d5800b16c2003ca338b21027616b64628bb48357002c5b081ab176a044c2d6867b814605ca316c38900c516b602c81230b5a16545cc800b16c206ac5da8c2f024e1d5c38986c90d722c8424d8a0d0126051c5be8c15079218b49ff92d9185a5d5c2ed82cd083e30148bc973b01f62a6a316c3c72e7116b60058b6103562ed409186c90179163e0aa867a824f16b45da81270b1e26b22e0c2491051163e0058b61280a18e48ae42758916176a093c58f185a048c02c800b16c2049c13a9475295200bc2aa800f0d2509d62c78c2d024e002c5b0827500b21c4c38e85c1097a1844a3685528b831704617458f8b5a2ed409180592ebe4ffc21b8433186230dc617863717e5049e2d68bb5167a022413a89bd0246160c02c800b16c21b0436483fb0d42128c30184cd29d22df407c81271732163c61987e9186218b4b9547e9822e1f2e21f857e824f02d401f92ed1ff61fa400687ff024d1a863508c2f04ea016430883fb00162d84389871d101242a42a946a184ea016430885270b5a2ed409184a71312002c5b08631186651b42ca8b7d25ea2e622e0c5ad176a09d432e8b070d3630dc5f986310b8116b632e8577244e1a8461b847baf0226ca13ac12300b2002c5b087130d821ae432e870d0c0a1eec23d8bb5022605cc1e083bd2dbe09d43d08c37282643b44d6447b80b2048c302865d0cbe181c20c8c2d08f6016409186050c0e1f2c2d689950f9218cc2e0899a8f9719744d487c90c6626dc2e0c9e9186516b632e865f083230b423d800b16c253a45be852d1862045c2bf868f088630da23dc9b513320ff44c641238b82308c09187a900162d8435c870d118a2ed42d687910f4251b4bab8b7d180a03e423d87cb0c7230c493d92d88f971c4c38689ad0f961de448292d9108e0abc19048c58226551240cc3b90f75170661181230b821c4c36086b90e1a30bc4628c310f76) (q (ReplayFast.packedGroup 6 0x12f425c871f0e26219400f808500160fa436086cb0cba2b243e08365137a01ec12197330cc62f44a5e8bcd0cda21ac4b5881b072e06b2564c25b00f52a6e0058bd90cc63152508c4412edd186e30d80de90bf0f641ff482bac4e03723ffc0db003a008400584a3097a12e44f48c3d01be0f6430dc7f910ce0ffa2c2c095012e5e145688bf700821614a338bfa8b0b0254bc28ad1012e2fdc3ff8041214202c400e800b0a3a2d5c9f28b911056128c25e84b917fa2fd430d85850a5e217c06f482b95a24bfcbc247ff80824284bbf8b750ffa5d4a314c7130e1a1d843bb89b880db19840e181cd03362f5a005c00b2af6002c32f94c100d9185e389870d142101b600586170cbe517403642c38cc2514c96f911c80db01b4161882b0c5207443ff81c303aa2a6ca2a8223171e2d4254dc6cb0d7219845e3974528492a1604f8074858720ac3ff800b0c2e01b432f945d022a4c24161945903a22c5409d8b8c90571ffc005861700da197c542882b28ba0454593930902762e7a415ca850016185c32f8b6707ee12444158b26950b002c30b93fb00da05a49fe800b0cbe4d04005861727f601b4564861700164fec97487ff00da041c5708a9b15ba00a4440813b27f62b8c08a84dd15092b8e26e8b6495bb01b4083802911022b72570c61700164fec974806d020e197c01488811056517456ec00b27f613745924ac9810a2afca2f80412a2918a631482c385862cba314c00b0c52185a3ffc00b0c2e2b843ff806d15924fec974865f07ee11942488b27164a18dc04b8adc95c31c4c365871f0d72197433081c315c207540eb81d103962fb45e48bdf0332088ca3b946d292d2b860e1865d0cc2303c0e981c9039e2ffc5f58bdb037a51dca36972e858701b4005814d02762db41618ba68fff1ffc0368ac90016185c9fd92e9105601b4047800b02764fec32f940307ee00cc2328a8515bb00a444084dc950b2d949848b9c9057053403647ff80da002c30b93fb0ffe0534a2747ff80da002c30b93fb280600cc984813b2925185e005882b0c2d1fa6b9c96748d2307ac86046178016197c35c86170d9259f230bc06d00161fa430b8097012a2afc6228bf7008241cc0ab8c188c2f002c5429403005e3f643ff87e900da4f9c30b8691141b2e8409c8b688d2304fc0a88b4c8c2f2b5ca42871d25d25004389865d0ffa3c8c2a9928d0c2e28342e38ae10d221a3c072461795ae51040a8861695af312c0a88b66950b2b5c9848ad701b22a1403682c515b72b6c09f813d18392a1603687ff150a04fc5064a858e261ffc386877b150a26e256dcba102ae2e5256bd34900151ffe3ff800a95a302540478b18959b041c07c8b828c2f185c61e4ac9820e2b1e0828c0a957f025ca474abb8e261c7c32e8661037606f4133830c9573313ca4c8c40955b2f7cbbd8c02950b2e7c5d3876517252796571868f15b921e633092270335205632e978114b1049e2e396dc80e72ecc5d48865175605d4020809b169e1c4c38e86cb0e3e1c345b880c906260bb4905934717620b641ae880d056e521c1b78a2c80db01b4005812700e51f760f5905e8c3b1d844dc4127801620540058879024e55ec38986c10d921c7432f97690c821ee44de87ff22aa0fdc7ec91810a9a132443041278cbe18742bb812713ca0fc230ed57b0cbe1874a6087dc8c3b194438f809d0c3a1ffc02092ff230a01ec2fc8a8502620dfc8fd4a85850a455436086cb0d7226e4a0983c1078e09bc11c94592905187635c86c90c3928368aa8c5321ea312a4f2c6c90d7202ac9da498d87821eea482c635135923165f989ac90f704340b948799056002a430c65d031243a46268c550ebe5e0458147e7a82626b23eecb4922aa43d45a147978e261b041e187ba807700ec41446a18c8e2312349c7130cba1c34327869b239a1de2316c2fd2ec1187624e89048c2f312c2968b84890f1e5c5d8406d801601b4039d57b0fb901b6243806d00161b04364807313ca55ec9fd8fd9099a1f9c30b940328da15dc30a8641089201643494617801601b44f28fd90c2e1f9c36493fb0d821334389871d0e3e1c64386862d0c3a190435091608c3b002c9fd957b10c205045938b250c3a2cb2430c00b27f655ec5b28b6b16ce1876253861c8d431a844f287e707920434389871f244e03c41e383bd215e0c2a3f3cfd92af61c4c38e854d0c822052350c6a10286050458e46a1961a051c5ad462d964605045b14617801627949fd8b9d00da2e6c253861728051876294861d0d25185e5cd86c900164fec36084cd2af62e7c389871d005e00cca9994b90a9a2e94294869289af1c743898553187a18b4625407380da002c36086c90cba028c3f4807320f6423c26785fd024f4d240b940738016121c4c68487024e002c32f945d2af61c7436485a3141a24143508617083e023423286c90fd21b0403684cd0e261b2c35c865d0cc21c343ff9403006a15dc30a84d70f3e455443d8879150a21843f3941307960f043dd82730c2606ec29384052a122f9c002875f287e01ca542cad70b722b3230bc65f2982283448286a11896107c04684650cc2314c30b8a8503362f5c0e89403286a15dc5b48615153b040cae24617941a1b243f486c100da133430b8a85806a500a30bcba10e3a1b242d186cb0e3e5c1c30b812512c5185e629865d0cc2) (ReplayFast.packedGroup 6 0xd140c5941314de0b3c22446a1ae5e51ec3898a110e1a1dec9fc8a7d0d425d24a0989ad15420ba417283c317c12a86946865d21da2e22350ca690d422e2253ed72f28f60f0c5564a6980160fa4174973317d50d16389871d068a154a533c00b2eba146c3318b6c932b002c38687130ef65d744ca8a318cc6313a4cac00b0a361584a208a6e8c37016c091810b0122021c049807f17722e045a08bf710ca2f941e58c092e5e0ba46048c430e261ae438683c90f2e1de43d089bd0ec62bec53e405b82160244049807f0c362ee45fb83cb0e261c344ca84350216024c30d809117ee5dbc624805b0eee5e024cac10b0126186c03f8bb901222fdc1e59771021602440498bf7010e2d04432976700b7042c049809117ee021c5a0886517ca2e0400583e90d921ae424d865d18125cbc174805b14d1186e09180852a82186a350c00b07d2198cb9993ed05d22dca30dc43f02160244043807f010a2cdc5d687c1142221945d5976512062f0c5b887130cba1c345d7972f0eee0ba43b08a768247042c0488087012601fc00583e90d921ae432e81230c361a84327818b0c92190c5b88b37175a2edc5de8bc114222194297846d2eca127c55046a18122024c03f87130d822ee45fb8645188e1ee44de87b10786309230dc00b07d21b2435c86a10936186a350c7130e3a193c3218b370f82155a30dc5690ad6002c5fb974b15623122091c10b0126002c1f487130d921c7435c865d0cbe048c2a985510bfa2a6c20996b9093631248f28ab08247042c048808700fe002c30d8123132a28c43508b710c9a145c5c24a31801619745dd8b4317f2191c3268a1110ca11246258be708da2a824cac00b07d21c4c36086c90d72127c27085d10c9a18fc2e58bad0f7228444de915510c11a86048808700fe002c32e86a1166e2eb45db8a1110ca14b4bb283ef15411a8600586470c9a145c3508c508247042c049807f00160fa436486b909362ee45c08c43132a190409149959886002c28b8c448c37042c043809300160fa436486b90cba197c0c5841909362e045a08c43098a048e3508c46821701fc589810b1646048c2c28b25011a186c58545858c9e161230dc10b1646048c30d800b07d21b2435c865d0cbe1f0424d8b2501322c644ca8435082a15acba58ab1165d265600583e90d921ae43e0849b165a2c3c389871d164e1544350c52b00160fbc4bb461b80fe2c4c00593ff0c822c9c28b8b288b0b062c1a2c4332829048e0858b230cba197c0918b2d0b0a062c1a284188b0b042c5918123165a4ffc03f8b130cba197c2bb8413282a0d162628b25011a2c2a091c10b164601fc58980850e261c742ee81232a821542091c7130e3e1c6432e870d0aee379a085cb0f00161c4c38e83fb07b2042c58680b3068a17742978557024616143508b0b0956186a350c52f00160f6404291a10946186a2c2c52f0bba002c1ec87130e3a1c7c38687350c3626542f0899282472c3403f8b130016048c325851d16510d16085800b00fe2c4c1f48b2d0b0a0d14322975a8b0b002c1f4811b2eb50d1603f8b13010a05ca091d7590015042e587807f1626044c08585270a5e14b45968b270c8a0d14585808d02462c921a2c52700fe2c4c04286c90e3a5de45188b25068a02642d18b190f2e1832085c00b07b22c3c1f486c90d72042c24d8b25011a2c2cbbc8b11016a161459684a50c3516160468b0b01322c644328b1700fe2c4c587808500160d14594851708ce2c9c32283cb16365cbc31782e914cd0d1608994b8821701fc589834502162c2c1fd87130d821b2438e85dd0956155c2698ac0868b01fc589811300160f6458780852ef22c4405a861b094640b400583e90d921ae424f8b2929ae145c59342cf82264c02085c6a1165901fe010800b011e02242c2807f28be2c2c5088865165e2c5c3e08b2307b219b40858b0f068a2c4405a82cf1462100c268c4d1283128c63e08b230a4e14bc2968b2d164e190c21f9360859f01fc047810b161e0084a2f8089161616144328b1714222cbc3e08b230cda002c1ec80850e3e19743868b0d059e14b4593843f120651dc58d82d72e5e2c5415a82e914610d1600587c116460f64bbc9557161a2cb429782cf859e4412085c08f00fe0224585949500fe023c2c280891616219458b945f14222cbc3e08b230cda002c389871d0d961c7c32e8b1115ba042c5688b1d06c625ac1a28b1f04b653a4abf854d209e078455f4ad180fe023c2c2945f14222cbc568800a95bb023c03f80b695a3088c55fc663162902de5888139161901fe2c2809700fe2afcbc7886518322f9405b8ad10cc24b7c5e993e516ca521c104954c95a3025c03f8585157e5e3c60c813d173902de04b807f0cc2161496f8bd3157e21945f2817500825e3c00f8085101a02dc5c093470ffe0ba461283bf181102de3fe80b728c11ffe00f808505da4d1a03fc6610b0a4b7c044800b142201fc5a486631671186e00e80210c351f0625c8a9a80ff16143e0954300164f943fe8041214202c4508866125be01fc9f387ff15a2198c5a847ff8ffe2e12568c51d001501fe2c28041010a01fc142954c9593002c1f48bd10cda5cca3e0c0410b0a1f048664a9b8cba197ca9147c180821614508866125be021438986c1097a2a6c5688ac90f8253946154ad18cc2161496f80410946)))) (q (q (ReplayFast.packedGroup 6 0x16160ed83c306110b3e98580d2824f1d348bf412384364802039c3ab2de9007e2ed96e10ba9007600e8fb1094e3eaa00ec4ab09523e9a003c07f003a2dc4003801f00e6048c59994ed230a4a340938b7501322e0424594ef1709049e389865d0e1a07a41e582412e21048e00e808d01162e045088b7480e7007c03f801d16e2001c0398b81011a02645998b75230a4a345c487130cba1c341e58777010b43b44624073803e01fc00e8b71000e01cc24592c7251a176a039c01d170a007c02dc6b90e1a048a00fc07f003a2dc400380850d921c7402d801f0b0a191c326864f068a11242ce81271709007e00e8085000e01fc5b8805b003e2e2400583e90e261b2435c870d1702023459994ed092e192c2d68b8280b7002c1f486c90d721c34946943900d6174424b401f80fe00745b8800b07d21b2438e86b9003e192c322864f170a125c2ce825e803f01fc00e8b71000e002c1f487130d821b2438e86b90cba197c3498b81011a2ccca7684970c821544a9b84c925fd0076364871d0d721c3400e801f00b601cc2c2864728721934327859d08920b3c349c4410d250b3e386871d0e261de42a9812709ad048e3cf94ee80e7001c00f81232ace122c8c282cf00e6021403186c1091a1f0635c870d0f3e1a82167c007003e048cab3848b010a018c0078f2300b6007433092df14225cbca3d9541068a4d2c0c5899514d22dbc606814516b1048e00e80852a82048c946805b003e0074003871f0cc21c3416794ef18961f0496f8a1105a650d453347c1803a0b3c02d80850d721b2c11c871f0e1a5a9416a8878859f007c091800b251a016c00e8007045208bc16786a11896146c5b4811307120362350c5bf0b662baa167c34503161c4c364871f017a44342bb9227061e1fa41de82ce82474a3400f8275000d016e02d801d0232007c00380850d961ae409186a128b2034cbab8239001e079c81480648d43007400f81230c8e193c243c3c1090d048e04296b480b7007c0039567091617cc003801f2ace122c8c2801d00b60f2ca77807397f6022c5a2405b800e007cab3808500c61b04246801d0e261c7438685850c8e193c27084e70aa61ee434989bd0eea218200fc01d000e021400f812300e6016c00583e90e3a1b2c38f86b92e5a53b406496b507820f1cb86861b86ba04c2091c08500160fa4364871d0d72125c96394ed26064a342d1825f188a02345a24073803a001c04286c90e3a01cc9639303251a176c50a85d880e7007c00e80730246192c32086178786121e38986c10f7226f400583e9184e1ec4a1d8c4c82470074042812302e50b3e4ca8a691559048e039801d023658cc03ac6172bb501ce00f801d000e021438986c10d921c7438f87190cba1c3401080412e5a4614064928d25fe01ec03985d502e615dc2ca811b01ce379c264407380160fa438986c10d921ae432e865f2e1a192c32081312c32132420a803506fe51ba00fc007003a007c0398085001e1ae4364800b07d2019424b81130e26197438681730c961de434d95da80e7044c38f86610e1a5cb406a802125be0f24169401f803a001c00f972d00b70f2c010d473167602345fb401fa8b2007400380850d96003c1e383cb20710076003807f0e3a1b2c38f8661003a016c00f8bb9011a026459b8bad00822194b96918525be5e3c064820906c600849fa8bb12e5e5d049fc83731459007e03f805b003a001c042871d0e3e01cc00780c900ca018ca338bbd00ea2eb40458b370246121c22087dd003e090ca2b84e10b7a26aa00fc07f000e007402d8b8b00e61c7438f80c9010a003c0318075175a022c59b81231752121c1678bab02ea1f045db8209003e2ebc9fc978b268e206c40687fb25c2559415792d91775121e03f830180160fa4baa42cf8882077c82f8aba8247003ca338bbd045e121a03ac00b07d21984091407380fe001c00583e90cc20b3a02dc00727c6002c03f800700e62ee4aa1805b177901ce003807f003e02143308072803b001c03f801f010a198400e8301177201ce0468099166e2eb4b96977925be01d40394301800e007403f800b2a862ef49f1805b817214745a7401d800e01fc00583e90cc2007402d82cfae5a2cdc0458bad02474b7c5089754821712d454d405b803a01fc5c58007010a002c1f4871d0d961c7c35c800f0192018ca338bbd00b6042c96c843f2eaa5dbcb7d410b8016145c5dd405b80fe003ca338bbd010a018c117814b1761007603f80070e3a1c7c3308bb9011a026459b8bad00822194b96918525be5e3c0648209251a0074010c07f175221945d581750e3e1c3415782d325c220343ff83bf176500769fa972f27f25d0451b40078216048c02d8007012201fc5d680852d4a024400583e92df9001e30d810b010e01fc042800b07d22844167800705ba51ec1e58b71166e2f0c5d582ed1766096ca0d91df28b23f8a003c2cf0216021c03f800710ca0f2c59b4007859e186c508805b068a062c03f801d0042007c00586a107962eec5d59765176e0f642968403060221ac00394b08d430b3c03f83cb16e10b3e30d8a1100b60d140c5812300fe0214b97947b0d420b3c389870d0ef629f45d742cfae5e51ec3898a110e1a1dec1a2818b059e504c32e8a7714de2b2455c4a7d8cba2eec5e197650eca29da167d4772e5e1c4c508870d0ef6) (q (ReplayFast.packedGroup 6 0x1e8435c87a315c61e248e8829f05aa476c92c877d259a079434f801503550a7e38b829f259a45e28edd1d1295216b408b80150e8a066485d80350c9615e28e8c33726d60b442d6924ea38728fc1cb8a329d6733746df814d1d6546ce1cb8958a3071d0c34f51619efa36fc28d8f8c90eb21d44e8515d805e00d4148515992b244ee1cd892ea2434a6c5475011841a247a35ac36f0d69179e8418a948bbf179c4d385df1339179e2f385e313253e663a296650ee93e267cc8f890c4e3ab27ccc6230c763aca4efc397126927261cc839512bd21d61cb839510e92716346866691631b6c89d42bd831a0af243ac9e32056271236ccae3122113c63c389c913a2277c4ee82970e7a13ec80884f08bd34fa42f485e713091ace14b86d921f60fbc4588875201a1acc1a34eb79d6e18e431d8f989d6f3ae431a8eb6a22b107489e46b583e21b8435a510d84ca4564369510ba50a2282877d46d21dd3bae7758f45056a36d287ed6991b6943be99090cb21a143b614f8198a1d3020c0408011005a06e2870c4d9064e1dda86cc3b1263d434e1d38ba4a1a30a6c19382d6a177066419996bea00707e480150af9b7e0ad477650a39b02054c63950918f461e9438892b6a11f0e048c15083921226f283ec5cd26f93a161ba846504123a149639582a0f700cc90b505f83ca07ac16b4b1f872a2c7a827c29711b5412e376925a87c30f841fa46b183ea1ac2824c1e703c608da816c7dd05a60a7c0dc502781221f8280ad4cf2ac920ae04c84dc80f303f42b3910b00f11fde35e86c509025314a9447dd85360b4a001c1d50fb900060e387f70fd601bc00080031055402e08b950c9fff0e6495e4ffb879e07841694fe1824a48327edca3f0cce27627e7c38112d93eae1c0838b147d1aae37686aa9107220c41a80cf05764dec2904fa787023fca7cbc5dd0e4d37560ec96209a8350d49638c7887cf11541f34d3d80d201ac00792909a770e9c92693a09a431d043bc4c55814e13ba627c0430259313621c84ee98831b849534c3fa0de56f261cc78109f647848994a038736280a61bc7452c1930d62fb8654986703ec1728c192a06412a618c6f51815299638b87789407069450141fb847a07ec0fc812c941f283c1cd839914c930be3c5967694073de48518a02985b1c0437c81ba98570ed4b074c25a93a1e82611c43f21b1306607d80dc982f04948134c158f023f6a5f0c4d917c104d60a78134981f1e14b6a47e981161fa255fc6df157d2c7e14b8b1e98171cdcab84a818db62a02604c5bf2591301e38d85ac980b1e3c86840738e9601ca40fc1f1103d0ae61b482b887c71b141f14c038cc24ce2177c39505dd217e1b4969e901b0284988445f883a217a1c1c29d0705014e22f80528583095c40641c5838a0b02516c60514592e963a596f488a3140c2284aef8e9a2bba283c29b2241102628384088a47181c29142a7875a2e92075c2a701d52fe626c921497ef13649034bf589b24e4a169c4d905a50b6626c82d885ab136416a472b89b21caa5f9c4d928152fb608a81170ef92fae1d48289035e09b25f2c1f52b612f8614d95ac97bf1364acf4bd78716568a5e9c7812a5d2f460e694b4979f013c8244bc98f0a40525dac0192b5d0aee14b82ba8ebb1e143ae4bab8f1a565a5d4c0fd2ab52ac6558800a974f171c8fa4ba583ea434a5cec44303d243e25ccc2cd29552e4e0e993cc97230bf48eb4b8f844a553252fc0f7016614bc002944a93ff297c91f8d9113fd030e189830b018643825c6d65f0fa12e2639287a6970716ec1f78fae9703071c8e187e896ff1c24387855296fb11a47604af58dc64b72553c8d3270643ea181c3030e451fb626384c10da50b5e26c82d68b9314fc91845b78ac226b42ad899885eb043ca5782f501da03c42a5935487ff41f4805407180e22bd42db8ab680e3172455340058fda219c038800507fd2dd608082b506311f8e04987e296e7034c00b802d006a553cace4b6f805e00b43514b61861249e41864b5b8b8e26925accf971a72129c7cd45f18be2264a0b6c1050c4e05b22d6c1170b592d360e482e9063e540c0714b4b8492091c7894b499a4e34841228d38967b0a14939826d2106406a1c1c4d907060b4a59dc08b0122319259cc9b112ae0e5c4b4407981fa037a029c20100f2014a592c6e5046e08f40bc819a920700dc48181e90eed2c8e056805112061dda553c5b9154d2c8635b86c7047d2c7e1b69270963b1b4424d4b1b8dfe2c3a58cc7c913711636280858c962f1d341d89114962b2c5431a86391b0d2c566ea863b1b112c3e3a683ab0f752c360a68139192109360f9824c961718e44d64b07834a3de200ec01d1a7a35042528d3a8d6b1e1435a4b03856e0ad46664afb89b23ffa575c7250f412b8e392928e95c3033cafa4add8b621b748d988d295a31364564c3370eed2afe1cb83712ee92aee39c909094d329a424f4aad831a560a550cd891962050471e4a9b8c7a1ee22c4d3db0b1129f66c594371c7d29de76096171b1529be1ba81252d3d1dfe3bf8ed494d3114c2794a6798e235fc09d8d68946f04146d64a2d8e964bca4cac27721b606f243cc6df2ee521ae2098556903f199c1b4881e90cb15ac93e480d813e59fa3ffc1df086e19f434f47e9848e09ea3eec42d2375105e85d91fd082d16b696c84d929b9) (ReplayFast.packedGroup 6 0x1314ad342bb8a5a1344ab04215a6aa4e9a0d5c11b0af10636bbb8958830300c4b5d4133857608541d581ab07261acc099874122f21a3439287790ab211bc1c5838106ce2b8c3338181234a0d340c684f1069613ec2f3434d8ab21d048fe85dd031a0d2c2d984fb024a2a9c441886f0b110d2e4f389dd09f2179a0c6c1f1031a294c1a5893a83031c940d5838108de0aec815874102661de48bc91dd042a0eac1a68ae307164b64807857900624f7c37c91fd03021e7c3718fef00d60f92333c72503560e0423782bb20561d04099877922f2477410a83ab069a2b8c1c592d9232222f47f7900f0af201ac01893df0df247f40c083e5a28225f21a6c789026257a445e9659082215e49f093df04c21be48df93bc83031d0439287890f3a2a6c2bc93e1069a182c2e984530da60604391869f07ca143c00a800f040d0d362c885930e460604369421582660aec3a091dd0e4a1de4815846f15c6563c3de86b7246618f480785790062046cb74418d83e20a5c36d818d11622a04333900d11760d34411814104290aee15d86d88bcf17148c942bb8bce0a5c3c382bb08de06ac1b38ae30e4a033c41d91170d1a2a0441a89fa9077274c8e98a6f232229ca41ac0cf150227ac27c873711962344889888921f630244f0953113e9179e15d846f03560e2c1c08ae30e4a298c7d58a8b13b2445c3468fdb203a22e454188892a62302454742bb88de06ac1c5838106ce2b8c91b82bb0bce3eac54589d90f061ce427c82bd91ae20d415e42bb83560e2c237836715c60aec52e89cd149a07c427c8aba857706ac1c0838b246e11bc1b38ae3057627ac4f18853106f20dc15e42bb857626f2383c5cd233d0aee57181ab06ce13e455d81f1123104ce23781ab07160d9c5718725062a0cb41dc89150b4e26c43c3870710760a6415d8a5d149a0e5c39c84f90266294c2e6919114ae29142ad961285770aec41a900d11c2278e4f5957915cd238614c84f90e7e278a41dc5a714f6274c5368a33057607c414b883b11c222245398c090b9a29d2383d02b21b6256492587071446296415d942114a91c1e14c878705de287450382bb09f21c1a4f1c78711ad275e39d855b09f222361fe88d9111a422a470c125069a216447049d59ad638e40a68c96936306acbab83b9065a11bc1c58381136240acac790db24521bac37f8a3f12d6033c5318a8b246e284c9258a87034a13e41fe8b5529a926c60d5838b070228fc0d5836707020e2c2378315065a298c2f38a8b246e1ce43c184f92d4d245648a89b093a3033c0c68d96936306ac57197570e4a1e7c37183b9078e3764ad089d10b8a26c24e8cebb1b9604e473742ad80220ab24d8c7250f3e1b8c4be4915865a1c943cf86b703560ee4ac7891492d316fc84a4943928625a494e8916933f26844bcc12512d924560d58381119f221c4de48b7abfa25ca456c20d1231221e8d9896c90eb04fc09c8de090e312d425d868a90df28bc14c8a3890cb050409d8d809083027c01b45dfad6225a22ddc5df133e26c2292c5251d4a18d475145258c7618e47ae45118a2233ec63e8145193d14462888e7f02b635ca288c14102923782238c4530df613320c0c181040e0ab600782ac88df06ac1c5852510ca24ec432846f0a4a14443a281ab07162b8c39286e10b763fbc1f7887515523eac52e805d108211c49538a531fd2180cad0862319d52106438886f115a4034420961490eb185427583ef00161e247d58a4900ba1e1c0f884d5119e339c5c186eb00d21e74a6248658a224074292897c88df14940d5838b07022b8c43a846f13ae28f2237c1ab07160e0449c886503560e042378295129d11be3a285110e4a4464346856b0ef20c540d5836708dd21d629285110e8a06ac1b3872510ea219488c856b0d1a1de418a83b9078e2e9445b8887052e11ba45bc5cd1869221e0f881ab07160e041b3893b14ba294c8e1834a90eb06ac1c588751285220e2d9888290eb14944bc85109073077c01b45258a4a1b660d5838b128d149629286b39f9e06aa292c6e32466169c39291910e8a06ac1b38883134114463a281ab06ce2b8c39291f5107224542888ae313ea06ac28887450e4a3fbc8fa86d90b8a033c57183ef07161e24005961d1b9e174c41c852513a61acc1c983972cba27ea359c1ab07161e2439283ef001658741b38dc307720ef48bc8d830d1a18ec359483983560e0490b45118a4a2b8c8fa874503560e041b38725234a44642b58fef0d1a1de418a83b92eae2e9428889cf13aa0a5487d88b7256914460678787052e0aec41c8835222643ec4f189d110ea1ce46e48dc30a22235a292d1f50e4a2b8c0d58381222e1a34487874506ce1494443911321f6483a292d1f5019e1c9457181ab070249f42ac890f0e8a0d9c292920f8db224568c886e32466169c48a45258b8a0fbc2924915922a220e14b84fb024a504444151f583560e2c907484190821a3488b8a32972704145c950b3a166453a0d5d21523ea40740d5521795c6243a90acae31231483e571890a835706ac4a3520d819e217a7fecffd2ba5481e0bd819ca3eb1c948c3897ca3b705640a98d8ca1fb13942718036a1671d142a78f990eea103c8e6499fad0e267a851d0b31b993aae8518cab1d5605646c050a3a1fa053c8514fc58c7618e47e2429f8be2261a0d5c3370e4a))) (q (ReplayFast.packedGroup 6 0x39fc09d8ed2a4e7401490083649ff7307409e8ba0991b0d641db4c7583c249ca634d54d1ded2df65be8cb291d331d40aa8dd091c323844748c69191a056c6b04c69829205146344fdb9fb63fec6c34fdb9fb605340a88cf0a4f30dcc1b7891c81a303441865273a1da067a632cd0718ca050468b51c3828a470a938c01102fa40e292dd00524020d82926c1e3119548fea0f934aa46b02e495f44ab89563eea76ac33707ad2d6e2d98b5a959f16cc56748b1811a22c267ec3a706fe488a1ffccfd1daa0ffc6c750a184760e441eb4ee98f7a1efc38b9296954f0794ad44087954e021a255c4ab1a8d3266850813b027231ba63bcc771ada326471d4c779dd2326409d8c769dd33ba46c3522b887e12621c1d36d070548a637390530261485e0de83b503754856a3895c0a41f1c349f08776a40f165490951f58552006a8eec18107ad3a6e0ae8157028a38da24ed0db076a3a6a22ac4990dc6127422a83f49bfb017c6fe8c66a3a705f40dc4e3188ae48aa633c6e704421b4a485c94b12160dc449c4b0d961a38c2474c8e911c204fc0aa8c66954f025455351c7a65601046fe51c382b6057464a4b83828205140a18cda847b1b9c11e4abb97062aea358c6b126de08ea8dfc3ad052144b68b995c284b7096c84e4a7d94fa44b2831cee520c63ac2481c0a51205370609e81391b8146ce1da8b60932b0ed43808994a33f019411a94c49e4f0f14b194a7d94fa3c9c6c351798452570a27ac43f09e92d2e09985da94fb2d2c89648e191c229f2896ce791bae04e47644b65a88a2d925a5c151027e35b234cc699006d2d265a58b49225a3ce28b3cdd719e2050473c415782a2055c09f8d68987f2fdc61f50e1ab324292845c4990876422a000c0fb00012c7635f8b1ca12b55ec24b508b8932004c1fa50898e265312772cee52116336c09d8e6682bf052c0af8c8c9dcb04f40ab90889bc7454c2d24cfd9dca378c0a68cfc996f58041d04c7fa12a32da636cc7f22ce35d2586d0e1161a04ec6365167829a328266fce6b1b82050466f4c998272053464c4ee39dc6341a24bc6b90d92125a8a0c6b90d92127a876c2d521da0b42896c24b1df5447e2ca85d6a23310ecb8681309bfb1c7c38e8dfca1f7050c71f4f27828a38ea76ed31b099d00061748000985b00d46164d25805e00ac2be4c2d806215f21f0c43b07c108ae0bb8c2c843308ac10c4bff97fe349476e81d11e4d23864748d71027631ea465c11d068114e64708539119659446b050e1961a3592850cc93029a359a84ad5cd19be05346e04fe3806a4cda63fc139027631fa05bcfe316265d3405b508b82aa04fc64a508982a63272831ccb3028e38fa7fdccaf02b63b227f7cbbd1762052c5c54b4b96962d227f4d3ff07c93f6e63b81551bad3f3e0a6815119d93f16008819a9eaf1ae4365823e9e9f078498682db25ed3c3e10d822d0da53c1635c86cb04793c0e40e80649b7336e409c8e629dff1af491a4efd8d6e5a3277bceff1dee3bf4634815f1b153bfe77f8153029e055c63d4effabca05440aa8c709dfb05748318cb29def32a48318d7e996f3ad46c78159196d08c66c78cb70282390a10ec21d04613ba60a08cae9dcf1b9c24e4ee582a2055463f4ee3829a054463243ff82b632da152c2a507fd05e60bc819c9d371c048e44e0d9c1a3d141768efe9c1f08cca504d19921e0db448e4d0383364c3468c4bff9a4a340a5e3c00b17fe198c5e34e059c0a3d3c70f82e91e1d381674d8e0f05c6381274dc2e505da3c0a746c2e505da3c1271cc2e505da3a326ffc6bf2e092d863a68b609bfb03248504def899e132c22d84149b8712ac7ab4b83812a2e0a6c0c2e31bdd2aee5c18099157534960ea81cd03a628bc7744d03945e340a68dd207033a34663308722945f0b6c5174d03839e075c7714ce783b600da15bcc971bfa0adc7064c9785660ad46ff4c638c4e3f12537c1d714dd28de2378a3698bb1eec3064b5583c2079c168408796aa34640438ca4986b30d462e8093011a316262eccaf010e346a61ac08f012e02246314c338e8e4382604c09b006d2e0e74d92eb1a492d56047808918b92d36221857e94d329a427a4ae78d761b3424e4a8181fe2a02571c20122ce09c255dc08b1a3510c62188036954f022c0488c589503040c07b8df694e703e40838d5a94df10bca3c4a6d848a09246814a67816a30ca531c3cb05a64b7c11280112a49297e1998ffa94ab1e2c3c6860c949b1ae4364849a9493129c991935308bd28e665881471c7928ce5198f25039a3b9a519c1cf03a63b82517ca2f146607540e38f06946728bc77b81cb1e4d28be0e481d703a63bf24f5ce9503923a9a4f3c2b3056e3b924f1c1d72c61274e0e7933a908b095c407c1db0371063e0e782e52936210c42287f3101e063c06e49b1aa060c6248ac9510736249a473c05d1235238629c815311cd235e3a785529197050c0a38c688a7344b45334001848e0002181c539060522ee2558a5e917303ec5a648b1883e129452f4883a44e0f5a377c6ef26f121be19b83d090771c043dd48358a02471c8634823814a5c623eac60129cd1b661c090008d6715ac88f4667823202acad245e78b6258d484491b089e31b4436385fb0fa9087e10f84d182f2065a237c103020e04246be43e58d921b04266434da6661f6a1a5c09d294e) (q (ReplayFast.packedGroup 6 0x60e4b4835b03061e3482785a30b421c3c38a815729ba00cc015907b09e612ec24285bf20c51216246806286b7060c0ab89690f1a413c2d185a10e1e1c54a6e8033005641ec27986e7097640da0c1c18306b612144b4435b8e5225a40c1835b090b56dc242435ba09e060c1ad86191f96427c7938485abc23bda1adc183160a0cdc9168d1b1a290956371964683db07b44ec8375147d060e4b481830e5256dc77b9309286245b483d4183830625a2128d30918d1060e1e88cc1179e413c3c683d7015a186482085991f9618440c1828904a2095437484df094227220c1c0ad209e3b4c14883b7191a07840ed812b02520d6c8678183003612141f34cc187a20ea45e783d703023302827c45708ba13aa5e7cbcf07a12a261b58a889f9712ec3084bcf92d21e347e586e70c320f5c30884bb179e02b414684df017e02e408f80369f9741ec58283d71f1701443be4f27814e4c0a37bc02f0ded3c2e97089bc9dc713649bb4cc180a227263be8b04926b24d44e48972990f334464382e9198126667a38f0b05d238624b2c965133129be0848a6e9db70cb43be4ed3a2ba4cd2758d24f0e2e3fc2751c1dd23a539c61958329006d285eb7f89708fb31f6450b4ce599ca26fa720c6391895372e99e804329193636a1895a11ded35ce3c3904e9a3b46bc14d832724ea1d1cb5146198c32347219dc33b22b534766b9861f0c4e3b3230cc6191a3935ce7e586391da5347631586331d9d346e31586331d5d34567c586391d613446491834f124933964b8800d12b92efe7388dcd0282339209bcea324ba04da595cbbf02762caa682cee31a3932fe6618d9d029a3a5264fcdcb1cde05046714c5b8756436c8d995d706112a3e57f8a8f001a29d2400c8011b1a32d40a08e4089ab2ad426a8ad496a32d4462d4c6183aa07340e38eda98b73184122824918b5318665f8c6096a3237c0a08a6d94da09141248d1094db34541238e4a91bf29b46cd82471a0920064008d73027631f2400c14d0272327a379c0a109e5178e20f84251f5111f623e8e9d012232ca23ec095011e3322181c1172ccd03de21d922a80db04cc03683030e3a1c64386874506fa0dfc68d92d901ee295c95180cf16a103de181806d0d824e844de87c50d5901b603683030d825954400406d8ade0c0ca0183670ab201b457e8a8f15d21b5c27d85b10f3223c4442852115fa2ba42d8800b07de2aac2ea84972282033c0928a5717420e24adb406d88fa082418186c107123c9c2ea86a125b22fec5b4806d01ee31448ce86f3137903de005853f0a76001c5c28c3d01ee445223ec3031e4e0c0c36085d50d420e445fd8337181a074c23e958f231e0eac46f89ba88fb002c29389bd0bc6314429f853b0c1e001c5c28c3d094603ec20e847d08bd1bce3e286f2a5c325b41cc892ea5bb0a5460a4b1f8dae2c7a8adc339006d0c0e400915b06054afe36b96ec86072aa409985590bb659cc181837d257d0c0e09983031375456e3568801155215648ad837d074e597495fd2dd1355456e55481330e8a15bc1818605265e456cb2e91fd2bd20eaca5692be8607171c4d58aa9205604cc3a2855906060e2496ec947131616a44d04303872213641818aef11bf25644b68919125e26841ca812511bd00ee124803a9fcf3f9c7ff5247833623de00896ac900326f492386ad826626ea0b1c29702c62004402900d11ee1ab22f1c5e313414b4e4be84d513151a16bbe8bc284bb1a14435425184a20974369510589f62e9a4efc9df07362492751c6bb0d9a126a238c40f08e13a461c685da9ac3441406f80b51ac137d609985d4917337d475188b91d214afe20992bea593114c8a943038a7e0c0a1a8c351076d0c0e18187bca57f155c28285d4a57b02d4a0c52b78146550295ac0bf257d4a9e2828ff6a5370fd4534527dac160c32181c74b0f160444181520f86fe3c8a181d355060603b2061c72101853ff6389920e946f03fc51b49d38202274a2d7c5af1ff9277e1ca89de8be317bc2f84b75839e2dd23f4c1c70fd118a618a86288b0b0ca42c24a2b809628aa91fc0a3247d3fa67f48bfe986f044c33d4a7381fe29ca3fbc6cd0fed301e2b58c3688b71c54603422b83b208aa204c45b08112c8e21f8b2289af455426b40038132000a830c78520c149a63a7964ea3ef0d4c1ea51939a0204c287dc13f02762ca2633d4c518cd415e37186d2a07b13ec8c94fcf9ba239d40a08cec9f7302ac2794fb18e12598a703d4d924d63c0a5ffc6c90d82133a517ca2f17fd34063c7926898b331640ad8d0099e70b941718e06997f091c65f4cebac36454c2d0476788861d9c2be4c6798ce018a567c3091072445a4c0c5c70b8a260254cc7032d2e554a53fc5c7159d11ae2358fc919f611a47dc4a2b84c6415a507ca0f14562a641ca8a7e9457283c51548e99f9e23a2117c22f207a00b40cc43eba5fe51fca76918508a60faa236c65f0cba1b24360960888d711ac675846719e511ae235846d1f613a6e35b86bf04dd362e9e491f7061535fe93e8d7f027e055464f4d7f9c82052465a4287850e0a0c01b41579afe3a6c0ab8d8b027a35c20abc1570296358274dcd7f1d36053c87d4d7fa53635fc0ab8dbca5373a6c75881391ccd21d694d88751c8205146c6487590ea05446b9529b9cfe378409c8ed2a52f50f45e0527d99f6) (ReplayFast.packedGroup 6 0x383a540ca81227a35ea540d13d1d310d5e3c78356826f2934680813694e729cc5404a89849246ea525c6c91b6d28ee51d8a891495328e98191c52b4131ae6358ca2846b088411a86d29be31c24387855099b7023425492ec998b336c6628e669b5f3d246d781431cb936367e18dd70a363eba6c0cded1a2e39540008e4e9ac756fc6b18149028a31ba6b1cc9302b6359a654cf391a723d4c71180011e25057e8318ee502be32a2574c5bf0b662ba26a7c42b083e3ef2573cae704bd12ae25584a50952350a540ca811b1a03f46a74c8f8eca590251bca371be23f1c2148fac98f3323c63c813b1add323e0a68139193531ae6478c6b0276358a647c14d0272323a6bdcd7b1c6535b66b68d809b13362476384271d79362621584251d7d28de2158eac88df28dc2378d889d5f406c76e4d939d5e364c7324e6d9b92050c7364d899d4a04040828d889d5b10942168fb69c9b1a648e04df1884e10bc7d94deb83aa59026dcc5710ade00da34cc6970d3133667328cd9028236ea6c0cdb91d59321e643813b1cda39341768dea939f36046f8437586d60dd44e75265a8fa2ec26e0cdc12501364e09d8cd89afb359c09e8d7c93cf279c6c982b11b55347e1248d1e9af7050c6bd4e3b828e32ba0bbc17724e1370645a95949b0f4a3493244d589aa2bfa6b6cd87027a053c6b64d879c76050c6c34d759aea3702786cf0d1ee6092c69a4e9fa51a572272bce571b5204e474f52f181b2035c96c80e6a5d7010c77b52e98856159a936d26d14ad292e51d8a4aa54b022c5c052759e92395c0a28da8a4cb07e43728efd1dfe1b4a70ecf8d0a5a3872921d3c51a4536867348dbf02823372091c0a502464d3a662c1411b7905fe3a68309061a05fc615488f9b4233140a08e508a6b05046ed44f78e4213dc1fe873b111e230429a45a98ac216a276fc7c714b91b866ed8ecd029a33d2286d43101ae14347fb447386de07c402e86e108e528060ac8f8c8fb31f641bc8373140127b6ac9819a9397272c4f64e9d8f8a296a70cc5290a5e386266acedf1f45332e6d88cd502b63d9a664cccb1b4d329614f85ef158317b45604c91994a33240aa813f1921332672a813b199132967198e9d02923292891d5d12246055409f8c92a247490c71a4ea7a24636bc753814d19a5448e891815102aa31ba921c149194d48ae9818f271a4a19627c1cf8310c9335ea188ef6907f23841a98dd88ddb1ec475542f1834a0e6c37682950e6e335c46c94d5107e14bc1784167a54a059c1f4970a93970de41bd89ca99af1bd41cd829524865aba15ec3750579320e6418cd6a3b754fc3be4a4f8dba2fc24f6ca4f06ea27b237ec6fd04e547161479728900f220426d416d900e05b28bac29b05ad3e0e3d88800880f1bec20386972c550cee26c833b0ef13dfe1c491731da93de688487748b1b0a5c09285b906e6140439891151ef247142c644ad849612b2561c787052e4bc23e1c7c31585385e7c18f7f0a56385a877c4d924b247b476a857522e53de647887810a02236a65ac36b11c928ee1bc8373147520d61969363196a43ba2f5c5010e6217ac1fe9175106a228c461875f1fb914d629a8f78845708ac16b51d38dce383c24d4c0f852a303a5e9c73f17a546be372919f8ba61e928b6c08d2a964bb2607c7b3181e23fa8add5b90625445614b95f2a15f1d7c3b08f509fcf13e49894f4ba62619c2764d3670d3e40fc22084ca996b0e245f04c99993232d275ac8e91d8935d66ba813d0286363a6bacd75029e390a6e0ce6b1b823ad2678cec91cf204ec6784c3f8f1e30fa506ca0d17793acea308bb091cb0e647f388e49957045cb034c738ed60f52596cbc116d6053459649d5a15e3d2a432c9d510ca32ac09c8c72996b35f465381411c6931f675991db196a053c63e50cf9daa4b62000c08b0001427e84280769997332c0ad8f42a0eb3e4c3b08f4aa06f10d42bc4fcb89b20b547c5c7170eed3dee38787150eed3b4672f8db50282335a767cccd1b52050472b4ecbaa3626b2633cc67233e01aa633c49518cd3b0e22181aa9c6f0d941c84cc796a2331a6dbc78d0d7a1b1422b95c8830b061483a4d8d94e62a046c44a4d80160fa45264d19a74a168a65cc1e3032d318e0199546960731c45818cb89263576491e490b9a2224c23d3c7a712151dee31c877a983307d49f547a798c61e9a485cc631d9e188c763436986d2242a5d5c7470ef21c44187480d887a20e2127c29b05a905f60be824f040d131e26395348fbf203400992648ed31dbc3b487228f4f18d430f8eca8ef718d471d45bb85ca30621bbc63b1ced0da668c836906ee25c20c1c1830e1a1ae43d3877b0d4216ec3068c508ef7060c36586c90d721b045d587d10c22002c1f4877b0fbe125cadb91408fbf1f4438f871d0cc259e477b8d8d2bc24c243ef82d28ef71f4400583e90e1a1ae43d387130d961c7c6db84972282018426f87fd27ca2c1419f8ff1023e1dec7c5940d047136de3e8871f0e1a1c4c35c87a71b962c147f8833727de4c221e6c3a5050a47ec1e688b5046d346e1b8891695db2bb47bd4183830626aa68ac9af06e60de451e4ca99952052471b4cc18e8e50a2634c031253d2bb657685170a3236da0c1c1830c312f3e10b8c749393089463a47ef90ba1fba0c1c1830c1913ce053956724024c5a1adced11d85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c429c96b50782089ca7f8753026a436c3dd8b6f1dfa26e40f68cdf0ebe536466c4135826214e404e80ab244e183c5828b25026a3f1a2c6d3f503f9124619494ff0ea60c4e615831283fb017c09884910bbe163457f91bb03fa0ef486d8b6f15312c2e3b087631cfa050467c4a99a9b249a20fecc990c3a1bdc1184135826a3c2c467805304e62a640fe80eb20112bfe0988c6f0dee2a564dc81ed0ec2337a2c6c58d0bbd239e473897e85df24bc4d982ef12d929a63c483d50f6a41bcbaa92d928262c2c45745df94d255042bb92270bbe49c2534c49107ae0e442ef813100be46ec1ea83ab193226e40c68959069e3eaa3f4c6e30f421c243878553096a3f64b2945df8922017c09896a507ae0f541c887e90f6a1154534912325b2177c4b4907b01b1177e09889ad0bbe1d8c09f8e7a94d304c402f96a507ae12441c883d50fd21ed42e984558f125a947f586e301ae036496c801700662a3cb0e879b07ea29a422a4a8f949a0d142db88af97762e7c09d8b268fd35a941ea839309220f5c7f5805f0c1e183438d92d911ae1fa4441c9b313722a3c54a875315fe3b2c81d47e98c1a3fac38d860f07224b643c486e308a6035c06c8017001e00cc1fa849f09361e6c1a288af1f651b6e09885d511c118a65508763135a18e43f4458d80560362248c05f03ef07bca80413f827e326c0aa8e3c827f04fc0a48cb083df0e344418b24826b1c0c785405fa376017c09a81f707721244113969315520ee486d9185005a127457481ee892304d40fb83b900be0e448dd878b00c6480403580110dc6542c24890890f75124686d80112b72461437f849115d215965a4892e8923169c0f7c92f123225b44d089b313161b6c0f7812520c1120682a841283ef04d42c691bb03ee489c2bb80a3077a550423fd0db0d4649a2164c125134507de02f858d03ee0b2403543eb9232251c4b689b9089a25620fbd1bb07aa1edc02f8135072216343c586e303ee17cca6282c900c507de02f813523760f541d687b7075616343c58131090207dc164d4d90dee49a20fbd18500c6319c008865d16ae070434d89b9282634449ff92bb0c525cdc4d9413580be16348dd8131026a490c0b5c78b07a6055c1d587b7044e4804035934f0e1a3acc8c38368826b1e2c1eb83cf258e54943db81350dc6461c38694c4826b028c90092c72a820da42ea94ef183a11fc576405f8b1a46ec3c58131041254041f5838d251e4a3439486e5054e1c3c38885d30922122c240806100be0b24b5a83d31ada2aec1d587b71cb21b4c8e98d7503ee3a8c4dc842d13563b3c08796c506823e140e18135227a05ac2b28d77028638f2767cd6d1aea10b455d80c900360f9ca268a731f0a3b3c09a42c9aa021ca41c6858d07ae489c2bb82c924e31a94934c9b9128e033c6d9524381465ad28e2c1310baa055a2c6ce35186e16341c6928f293e0f5a2c6d3f5238a30dc8dd83d50f6e490c96c85d7186e16346c78aa909d5490e110878b0baa4b6461b8feb1b1e4c5c1a2858ca38b30dc9fa83d6a38326ac6c18ddf937236ce6d987631bbd46ee4d589b90f8e26f28dbc38d1609452e00780d69c631a6c23d8d748b1b16344dc4a55845a029452a95c91c623c3a5abcb572ea62eb22c6c9970b1a26ea068cb6100620342878c6a11419418e07780f1002a03049c74ecf98c244f22c6c94712da16344d04c6f98de3b3a7fccf0b03da44ba7e3c1ed1da1235e20788d684cb09943f64fb792165c0c1cd8399129d3ece4dc8959137a00344b64faf89861c0c2a98753076d3eb60c689469a3f347c9214f7da51a1b9480d94c4956b2acc0c48ab49e930ee477b4eef885643c49744edf8f361e7409b85d29b1f25a44d54d8393721f1cad54d779b0635dc3318d8e9cb307ac3528033068136ce6d6875f1b65395e72c8dab02863d126bec69b1aea26e43b08d7d1cad36beadb91b72b411c963a2872515d601b43bc485990b25a126b3c75324f9052e6d79275029605746b34e878ec6159a742c75f1e9938367fc8e8c9bd71d7c6f54af39b6a397c0a28f7292f704cc4bd8af313552aae4dc87c72546295c4fa8e85155538064dc81ed152a4a8c9dd4cef9c02383470a82e91e1131e6477903f0ef91f9e9fe87e698db1ca43d286e322952bce63689b8954331e45504a8f93722a3c54ac7c713f62bcc54a8473156931b63e3970293a726e44e98a8e86ef18ec31c8cef02760dda5c0cc6301b1274e76f87c7062f0c5c53d47e99a1e2a843f48b81084e20b46c18e87108e274a118cc6d04613bb64dc97031dcb0624b8d471b8e1e1c6c38a871d2c393b763a2952d0aa53b1e2b5914e9d7f31dc31a863b1541377e3b08dde9d7b3bbc79c820d19c53ab609d8cf49cef18ec31c81391ced3a663c4928d1927029474c4c6f98de051c0ac8d6698df31bc0a18c929c03383417282e31c013a6609195c89d1b19f4ba14e3581b2035c015951c99f7056c6da4cf39d1a33cc7084ccd9b5233340ad8f4898af37840ac8cfa8077074c01d415182aa054462b4d819b023972669cf491cba051c6694ca79d3238d46534e99827a054c6494d999aaa36641768daa9afb35f40a795de9c6b051c71a4e339f263bb43318f7c9c1f08149344d1f848a347a6dbc78f1b6e56526ddc109020236ea699c08b013234ca09acd7b026a04f46b24db7a81a) (ReplayFast.packedGroup 6 0x6e4abb86a304423cac39489b9245a25644cc87651d09088691381b9044207b46668765937225643b189988443489c5929500840f017c0f786050c0e06349878895244e23dc2ca83bd093a436c5b081c10aee3ee41de89b912b234444d58e050c5e2d220c6c3d711ee017c2ca859b03de181c302878d031a010c627822107aa1edc1d68765072201a410385f320ad1d9611a865d0d3615543f34221817e4cc427595b7087e10cc220822107aa1edc98b84d727e610e62df88c4831b017c2ca81ef0c0e10e43b2825503191d9602f859b087216541c88ee703de181c0c6c3d5075650c47538fdb031a49b221cc8f700be16542cd95e903de181c302932718c613ac826929f1d4e10e43f483908873555c15386e7093e10e48f98ea718b61874abb86a307fd107620e8427187510264dc81ed19b21d9466f41ef83de489c20485770d4a12148e048838ec62412411d1c318e205246b446098732285c1bc8938890b5364aa041ef8812017c0f786030c1216542428ea7104618741ff9603169a363a411c05f0c1216542048485160a3a9caf487e98c3a0ffc22086f7267e1b8c94d47039d6a23a46c2815b19591826204848500be07bc30185a98aaa2bfa242c05f03de16a425d80a70e061214ab345a980be07bc301870307ae0e442aa85a91b1d07be204805f0bba0f5430485950fd23a9c582861d03de0ffc37b93650c3a2c141c98fdb04aa135493691211372274c3968cb507524a744e347e98c120f5c3f491b72b6d1fa602f86090b2a166caf483d70e061c6e79183912b4200bc57a4703a36e0f5a304c40900be18244708b050b9e26ac2758c7720ca1352304c3d700be18442828b05071a18242d4c5cf0b51183e73b8b148c134a9cb3c4491a5a626aa09ed3071af604f40a78d64881312442048b0503de16a64dc84c3ad8e4b4224acea51d7216ec6fb449180be143423dc5cf1609102602f817d160a0a9671a838d1fea035cb0f80d882fb02e4627405f8262017c0be83cb078a0a949fa8538854b017c0be81e7077e0f141e580a5054a102423d806b238a461cb75882288f7017c0be83c507960efc0f382a5081247149468609135626e44a389a10b52262a204cfeb208a045400a80bb09220d02152c05f014a05f41e283cb0262183c152806300d6003c8228157092a47143c491870e1a324c3818822854b183c02f817d078a0f2c10d822d27ea04c45828789233e4144718417d80be04c4204817d054a489c1e480a910f6130c637847b21b646cc7d6447b89860a9402f80a92a8221ec1e4817d0262183c306847b160a1fa48bd8e0088f7017c15283c9098602a4aa0887b08f509de90b827689870a9402f80a90986102486d8577219255040be926885930b244b746098dfe182452a44c3854a017c054954110f60f24913860f0986018c900806b0522011c3818b050f12461c371870d0da5130e306860f045a2c143d2928f1d32130c5bf42a582fa102409882a519321c6c8e58aa10a7e53fc2e4471ba37605f409882a51932316c7d642a580be10241e8817d054a02941e882290e3648e42aa918f05211c6e86d869b24d10a968bc822907221b8c3c480a50c1e183415285f3212e26ac25d870312d248e414842a5a2f208a41c887890dc641cc022905100221e6c51a82a50a7e26ac6c18b14854b3ecc3a983092e5e0c3415281db20ed05f602f817d0db702a4b52417d9fd6102402f813107a211c438d8c5b02fa3eb4891417d9fd61c6c62d840907a21b6c1c8805f08e204c496c879d11ae40948c787010e26182c02985d30f123fac22985b70da605f44ac8fad190e3a9238dc60d0c1e10241e8805f08e204c438d80531fd6035c00b8d671f651c6e36d88d700bd1b6e20483d108e70e34a804471845238d2204c05f02620f0c1dd840903fa055c052847300d6461451a849508e21e2c3db8c930e1a220c75944718262183c30684711af911ce098805f07760f0c204815703fa08b436d878b0f6e11cc649922d1d651b6e116813102ae183c5828e990df635f2204c05f07760f0c1c981310812057c96c858d0db61c6c1d688d783020362441c7a106d11c6e7f5860f0c1a2c1438d87e911ae220a36dd2d91fd60eec23d85d50dca467c06b80d9002e005401993b907ea2c745c086090b6d16366c98a3902a604f464d447b8c1e183458287e9235d102671a805f07760a1411684090f6e5404239c22d1d321e92204cfeb0c1e18341db8b050e364b64b9787890f4a467c7d7812283fb0f0c1dd8538826b18d43b188e7195d017e098805f03fa163409a83b9078e21944708b0d016e10243d4878b08f60b7419494ff0ea60ed42938aa90f761b6c1c6879b05ea11cc8c4926b13562a8453986391902343c6b08249196d11ce86d813110ca31dc4dc8b9f0102020c0178b6f0026004411892172c920fd4635925d048a44845108a1f08e628625cfc865125e26ac124863b1a1d11ee204805f0b1a04c40fe8135078e0ee41b3847b18ee177c3048a9915ff16dc55045dfa64e318c1a0447b862a256423d85df15333f8c465447ba1b6463c177440980be163409881fd026a0f1c47083b910ca183c3068b050f36233c194832b08124354944847b0461102643288cf01d62c143c48c771e16014c20485df954218d44d544098a6e599c6018409003504d62c681fd00be)) (q (ReplayFast.packedGroup 6 0xeec1e48471010e11cc1c880d901ae4b6401980310056005c00a800f0162065c148816b07e241ec09a8257219a0c24aea89ab119e3ada09acc35135614941bb81351b1237dc744849506221fe20b5c5cf0a19021ea18808180be1e340338081244e0f0c1e480a910f6021c0f791c702d6570c0319201052200444ca966d160907be043808100ce02a4aa083c9079605ac63792270aee1a94204416b80ce02041e580a92a820f0c913857708fe019c04080a910f60f2c1e18b05251e1c24388830d12f5021e0408067079209e48b1808718da5402043d1630102019c054887b07920f2c1e180872b0e5402043cb050f461c2438889ab0b7e0c344679726810307bc040805f02d6055c0fb8607010e35b4a808ff5092107de02f8067010205ac0f7815703ee11ecae141f780be019c040816b03de02941468225045a055c0b5878d160a3fd494689ab00ca0fe46c180131ada2c541fb863b250e35da0f7c06700be02040b5954d045a16543d29500831b07bc62d416b8a72165477b408180ce017c23983910102482c8399179008e1042040c05f00ce11cc1c883c502d6238464c85cf031a1814303855509d602020c6c05f00ce11cc1c8816b11c21e742e78593016e1e344d58d83031a0a2c12981f718ee2c5431d85550a76450c301898a83ef13ac27a860315fd06368ae81811da6160458a416b80be019c23983c50b2a3a9c0b586051f5a0f1462d83b503024a7a0b5c06700be16541e28ea708e60e4413c816b1fb609540c6912124da26e43b0881f1231063630189ab1b06155458a416baad618741ff40819542220c63b4067831a020492193f5031a020402f81f700ce089c153806b05e63fd40b589ab2e061f1467242f388ae1152153c08100ce017c179818d044e07dc3c682a707d60f4a153c08100ce017c179818d0c0e4bfc153831506ce0ee425dd0db06270bbc4ac42f38102019c11381f7031a017c8db83d3076e07d45828ff50dca019411c801103c6309209ec033006a0d02033c313031a017c03386070e9a181409e808103ee1e341e990db0f760e4435b86c50d8215541958591146a173c3cd806900d61c8c0098b6f05e610644d585b71366183c1ad432bac5e1e7a189c13d08e60f4a033c05f031a07dc040832906560c4c033813d07a60e4425d89b9135613542e787c725a113567df8a7d12d218ec9d6862f28e21dfa25dd56f1b1e173c37b806a80cf029cab3806709be00da033ca3500ce543a1fcc0a7010e12ecae44313827a46dc1e942fb94da04e446f42f781fe505a09ec08103ee063402f83b907560bec17b8157027a28d46b68b051fea01ac71886f72992135417cd6c7137104f602f81f701020ee417c818d075251fc09e83ab041213cc55d8d6d160a3fd4189802f0dee53641fc8d75146e29cc0ea8a810c7626aa189c31300c913ce0ab9467062700440228b8704721b9458241f7831a313c05f80c511ee017c2ca808103ee181430381ef1532177c6c741ef875607ba0fbc05f0b2a0634040831303ee089c8db8f2286272c14b3687292b4107de040818d00be166462780bf03ee16542cd95e9236e1c6a0fbc0a720823c9c738843f09be57e4308418d81024fd40c641ef86521d34189418d80be07bc3028081031a16a42bb96b507820f1c99482270e9a1eec77e81ed0b6e33620c6c05f03de181c30280812bd216540c681f70aee5ad41e393291f72089cac3874d0f763bf4996836907e22bb20fbc08100be16540c681ef0c0e181427988f70bbe4c9c3a68c2b0f76439435b87110f3e54020f7c08100be07bc0fb8169244e0f1c5828ff5164a067c55592d087e7298430487d883ef07bc04093f500be238429c8b050772173c43289ab119e360c19581f718ee2c542aa860325a507de27586030f962bfa0f7c08100be411caf4859511ee06340f792270aee5ad41e3809d160a59b439487a507e22e1c35293d51ff107be040904700be16540c68dd9119e3c2c34e89b30d365e041ff418d87823d22040c08103ee017c0c681ef2a4a4b1c02383f3079e11561c884118b9e58bc8c843f3877a59b4a8041ef83de11cc1e741ef810207dc051818d03de017c3c683bd07d71edca808ff50dca3a7a0fbc05f03de02042bb86052652489c0c681f721b61a8ca1a89b90b6e396c6ef8141161633420fbc1f7010215dc913818d077a50d43528a9518dd0a960869062843b1d7c3b18f54840f1c2438a96c10f3d020604083d4815f0a94a80408183de0f5c3db805f0c0e081c04080870b2618143c680af0b9e15541c8823527fa26aa057c1ef07ae0eac1c982071d220faa043c48b09d5020602f82070b2606340f786070c0a1e341eb83d507561edc1d687b5010e087404080af08220e4422a879b01b2035cb0e803300624f8400a83f3032e29a2208d2d91fd60f5c3c6838d0bb62a3c395961c8103020c8798080843b31dc64c88830aaa2a82043c78d264e318c27591890aaa03c454785cf0912120c04380d907222c3464c846f04120874358862918d5081e0c6805f03de18141eb83d50f6e1ed410387d1082213ce2aa8d8e88231e34827823509e5081e470912325b2081c8278969135a1d8c09fc13f1cf608867568ecc840f1f443c685a30e1e58720c6c05f03de181c0c68577040e1814af48411112a4ca48dc922711ee16541e783ab075a) (q (ReplayFast.packedGroup 6 0x1b043868651287246743bc825f137a31441e087b118511e7601180210f3a192c59687130d822a6c4de856b0c9211b48f8412b825654e23cec79d02661e7e00583e900421b2435c864d09361c3438987790eea1c742ec8a150f3e301c8f297508f3f008c360919d137a002c1f480210d921ae424d870d0e261de43ba86cb0cba197c44a95370992112498783cb2f06493c1e0832d078e09c4a4689cb2e8e2454608479d85f61d96389865d0e1a1a8e3ba877900f343dc8e6402180160fa436480790aea0084069800f0d461d94051864f1e051d9635180790aea0084069800f0046537c96c865d0cbe15acaff85730eca42540538f7f17c51d9694b871f0e1a1c74389873528da1b0436494ed1a7a0194269928d014e2d6c25589e913091a8e38f870d0e3a008c38980790042537c39a865d0cbe15acaff86c10c922a6c23686a313791bde69e8115a51a1762010c11500f200843b286c90e3a008c2ce85730aea1c4c3868657014e3c9c81489030dee0cfc3bb477f97b21ec45e646f782620fac36086c90e3e1ae482f86f680431b2438e8023022a167432e865f00f215acaff85730aea002c1f487130d721c34051864f2466125c78194ed04be003c4818b45188a2da46288c3d2b6600843bdc42511762e123b2c023141a21d4364871d004616742b5800b07d21b0435c919d246626f412f85f1218629fa08ac65d0cbe01e42b595ff00461c4c360871d0c922a6c23689bd022a460435146f786fe36da08ac65d00f215ac37b87fd000e1c4c3608a9b137a008c324846d0c96002c1f4870d26064084ad0802d041256a48f8877728c62f045fe8b6b022a03fc89e46f78e2601e43608a9b137a15ac011864908da197432f95ff0e3a1c7c38687350d474bfc349c98b0bbf01642f88b4680f301e4021800b07d21c4c364870d0bbe1a8c0518f030d261dd2351c5df0d4518a656b8bba8bbf1c4c03c86cb0e3e1c342ef96a10ef20f042e58131078e0d722efc0792a860bee0118658826f2eec07e8b70822b514c0ea81cd2ec252445ed4079804618543ab87130e3a1b2c35c870d0eea1de40f581150146046417d903f0a9a0cb41e383cb249e4b14a0684490472272c01b8c1b172a2de420d80b500f1045638687130e3e1c7401187350cb21a8c053848b05f61762011c5df0046045431e862902a90456389870d0ef204dc08a86f7249e413234ecb2702a6306a09bc7130e1a008c2ef800b07d21c7435c825302d602dc2ca863f026e18be09985d88047008c00583e90d3a1d9431e864325b2537c24b862e8ecb1a7430786f68d3b008c00583e90d721a7431e93ff0c8648cc24b94ed171a3fa412f8c45187a2d1425394428d3b1a7437bc6cb00461c7c1b1870d0e261de41dc83648d3b1c34389877900461b2c38f869d06ba0efc34e80430e261c343ba871f05de3fc4a06469d8e1a1c4c3ba80232dbe483a317d5dd1a79008e38686f70e2618f43bc869d00450bbe36596df2071008e38686f70e2618f43bc82ef0bbe1c6c1e282ef0bbe1c6c389870d0dee18f43ba862f00465b7c17d471b9d6651845c58143169d0beea98928d00d5008e38686f70e2618f43bc87750cba18fc8e691e50836177c1778b570c5e1854bc1924f00460ee4bb6839128fe0824010871b05f62ee45a78b37176e2eec081916a85f7521417d827c8e3707340e38bc48def0bbc31785df00160fa435c865d0fa248cc35193ff0ad6190c24b94ed04be3fa461e899713160ff44d942ef8c5e19748b183eb00160fa40be80430bbe1c4c364870d0d46190c24b8f032dbe1ddc18a86f706ce0cb4bc189592eda0bba37bc71f1fe24cf2351c7130cba1c343ba865b2aa21de2317c5df0c5e055431e86a28d6351f49328b13028e2e2a351c0b70e1a1c4c3bc869da49e4fd20aac15516262ef40a48b8a8c5f177c8b1862982d6183e389870d29be57843bc45df80160fa4364871d0c82191432385f3092e177c91f96a1142a097c304cc4b0c0f146c5b445df8c8a455438687130ef2177c320800b07d2191c24b85f3078e181c1e5871f2afa17cc00583e90cc23c1496682d906d22bb2303c59b066e50d22efc6cb0e3e0f1c2d4c3c106b9166e364871d142a097c5d08b2902822da224ac4951cd5166605f8c4e8a6b41a43ee83090ea259a2292c36f09eb0dec4b844f3822a137e199803689ab0c8c3ee44959942054c7214155a1f62e840aa8b10820b04145d780fb16e1041607c810516ed11fe4ac865d0cc2070422a8b7a88f71d4c771854720d111ce92e84cc84ef0a2413b44718276330a22ac95908234c644b6440980be0e2ca8043f9897a1bca1f8ccf50a6a39ea1f5c00b07d25684adb849686ef1f448784151a58e01acae196cc80bf017c0a8950086235534b648f2285e702a414842a7833608da145c95b12ae1f244ae4255994e2822129d45516262ec40ac8b4e83ef456c186416ba7e220220a8c2f9210504d61bc921c815f0c2465e81ba810f47e426d40819a0a054462c40679d420ba4747405f80ce020436d813500be02bc0438e3525b205ac0408135015e019c36d8b0501b24fd4018802b237e0f420f7c1970ec63d320cbc7610ebe3d1a057c08100be021c057805f010204d4033828f2d4a021c96c950102d73fd406c907b135616347c283770ef618d471d413581023fac02f8067078a) (ReplayFast.packedGroup 6 0x43d459740218042041c9228feb064601d2083c02127ca124404d8615003e002c389871f0e321974330870d000e041c0a792df0a4a5cbc169947b09ba504c06c80330576149c6f38ab913762054331837917951496248802127ca053c9fa86cb0e3e0d8c00f87130d820efc19187bb1dd9053e365871f06c61ae403a94590472007c32e869b1232149423640218922007c2f3802121ea306c0a78b668bcf007c32e869b18422f0c0a78b6c892319642488a4d0bce16542ec45e78922007c32e869b149a2ac434244dd803e5a52248c4912eae01d600f80748923196438986c10bd2172c24892070f76166a248c6cb0e3e13741118229078a0b5c24844dd88ca008c32c809b0c2a007c32e869b1372504c2f3862d058600a619c8029110213745b245e788ca17741b3809b0c2a1b04364871d0e3e1c640648dfd2e5a26ec48c89a102aa2d9436b85e72dda45b22f4c6590bb217ec2cdc9bd0ae3007ca79451d86e221e228bc64b2a810fb61f6800a893f002c1f496b718a5126e9778ab280db15ac036449187220eec1b2446d80162f2c3318c20884f109c5dd862b1779109e3198e40883b01fc5d6809116250fb628b851d16cd0fae2f98aa287cb152407843778cc24be219cc07f177202645d642bb801644740728a3117a904de20e800a820f2b3409b4105820e2b1c5dd409b801610942138c4280475214a45402180160fa4a03401f803e008415d86db020a0cdc04d80230e261c7c32e870d09221dda082c2bb003e008461b81048577008c00f811b0042437438f80210046007c04d92b70cc23c1408282d505b20ce40cc410581363c14360801f0046008400583e90e261b2c38f865d0cc21c340ce92272a8256a404e8777222e0f048e4835d2b1e3fe204dc01f0046008403687130e1a0f1c7618776803f008c08292d9003e1c4c386809b14222b2204dc023020a026c867428395b63fba082c01f0136094c010871b2a861ae45c48283020a1a82141cc1d177a053c5b441058046041404d8253003e1c6caa1843f00423fb499841058136094c00f871b2b6e008c21f80210e261c3401e835528de28443bb409b8046008400f843f00da0d547fe857880b3314462286251779007e02c87130e1a007c3bb833707d9016600583e9003e518c01180210eae1c4c38e86cb0d72197432f82bb00b201b42b7857104a61c6c3fe80070aae104c7f4947f013646146048243050608240e1905929c2078c0828c0104fa2f7483f40598576008c01086c108da016459685e9233a26f2177cbc128922daa02cc2bb00460084360919d00b226f215dc0230042002c1f486c90d720aec03682530e362bac02182ff1e06125c1f580a51daa372a15dc0210e261b0415d825302d60f9405b42bb8e261c3400f87770046008400583e90d920aec02182ef201e3c0a177c023004216548b1860b0c1a44e4a3f8fe885771c6c1e282ef1fd20aea177c6c10d961c64a3f91c70c5a4b9c13742bb8e261b0440c8610803f008c010877308860ddc17781170af2008c01087130e3a1c7c35c870d0e4a01b43078735003e0aea177c0230d820ddc8ce89bd00420bbc1298b2d00da11b42f442ef80461b041bb919d137a110c3b980210e261c7c386805900da15c438d82d51206010ca0682ee80b3197432f95ff08da4bfc2f48b471782311c02c863b13110dde1bb8023022e110c3b980210e3e19741f6857900da124655382d287db4b6401143778046008438986c106ee094c0b580b700da0f962ca920718b90dde011877300421ae41bb872500da1c6c1f282ff21290f96011802129da3fa4b6f930309222d921bbc0230042197401e95a885f71a745dd40238e261c34011877885771a847fd8fee8047008c13ac33727e901e605395a480471c4c3868779004601e4017975122a901e601087130e1a5ad43bc40238042002c364871d00460bec03c859d02d618a41f5928d0d42181a03cc7130e1a1dd432e877900f209d4010800b07d21b2435c849b169509d617d802300421c4c38e865d0cbe09d43fe8551057654dc8aa42bb8e3a1c4c3fe855128a2002c1f486c10d92501c264844925fe2af41f693e300b202c45a08b47167e2ccc15d8b4285f7008c01087130e3a1c7c38687351bea0bea011c765004605ac17d800b07d2010c3648f030e261c34b6f877485f70084099837680471c4c32e870d0d46008a13ac275251a28d20aacb35166e04e459840238042002c1f487130e3a1ae438687750046165417f928d0f423b7cb6f8f22804704cc38d93fd0e1a1c4c3bc87750042002c1f486cb0e3e1754011860507720cb41b28b39184d008e38d80b70e261b0440c865d0cbe54dc01087190c220f948e393e1065a03c2010c00b07d21c4c36086c90e3a1c7c35c870d0c2a008c010859b05f615ac2ba94df01a61cd400781550c96193c24f919d246611b44de825f2d062ca46288c45174217c45a2842508d245b20aac71f0e1a1c7401187130b360beca6f87350042002c1f486c90d720554324849b0c5d0bee3b280230ca2166c389870d0ef22b643cf82fa820f04240838bae8b370084011800b07d21b2438e86b90cba197c3ce859d093e05ac3e5856b0c9e57fc919846d04be166c9878b2916d231446228c3d112a2d14049877a8f9700843ce816b00160fa436486b9093e1c74011859d0e26)))) (q (q (ReplayFast.packedGroup 6 0x4a8c5ed4029803e1b0438987b91609008e0118021003e017a011c0230052008400f86b90f2e49ec5824029814e008c00f8075004200a4365871f0cc2017c05b82d325be1ac403b835d22c501de03b809a816f00a435c870d0f42008c01080b6814f00a435c870d0f42008400f805f00ea00a4011871f0cc2029c35892df05a602de00f87130d82142c58240758042008c014801f0e3e198402f825325be0b62011c07500421ae438680228137042c00f90a90e261c74365859522c61834945858e80eb137403a809b0042007c05b857728e902de360801f13721c4ca09898d1609029e01093e5149a447a04dc02900ea008400f86c1013615542ea96551609026e36586b909ba0f5ca2c8239013628d4180810708d9026e36586b904724ff457e89f506f611b2011c0230f4101de1d3916280eb00a435c870d0f42008400f800b07d21b2438f85db05fe017c38d82d5245e5ad2014c0210047007c204402180421ae438680290f4201d40114029804600840148a110c7e1924326861504460f14082941328da284400f800b0cba001c1a2972f031651ec224911d15be58b45f340298042008c32686490c7e00a420e801f0cba1a6c38986150d7201d456c927b28da0414a09943125e228bc0c581370892039445740758c921b04389863f0f72007c32e869b137a01d42e584e12a56218203ac6490c7e1b04364871d28da17641a285a503165de498484d3224d00a636586b9146a00a411c945907ad00a6a33800f003e197434d94c72bb5008e01086c10e2618fc3dc89bd0c9a1ae438680230ae217343d08381026202da011c7130e3a1c7c386848b014e550c39a811500d50086010802300521c7c386871d0c7a1c4ca6f8735149a1b0454d89bd003e1ae403b92d907161762014c0230e261b040108a9b137a007c35c870d00ea00a403bc7a129e500a63608713153618f432589bd077600a203ac0230e261b040108a9b0c7a192c129807507aa198403b809b251a0e2c0ce409b803e293400583ef156901de365871f0d7208ec16b80b706a6484c2e6839080eb26f41dc8029965a1ec489440238e261b040108a9b137a18f4364871d0e3e198438680230052045ca6f92d901a61cd4007807525be02949e382d32d7a15a421a84ff050a515c34940758d961c7c1b186b90e1a1e8438986c11536192c00f82fb07ad00a601086b90e1a008c3d087130d822a6c4de801f0e3e198401492df05b201d4a34818914b501d601080230052198496f871f05b2007c32581e7077e232c389865d0e364f8caa68285202500a601180210c961ae41eb801f0cba1a6c38687a10d961c7c014837705b211b4916836325160c42014c0210046192c35c83d7023a007c32e869b0c7a1b2c3308239284a078c19193cb0e3600a400f865d0d821a6c161820900160fa4a318713153626f431e864b0d92172c0308037080215a427f8b53194a2f0417b8bfc80531ff400f87130d821c7432f94ed260648ac5ff802f04b9008e010863d003e1c4c38e865d0cbe008c08b946d25b20e248c28be317fe00bc4358d2480471b2c38f8023044645e4905822907760f1416b85d11c6d008e01087130d822a6c4de863d0c961c7c330802907aa01d40118daf00860d4c11782d70721008e010863d0e261b0454d89bd00ea46145ff864b001615c42e88023288501d600f928d29e500a601084dd0d821c4c54d863d0c96007c38e86cb0cba198432f83b9005246145ff82732b7201d43fe8f23005e097469240758d961c7c1b28f0b17662d7409c8b968053008436087131536007c946837f00524f8c77683b90d821c4c365865d0652404c13994ed0b9604c2014c71f0e1a1c74010863d0e261cd41bf928d023a137400583e928c61b0454d89bd0c96185400f86c90e323bb42ec832908ca37f40308401006e18b4264856905862d4c0148ca501fe2f02011cb6505de12a40aa40218d721c340108023029e1e82011c02100462b6403a40238042008c2e680b70d721c343d083810261008e2e685d1251a1bdcad0928d2b86007c035802d005e59d419c8023230a026c30a865d0cbe01d45b28b5702aa01dc3169453222245ac2518413176e2d8c09c8b9a80ef1ae438687a1251a01a403595c3003e1c4c360871f0cba19841c583b902a201dc0fb4021804251b40a940218042054cabe80210c8203240a9814f0d961c7c1b182bb08fe5d241e183cb05a60da436087130f7214944de447f8d821c4c3dc89bd003e197403a869b28b20f045e3846d0efe062410589f885771b2c0a7871f06c63c147ab94592e5e0a141e1847e82a70084320848700e90326010871f02a603242488feb1152298c15d44918d96054c38f80c90ffa0d8c38e8021021a1c4c320865d0cc2197c2489525230a003c5ff80ef0a9a104cb5c803503320b641b4846c8a4b307c3d88c1089231b2c38f87fd06c61b0438987b90c2e007c36586b900ea08e4a1282fb86463bb2064c15300421b2c38f80c92d42172c30d83c100e9032601086410e3a1c4c2a88153019222a4089801f00160fa432e865f0d360aec8b98285088a51fc5ff841885771b2c35c945b00e9054e010814f878e01d2064c71d0e26154436087b9137a1b2438f865d0cbe2854064972d17fe106422485df003e1f0c5624021804229342f44107803e197434d82fb02a6) (q (ReplayFast.packedGroup 6 0x79ca5f813505831b5c4c596ed1341079e4d0898b12b2251c899873909f6442a0ebc9c3023a02dc06185cb0cb21acc4d385dd24ce05ee4a6899106f24afa061c11d1376001c05b85cb0cb2184c229817b03ae0fa42478c0501860b044d085dd03ce24bc4ac89470dea0e6c39c8c0e83cf1b5c16c8501174e2532061c1e724b20df40618ed5087a446a0bdc9a10bba05ec91689bd132e1cdc60a896d052e251a0ebc0b70b9626842e586590c26075c160c32d297e238c1d1877d07aa1ffc57b82c120f21bc20ebc1d70bba25644a389970e7e0bbe1bc92dc85b3441452841d788a6079c0eb925906fa48ec76a80c303d20b648528a85246a54dc23942d9853a57741b1818122ba5d3c58e4277874e436c38081ff04ee426a16bc9a11372265c4c585eb13650b0e1b9837b13b501d61bf94bf00ea42e215dc39b12a50ab602e8c408507221c06b4275802600642308fd284bb04541b24253a3465b348d04235817e41ac9cc80ee845f1174b0242238486000a0f7c37d17f1079e1be8eb083af0df44374197952e0dbc4fe418f843a42bc7d0418d832e07bc7c7418b923625fc5568948820f041c4e1415594d6003454140c384ea1df205bc0b702a901a603595c3005a01a203ac3a524760dfc6518074816f02dc06141859ede12a469840c9881a5562061c77d066e1df419683150b4e25644a389bb12fa0a540678379149d02de0aa80b70bb219642fd946d13060324061817ba4ee233c06bc99712b226eca07896c81871a3406140c9800e176432c85f90bf61644a36898302f603245fb829d0e860df48fd810b137903262ec859501b2035c9fa80bb0192061485c8b0103f20602064c68d07ae0d9c1bf80c8830b0dfc1dd92a9030105eea368cc082d7253418b89c080d353b4034806b04da004484f40b7816e05562ec865902a717ec08e414f8646093a08ed4f3137902de05b811d0cb104e600385971a0104762ec8595020a14e208ac71114c902de05b8659000e04dc2ec86d50f1a169c2c8811507ae3b5418a87690526047209bc22d2b8504764dd894706f2033c5f84115800e176435b86bd0f1a08d4374410b925e25644d9898b1406265a083c98f133624cc4ae8a03136d02de003868d0bb21e3432c85910bf6164c05b8105020e042c1eb95c3044a4744061d22d0185042e00386c7065a0cdc3b482ad00d2407c0bd8b86820f1b1c2ec859506c20d8c9a687110e2e0a743bc83bf170e565490f80c8820b0d9c34680c2819325f42e1894b203a2472061c97d0b8626ea05bc00719265914369823520a60f4c0fa83d7065a0eda053c0070ede0bd204dc4f327e9021668c88ec80ff03e40c74077a3d258aa03ac37f0799002e2b7800a80e31c54061405b865a2b3a02ccdf1216500a60188b72804703f480a4021a176067200fce9b17c9002e6f88f98800f0084003807100b5001e010800718a601c42f9801f0cba0212003c07100b200846258071005201dc0058c5300ea50d4a3682af000e29bc24f94591819002e00583e90042125c014801f004501de010802909ba314c03a923f01362ca2038c0710052008400583e90e261b0435c870d092e191ca1c80a680e301dc0148021003e1c4c36086c90e3a01fc322859d0f7217cc03894f1137901fe01085f3004201dc01486c904be02f41f640778052008400583e90d921ae432e865f09ba314c05b807f092e430c323848100ed02de01480210e261b0432287b90be6166a03fc02100fe2ca403a809b804200a4abe8ba1286a002c1f48147183a0b34b5b407f805248fc03a4059803e48e408240298136008403f802900b21f0400f80210aaa002c1f4849722821b04364871d0b3a12343018e0680ff00a402c807f003e10e203fc059013600a4010801f0aaa536491c8105178601fc62484ed1fda0faa03fc631135501660108bbd00fe026c014801f00160fa42aa94d92472149c05b8037087e125c02c40b7801600840828c530852197433080f5022e04740888b69181a2e1405981d7235a0b7417481bd17d10166014801f0cba008491c810518a63b2ca6c80b701924dc402c40c9803e00a4a6c8021177a02dca6f80c8820b007cb9f40c98042007c2048ada81370084014801f0cba026c2138eca8137137401093f2805300842f986c10052026c3898643014f1ee42cd409b89ba0324010800b07d2125c053809b1892119c24d40a78052008400583e9092e007c36487d122563494a6f80a68193008432b8021177a1374629800b188a109403f801f0e261b0438f86610ae226f44dc85ff0f761d8460692e7204a06341dc83bf170a061424f8bfb01f2514ca1290bb041244f205bc021141a029e981816a8137007c55840778042314400f865d0d36314c62587130e3a153461e852913c901d60108609001500a603a80210caa196c08586c90d72197c03b80292bce4f9414140778042195432d859b0e261b049c085ff003e197434d807502161b2c03b81312aea03cc1f684d68053007c32e869b004251b426b825f005257843e840758e261b042cd93810f76484c03b946d0042195432d810b00e901de01083ed141901d600f865d0d3600845ad84d68053008400f865d0d36135ca0985c70b8a2ada011d2272481008601080230cc200a494686b924f6067432e86c10e261ee44d9801f13721a6c4de87c72f02) (ReplayFast.packedGroup 6 0x48475583a3074a32340c5897d02f24aca0c5c3810dca408c801828d184905e684187ab0f0625644a384fb2216574a0a8d543259e559a010c38128624fd406c92cf21724772006c6590ba217340108151137a05e4552813313722a0c396800d0eba256452283a9031505e64de81510cb226842ee81331372234c45390d712da00344ac83a902f2246435a87af1fc1062e1c5968882f30a14b5541518cb2177403a89bd12fa1cb40a886f525c2084a0a8d171143d01d609989b8804304cc2e885cd17ae0e04ac9817900ea0e9485c83af02a20084b5483d1024239640c54179870217345eb81330ba205e409989b9125e25f484186f50e5a17748ac8213842626820bcd0b123c652fc1d188c902425684984817907a20f4c194915d0d4a062e63f818b0ebe25f42d789a08463385c70c8e1c80f308c405b863f0136465c39380792cf6059c101c3a71dd101e605b863f013601e410182310b9609ac3939197224e4514516816684eb25c4b9089be84d7465c92f8cfd21b209ac277910f044e0992135d15d027a099203cc0b70406026c31f82310b961d04339925324c2449c36280d904d61694387952d00f21dd2135c5cb0c7e49841d383ab224e465c2cb914521d6059a118c9bb040602dc04d826b0c7e465c2d385d909ce122c1188ba5263e059c77492230dae04841b3879911d622744d095f1131508c68fe83a7026209d43a5966128da2a8487a869b046109d68fe82d684d702dc31f809b23fa494c930919d074e1adc36385d909d2139c245833f0efa1a7c88d81e5214101e603c84b2840702dc31f809b09c6139410195d529ce2aa48fe9197074e477c09a84150a45080e05b84e10bb1026e04d89ba826b57a413a410b83a643fc18f4105a31203ce13584608137026c09a89bd031203cc2ec8505137a02dc31f8c07130610cca368203224e13bc62a910f005a042c15f832d0efa04141eb42bfa28a03b42d285391002005435e86d1033608ecb65805682171d1426c810b0ef214e463e81a30dd9080e4c180b7180e10cc1fd85050f1a18fc2d384e5272a5b9c25c84b704050a0e05f914523ae46a2101c203017e04843a2833f022a1df48d48c790d1a20e488d80ed17d60c2c13283d7072612041b386d50f3223cc47588c3201a19bc4b5918b06920a5c502410b8e8a13643bc82bf081903ce04d8135137a03cc0c485a712fa1b740859277065a251c3be83790d1a170a085c99709f22564141810b17a6251a085d2592476042a079c9bd01e6062213bc99713722b844a340f3816e139427189bd0c7e0cfca9685d92dce1df4346897d01e649dc4a383790b8503ce14180f304ed047e187811f1071131e05091a089670ee429c42778efa09dca18811f00a209968fb83d68137026c4dd4007800e099223dc00708f512be003964a86af001c1ab4123800e048a24fc0071925126e0038c3e892f001c3b44491800e53da247c007098d12360038f0e8913001c7714487800e2f3a240c0072d3511fe003919288f3001c6804473800e53e2236c00724510866003821888cf001c5714461800e443210ac0070429117600387f685eb001c17a445b800e1fb210bc007042d11260038c2e8873001c22d4427800e16b220ec007095d1036003889e87db001c9a843eb800e3cb21f4c0072c39013e003804e879b001c57243b3800e55221d8c00717ed0e0e00394c486f7001c2594377800e534a130c00704c10d4e00394dc868b001ca88433b800e534219cc00726a90c5e003932a8623001c9ac430d800e4d72180c00726b50b6600392da8583001c98b4253800e45a20f3c00720dd075e00386d281cf001c391409b816e18fc12984e109d2139c24589bd01ce160c09881e7013606242c1813103ce51b476381d683cf0c0440041d783ae160c8f882c083af49dc14140e7937a02dc129848908f218fc27384e909c2062419f827703ce075c07341e7a3e21e142c181e684071d1419d40e7800e1e3c19f87450efa453c47782d90cea1a6436980e703fe080c70742d9a352454213bc77d06fa48ec92c83d7070654fa129c5830bb1075e15183a31ce21d4c1ea830b061a03a467340c3ae3a268a05bc0c3016e04d62e589a0818726ec06186590bfe180405b85cb0b4e04d4b8083ab04ee0b5c1da83ab2e021d34929927f065a075a09ac0c30cb217fc30080b70b96169c09a825302ce0eb486d82d684a740ac0b3c45501ad04d632c85ff0c0217742e585a7074e2bdc86d813504a6262c89988a3118624bc4ac89b3160e265a09ac3a721b617fc2ee925320564e8416c81670242401409a92be82cf13ec93788a31142229c4618885100a059c188893e82cf0de406781668623251449b8b0712410b66300898a84ef2bdc15183b10e9a49441da92ad21b643940fb8c690375094e1d383b304ee48ec12941d78efa316c1ea839127be0a3483140c3823a0b6405b85cb134a030c16c81d7016e172c19886590bba1acc93385a70622252c4b8898f09f645dc14b8125222a0dac3d68588862319642ee86b324ce169c4a5898f09f645dc45188a122260c5c4ae873906210c5e19694bf0efa271448e4311a50a252a16cc2d90312075a180c5ef13150b6605b80c303ae172c19892670cb21acc2ee82d905810bee95f8962858320f416042f7a57e262a16cc6590bba1acc93385cb03cf))) (q (ReplayFast.packedGroup 6 0x84eafb8213034a3c6431d8e92860301dc1d583ad03024574180813704ee15542db83a7121612cc24a80ad2a7e3b4c8df8ce709060784afb8213034a3b6478f86631e2d0c0609b8277135601dc2aa85b7075a0e9c1d5890b096612541e1861912d21ed4056953f030245748df904119ce4f0c10981a506b618cc78e4277875a04dc03b8277185a34941484277896601dc1d383ab026e259439f849507760eb41e183fb001a177430085fb0cb6030ca9f80ad12160a6413c818122ba13bc6738ff32bee09d4109824d06e230e4489413780ee12cc24a83ab074e0f0c1c981370266265c48c89bb070a0dc4b119016826f01dc1df83bb075a0e9c1e18393026e00f480791be826f04cc13b877d24a61a341b48f85128501de2598495075a0eac1d383c304f201dc26981370bfe47f41fd89bb0ad6242c109824d06e20d3c48d4213869e26d203bc3ad22ba0604554849507760eac1d383c327b201dc0998213135616041b78f8480ef2aa41d6915d27b2060424a84b305320eec1d583a707861e2c13c839307da1edc30286a109ba01dc18089af0a3a245a180cf8506d212dc929827480ef160429b853b2c5601dc18044dd937612dc497824d136512de1b8891887db2aa41d6915d27b2060429384b3092a0efc1dd83ab074e0f0c3c5827923fa42d481884b70eae13741b484d907da13b468d89ae89db13b43138623117113b6274863b1d5237ec1748e9689d338a47b082e91e3512de4d58581096d13767c484dc89cb15fc3d389aa89bb24b412689a8842f1d043c584d90eee110c2bc811705a2085c0c043858e820e1433985fb0d8a0fec32b859d0aea1c3c59144d786da2b0a25bcaa90e961edc37c84b6826f1d2c1d383c30f1617fc1fd856d0262109c09b44b7896e1e9a269c5fb23fa0eac1d3874b1552134cb3d42c18672423211fc6e7058208fa269c50507860fec2b494ad026a21aa25bcc63057d12ce1d58958895b180432b449f84ee196a1fdc00d0ca907f60ed83fa826f0eec7f98569225a07f2091c49f024604da24ac3a712d9122e8a38472870f0e1c7f9815088ff00343294469883e11a49eb845e80f3190431e807888ef165423f87410e8a18321fec73b07f908ae577874d07562c3caf7829b064653a4115418b8266141c02f8726810748140c5808288a71734394444ba0fa2f5a1fec3fd0f0e140422788d929aa4e1443b84ad0d51103639d8fe71fb9095631e8254863703ec797831a85870c8c29a41978586065a124c24903a620a21fdd36f20590fbe0c389bc8717289c0c48a28800b023425380048407080c1c5872707a718f4006438b82720e2a187d3cf09961becaff42659e4649ca101c139001a18f41878d25185a0e2c101925f232e33f4465829104c90e2e3c8811c867f0774ada430f801a04e40c4863d0f225c0c8cb8166852717b449f4187867e265a09cc00d027218f439389bd001a15cc2ba8139065a0a4c31e87270ad619243c885a7030e160c2ec830f0746330447183d5253e03bc67390c5002e0294a388b1c861f3c2c4cb85ed12f2302c61886a70d5e305c5094187827200342ba856b0c7a061c1d18cc1253e3cec4d04187934200342b9857502721d1c2b5863d0ab21e442d3878d0b96109c4cb873709f2061c06d8473253e1c3c26c96e7245a439c8f88532830f25f427c85a7030e0cb43a38947053630cc7bf90d105e30c3c82f905c8527466c9494187ad162bc209cc139001a18f41c2939b0aea15cc2b586490b4e256414983ef0f22169c2ec89bd0f02265c39c878f0ab213e419f82f10e86109c4d08187125e262c61884530df60484267947f10010cfe2f689a085274e6c1d2925703fe466c1e98c7307aa0d9c3b8833f06ca0a4c4d08997137a246427d91b10e6e2f2209cc00d0c7a0e149cd83430aea15cc2b585cb00ae04e44ac838b07df44ec4de438b8b4e26f44cb855912fa1e044ac82f10e861ce41c586eb0a610e2e27c89590e721ecc47f888507de147a178c4f90e72412c3d9892f136623fc1788885128e148419b80cb03dd04e61d2919b1e760f4c63983d50ee204e21c2c00d0ad618f41c5838524c10e2e46780d6870b0e4c06bc79101ad0d26388830a867f4a8423f429faa420a7ca9085f115810b5e7cf8f950a36373215fd1310866548c8a4966084ef476c1eb418b809a075a006c079001a062c12ac2550b9a268212ac5d10b4e095413b82bf12c224ec09281f1026611dc4bf8857069e1f5c4a88f9724dd0afe13b85a70ba2095402e896d024a0dbc0f89433128d09de2e8825504ee173409885d10266258449d891112fe04941b5838d0eba1d6c73242778ba2095415f85a70e4e04cc03985dd11a622844428276857f09540998213251e1c24812890b12da049498e81f3114e435c23b88d5126d0956283825504d704cc4b08951069e25fa12ac507071e084c4b6812506de07c4ab9829912b1084e487890d069e04cc48d418b80f224240064151870e0542010c3852b2600820a8d5930dca07e496795c7184a00b40f096f080432f7c95c400d80f217442e6800d004225f42d389bd134204cc4dc872d02a20e2c0bcc96d0eba251a0a8c9790262112c4dc81512ba6559c97d88a30dca573a0a8c58d0ebe1d8c24a825508825642010c00d0c7e17442e68bd70702564c01081510702420c63e85390f62) (q (ReplayFast.packedGroup 6 0x78487c42fb8e861d3c2be42a58c9a5512143c0a30a2d08d62bc87450b0108660f490c081cb074c07241b583a6409a0a5d63b1ed5047e193847a80c30a1c0fa86e7047a08e40308195006d0296196828f051a442408a87471db602942258441001a54b4927802b02963efc7f284ef08ae1b9c2868ff72bce166408f414b865a1d1c147828d22123b6c052844b00a24f7cb808115001a19540a588fb10e2184a0a5c02b065a0a3c14691090e8e3b6c052844b00a204c400686550ef24f7cb8084410e1606d483c87ff02ce12c4246821902bd0296147828d22123b6c346832d0e8e1de408a952d249e0a14015861502661d5c0b7943507920f0c34c90c1207e014412c8f4f25ee0a940d094a3014a149c0398c0711de08d42ee83d3029612d41cc896b0ce2230447f86ab142e20f417d896687332bb43ec8a3b073237140ae8b58896b22dc5308e651c8a344c7308e631b76073c046962c88974424006914c881b4ebc1e98fd687db1ddc3bc81e50aea084c8b983d685f319340064255a5b250d405b41a7834e206c3f1419da0d60c2a027c04f02a33e9c17c404f85f2013c225825502a20e04ac9819d064b251c0678d911231013e17c81510702564c225819d026642444dc81212862568419285b3009e13ec2d995cb114622848898885270d0be6841813305f10f8e62b8f9085270a4c4a0435799ee28046ee4325954a27bc5568a5284ab4b64a1a800c80d301a41ab8a9280d30fb40348255232d01a61f6896f064a11941f183ad204a465c20490db0e12458c94a869b00d10f8e4b7868f07c501a629383b50e021efc0348255135610242af85551f1e33e40a38e7c87db25bc192919726fa177402f88bd23de2a321abc79106ae5934548435792ce0d5c4b843e38e5e25aa1abc32512de0d5c2da90250e9225ac2f58a8686af25c427e8a90864b463c545430d852e157413fc4f90e76223212cc7091e61094e7b28f1f05d238b211ac5fd0a99085e10b8f8c836f37c425a8b7e83670c940ca87dc83631d4c24441af864657bc184875329d106ae039822a82cb1b1c35f80a104a500ae66088e3065a0e8ca5f802b02ca06ac1ea81db0a661df4a9f8051036e4f7a0d5c0ab021a0d6c76d843f0c9e06aa0b2c02b11c60cb41d194bf075e0f3ca9f81db0a6100ae19683a3005605940b880a9079e103419683a3005605940b881330efa4d9c86d924913750596660802b021a05a447181a1065a1d1c0998757054652fcb08946d279206c4121902b23f64b2c0db81af06ce0f240908f2b10f6225430a91090efa1de463c868d0ffe20349b483d30bfa468424c825f14661c1459d827f25a220cc46387cf0dae1e6447988f51186200c338816513ee017455741b1a97e238c1968cc128da00ac08683a305465a041e781b3006a06c40ef8edb00da22542bc92ad06ca49cc32586450d8e1b44102915f00f637bc14f851083673304015810d11c60cb43a383a3054602941b290bf0d8e06ec34c83ed1db50296086874710f62254884877d0ef21ffc34c9369037d013e49d89d1122100ae02783a3065a0f4476d806d005633049418feb11c60f540ed81330366442405282350c7a04e49cd929f1f06270a11acfeb253e23820d9c3a3065a0f440278edb00da238c1ea81db198252fc807829129764b2a027c02b065a0e8c1e88cc10f1e013c036830d01dd013e19683a307aa238ca5f802b19820f440ed81330f1e02dc3ff83e3101a0a449658259036602fc791823509321ba40278357003642ac85242358baa0bfc11a43e3865a238c1d183d500561ffc660928307a23fac09980a507c602dc75f89aa87c702dca968747253e15341f18d8e8057238c19683a307aa3304a5f8033005604443be81db052206dc34f45338222308a298cedb065a10fc87c83d08a530e9491d8285167a0c5c1b745258c8204e2033c5251c72019a292c9cf1be5133636386d10999148e3b583d68a3f0d8c1e081148a3b1d8c696450b8e420b5223bc0fb08ed13ce24b95e289db0e941e193b31dfa3bfc26744e5818a47d409644ab895619a226ec987207a25d226bc4d92a76039a269c5fb0b42167c362871527010ff60f983fc87a719041e944b78a82109a233c08308ce01f219cd211258a1d2c19c42c18582151491844a5817e484224ac10d248a03b415082d4890710ac9a1447783920ba48d6440da9b201b480743ed88021a0a181c30300da402a1f1c4770f360bfa1c2c52b01c50dc621b8e8d0cfa410a0d5c06d03550dbe11b8efd18310d6e2208838865f05cc2e5812f02620314904430183d640fa13bc2771a5e3d842538f5a84ef09dc69484a51a5509de2548dc2842f3d8c1598ddc842705c40b7803682cf0cbc0748edc816f02dc32d401d803a374c28d889080ef0e4c1d6849509660a6403b828f051a084c09981671b72494c4dd892f128e07cc1b686d72d86169c2d896731341059e1c983a707560eb41dd83bf092a12cc03b821302ce04cc3a0828d051e0a643c3898b137624bc4cb873f09f209dc88489ab0b7a405c1b6894709b207f43bb868d081a26cc37c83e3042d09de09989bb24a6135c4a3416782662aa40b34213896612541a789b8826f0d3c4a44077826e09dc4d580770aaa16dc1d683a70756242c2598495077e0eec1e1818122ba0c04272835b2ad2084a1adc1fd00bd) (ReplayFast.packedGroup 6 0xec5958d8f07f200cc19d40838196008c003808280fb032c0a3802302be001c03e80838c3226aa03ec71508121ed43a286110c1a13042d14023800e032c595803b022e109c011843f0469008e01d80cb1656109c08b80070046020c2a090368047032c01d8439028e2cac213870907320d2c00391230046149c2978d7f0f6a5292011ccf102be0c0c1f28425093203ec05a8b2b084e008c6598b7d012625dc23b853d03b235fc1cf94268047109407d80b502be025c95e84770ff207641cf80cc800f032c8918b2b028e00ec00386bd28da0d2c05a80fb020a096c648847d03a6008c67880f30cb610e421385a300fa149c2a0808301be107c8d5407d853e184c6bf40238196051c12d8c9103a611f401d946d069603ec05a80a1231201f4121826700260764174813b0442008c04187df2a46149c33580e12c4a06b209dc03b014232ac03e41058196448c01d8b2b000e51b41a580fb016a1af435b84a3020a149c2fe80df0ff2219c09d84b90a9e020c167845f07c904ee2fe8653096e1322082c0cb027604142628656820b032c0039123007651b41a580fb027633c4082961b09461af435b861502be051c26480830bba107c0b2852d04420b3c1828b9307763242182d12302be32cc0498b7d2b8a0e7c4f542cf822e10ec1674165819600eca36834b01f602d40a38393083e26744c980df0ff2219ca84840507b60f742c386aa827700ec065946d069612e425e80831afe14bc4cb41058946032c1a580b50c2a2cac0a3803b0f5218040798d7f0972020c29785f501bd020e762813b19d9001e00380cb1656051c01d8105010603ce32b87b5084e196a041c14701962cac00381050cae032c5958147010603ccabf40838196448c003865b0196051c01d8b2b28da0d2c21c84270a7a184c2d186c50106099c0ec82e907522562003c0cb22462cac0af8147060a0594256837b000e0d4422d430581962cac0a3830502ca196a182c4a30c2a032c59581470076109c18287470ea60c1c0ec834b039203ec249816519e20dec26084c5091e178c23e911086f7051c0658b2b0962059625f846102ca0dea258c0cb0cad124e08b9580892319143279608891b1fd4b4140cb828e00ec065809d2696003c03d83a5133d120e38b8310873f073c0e9839f17323242238c42b0ff21fcc3f08483012e32ca21acf13036b33cc71182e91ea5051e01d81b519c604ec75d9435036a00ec671813b1d76051c7b982cd00aa032c1e483891d7a5b4448741d988e23a520dac1b50076057c0ec975722450f96760813b19d107660da803b03b23fac1a580b502be0c5417280fb0b761fec425843507ca0c7c0e481d319222e6423889ea87cb06d401d81d907c910d60da803b03b23fac1a580b50b761fec42580fb05ca0e7c0e7831f07cb1d8c96c822083b306d40af803b055e0b341629123073e073c0ec946d06950e7e745813b19750d2e644813b1bf10c663a2806d0ef10b06036925484c7110c41c41d9816a0b9407d89b10b7506d601d80550196267a0a0c09d02825a920b5c3c90796334a0a0c7d50fea01f2065c09d2d4a586c8a980bc80ab027408996d901aa003c15592a900f500ee470809d007605041e483c7077a124c6b18c9f02d601540868173036a0b7417180ed258a032c00780c127222e9403d968304c617f41b285110f6222da0dac8e1007602740a083c909260f1c6b183bd193e05ac02a810d02e618540e981d907e21d8c084831f10862124426885b10d220bc44d82c122ce191c2888ceb036a1ec4afe82808583241c0d492e90946090c293908685031ec41cf41d991c200ec04e81410792124c1e38d63077a327c0b58055021a05cc32285110f6226f40dac7d5232e2e94843416b83a6050447080b501f60b9453385bb055e1fec418884b11ba217418f876307e2550430a864f0c8a459c28880990f620a043e6839f04121e44b654141998a2e0c0a38c7a8197330c0a08d9c80ab35740a08c88807701546b88c9d02b2331401d88e1013a0f241e383bd0926358c64f80cb02d63a04221843d07e2146c89f416b91c2027464e8d71007601540ac8cc50792124c1e38d63077a327c065841b020202443b0917c819704040e98091006e032c7238b75041a43fa065c1d903ca393c74082450ec2440202acd71193a0564662803b11c203d408681191bda358c059805501c21fe406583c9036a124a065c0cb11c2046c1f880330856108473c8fcf09721bca065c16f11c10156470811b07e204346f680330a4e14ac2968e7f06963f3a01dc0cb00aa056466288e1028210d464f803b1bda0b941e38d628077032c02a814102b2331401d816b07e2238404e82dd021a05cc96283c90a4e124c048831882d710d464f88e105ba2e8c1f28ded0b920b04962851109b20f1c9cf806d0f6205ac6b143e5886a327c1f282e51ac510d61de88e087cb0f1c470403b80aa032c63280cb00aa0564662805511c20f241e383bd0926358c01d8c9e8633040c30a80cb00aa056466288e102820f241e383bd02e205bc2498d63193e074c3b18c8f05c658b47408e4f101a44fa17ec1c902ea0ac486f88110631001620f800485f710d417d95fe836353a492281b11fd50b4e17a84d90e221c24a5782fd03ba2e441f284f3002a1a02150c2a105a511ee19996bf05a50e662489244864f))))) (q (q (q (ReplayFast.packedGroup 6 0x54ab680a1a52a0472025c05507920f2c1e1804b09aa2f840a781af0ea23752025c16f079202a41e583c3014202c4984804b17f204c483e82d50e2e1ef408e40b189b201541e483c301621e241c782f316aa120c52f40b181620f0cb6c80a107960f2426c805502de02a408e92670096034c00782a100f60784109910923da1df476484550197035c08340b187865b6405083cb0792125402a81fd02de02a43ea8ba50f7a436c93091b50f7e427438b871526d61adc36282d514be16940698291002e089420c80b10c9602f613a896501ba08c2058d5e704be037c48540a187960f2402a81fd09b205bc1e183d30c8a1e8c05096d9016203340658d21017a037e13a8f0d01bb0dcc4b640cb83fa032a066c64707a602a4a3f92c300f6000c02685f9001e097c0698ee716aa0a42065c4d90f46125415780bd0006032a05ec98116b63fdc22b80bd0a15032e786809f1cde3d4c7118f131f3a1d8c05a82e9063502c602a892e81430f2426c83d30f460f2c0b780a92612012c5fc81530261027e49a8a1713be0dcc4a74097941e3b9449a407f9372256403f8455215d01fe129821d0ec63c1c1768e1280fb397c3d88e6880ab01f4142828902de0f241e5805480fb0a1403e807f012e173402781ec812f01fc1e4807d050a0f0c80081ec80ff05bc1e4807d01b20a147f992c70512067c099919b01520f2c1e1807f0ad2145c3228b9d2b0e1e946bc808f0d6e1af483a84ff053d01fe1e4816f00fa03641428ff3258e0a240cf813301520f2c03f808f031a0864576408f9292239c581407f879205bc03e80d905120a140cf813307960f0c2e683d3009e465403f818d129227fc4ea87b11dd501fe05482790d1a0864047407da86a01fc054816f00fa08645ce828507920f2c1e18279012e40ac86d869a812f2bb41e9868d023a04548fd808f811e4584049c7b10105023e4b9891f103e2532041c14b1ee101fe142921e80fb0a1490f828901520f0c03e83c907961df40c689b880fb442432291950239015687680d3002a368c1504053a4f213d44ec404b9d623f2c4459108807703b4078850901821122011c78f0f1a267c5d1400990fe06a2003c19526d60c42001c00700060c5c3c7878d133d001e0018ba3062d000e0038c9d007651b46f68009013a044cb5280231c9e01fc72a8091038e000c1e083bd1cba399c07d82e9041e0bf4723804b048601ec00780d5055e4862025c27d04f6106c4168213108e079418f87611d01000e003803b0012008c727807f1caa044ca368ded1cde015417682450006003c02580d5035e014c961826f0e02233a029c0531245000e003807f1caa00ec00480231c9e39bc122946d1bda0bb402a81c7193a024404e81132d4a5a0c03d87d51d3601f473c800301aa06bc4674003974651b46f6800301f603f472e8e7b078e0d143d2811c800702c400b8ba30106000c215841f1d0239ec73a8679084d01f6251864f097201f473d4083a04e1fe406e407f800e00ec00480231c9e027408996a528da37b464e83c907860f2c0b58e67126206d418480fb03924d2c007968300f6466c142841b09c60dd4a5a80931cf1008e04e811328da008c1e483c304ae01ec008800f108a0b0c06a4023813a044cb52861528da37b464e8e550122008c73c80831cf619141318e7f1d0210b403f80fb1cba0f04737814129c9020ea368ded013a044cb528e550122008c73c861501fa10ac03f8839101a10dc7398e750a5a11a4251848c80ff39e472a8e8103aa000c888824309464b0a011c6150c8e193c1ad8e7f1cf63a0407e852b1bd50026003803b28da37b464e8e3f02be008c15782cd058a391c72e80970012020c648820d00fe39bc13390e905ba462473c81cf011e03e45d194b5085639ec06584268107095c84e4009812e001c01d815f00460b1472e82cd1c8e073c1578e3f174651b46f68c9d001239e405080831cf6109c0658e55013e076c12b807b294600443a888448197073c04780f9041a52d403f841f085a39bc73a8e8104ce15041b840a1800e002404b803b02be008c1628e5d059a391c71f946d1bda03e416e82e51cde099c0508011002a4a4403d40a1800e39e471f8c9d108a47ac6488e81041a10b4b924009812e001c01d815f00460b1472e82cd1c8e073ca368ded014212e400482dd05ca39bc133807b00220704abb9708801337b425e8e7f097239d429780a10946327471f808f01f2020c0048e7b0846045c1318e80812f001c01d815f00460b1472e82cd1c8e0abc64e8e3f174651b46f680f91c9e0ba40658e7b084e025c0668e79097a12e473f8e750a5e038ca5987fa819b033420d841f084a39d4739854107be533424940cd839e023ca5a409782ea37b417481cf1c7e023c07c80cd1cf2025c20f84251cea39cc2a091f2819b37b41748e3f087e462437982430c86071473f881302d9032e6f68e4f05d2073c64e8e3f011e03e404180cb1cf2462412181c51026210c3ed85630639032e0ba81cf0856025e0d38bd10486427472a4083993a38fc0478ded01f2128c5d48e750972131473c8e7f08e20e12011c03b2296008a03ecba91ce9008e0038e3f0046544c73c807d1cf618dc32d89aa80fb4b6401d40238076001c96c8e7f1c7e39ec31086551355001e0a380cb02be0ee400380cb02be020c204807d0046) (ReplayFast.packedGroup 6 0x30ca80902b1379030e05090830186251a03dc3c905ba0f2c1e1849500f633ba058c28505120f241e590ed012e02c44a3828500960f241e5827901920da4a8091fb01c70454388871701972e743bb40c9a106030e4b682b9123102c602589ab01431f1c3e286ad1371025e02683cb01420acc05883cb0792025c02580c3232e40ac812871705aa017a061c3cb0792025c02680a105660a1414490ed12720e5c4a640a1812e0b741e480c3094a4b1485c80a081870f2402682e505ba0f2c1e18cef00f6015415b8946812f0b9402682dd07920f2c1e180c30566025c64b936f19dd030e1e58411016307bc4a340a1a31e233a04fc6990efa150caae404d809a025e086807f8096437202ad36f050a4f22026c3c307960f2402680c305ba01fc02a83c316be0f2c6d5881700960f2405495411b921d8c04780970efa04541ae83691a2a0a1431a936f205e371c33b823f267d025e02f89ad0c3e3732047c13305b6037203fc3c307960f2402680c305ba012c054808f1aaa01ec03f95410266356c16d87631aa20ac44a4408f87860f2c1e4804d01860b7402580a905ca01ecaa08dad00fe04cc02f8db10c3e26aa03fc04b0152550440b83c907960f0c03f93c106ba203c08a9221160901fe1e18369050a40bc86d809e80f70f241e5805583fa0b4414290ca809b36a46da82e51aad012e1e480a907960f0c0b780550096028406c804d07a601fc9e0923d0db2203c04784a500f6025c0ae80b1018736640618d9b05d23562061c2e505c6354a058c93706f2257204bc3c3079602a41e4805500960284026807f07a64f04407808f094a2564049ccf3086901ee1e98cef00f6171c4ae408f8db205bc06c900524b6487c066407f80fe01341e9804b245a1ca40f6407f809a19141e9816f009603641e483c300fe3dcc6da85191ee101fe050805508a901ee7868922809b05bc02580d9014201541e480a907960f0c03f813324c2023c10982f3221231e43be8115258a086481f8697250240bc049809f0152442463c877d009a066c008807b012d013605491090efa014481f8c7905e6025ca3f92c300f6013459084c8812f3b24065408f878601fc099804b01420f241e5828d03b607a43be856b258a487c058407f82de012c06c80a100aa0f241e583c300fe023c04b8035051a07840ed80fd01923fcc6bc912d026207b4066409780fe0284025805507920f2c1e1821305e61ca404b8569258a047486d9223205e25649168cee812f01fc02a82f30e5205bc047804b07920f2c1e180972446038204bc05505e601fc394811c811f2e74028865080ff023c06180fd01d6192c02580a100aa0f241e583c301c61cac04b878b21b60ce4817807e812f05bc02580d9014201541e483cb078648b404b40e38c9605bc06c8ff301be35e43d08fb7026202944a48f6901c654a400792111be20a4cb8140e39da20874736408f818603f4075864b02de012c06c80a100aa0f241e583c30d6e1aec3df812301c65a040648ff3011d038e372811c818705bc02580d907920f2c06186b70d761af424340c383c202841e483c301862e940719211002a309408e40e383c2028402a936f0c9637c407980e28187028407e816f0096036402a83c907960f0c08b88f70276037c6bc89c91f6e5c0c4b280c30bda2efa09dc0a1258a01549b780e381fa03ac32580a100960f241e583c3245a0634071411780964b02082c40b009d03f61e183c9244603f4205811c81fb0f241e19223009e0472075c64b014205bc1e480a9078607a481f80eb0e421c5489880fd06be165c95040fd80aa07a4075870f01e60f0c38a87bd015205bc10c864b0096036405083c91f6e48b404140f3a51e0bca075c1e9015205bc81f82190c96012c06c80a100aa0f241e1869b21b60a440798fb701d6020a079d3c1200a4a040dc819b0e2e0aac3458b21176a2b2a075c0550d360f0c86d816f0c96012c06c80a107920f2c7db922d1af204c47368e570ec6252416482b31ad5024e677823114e2282c15d809305ad038e677895a81c326e4916818c81bb02944a440d786be0aac90840c986d2025c5d292c5016333bc4ac4097812e02947a28f770ec22522052c9e71dd5028602a80dd014a0324058816f079202a41e583c301c20a4406b80a1023a08b410d821300aa0f2405487891fe61e9403295850c9a192c22e8013076606ec1fb867f0889028606b80a90522038c05040d78e9a035a071c7090691038602a947f014a0374025816f07920f0c01a828d03b616148968f2b2a4a3fcc0078369274e2e949c6838b133e3924689824b1cbd029602a83cb078602943a382f32d0207a489a92f681bb01540b783c907960f0c9c482a306be0bccb40819d0b090326058804b00aa0f241e583c301ba03243d187290e121c44b40830a81930f0c1e483cb00aa012c05880dd01be3fcc3c4816f01b20f4c326864b0b9a04c4047828d2bda2c8494786e5095e075c26787090e1e1c4412c8bef0616416c064829f1e162efa064c0eb01921532047c2f303d207b40c6808e81bf46d41e9958681bb05bc06c811d161e1c9c59083d30bf60da409880cd90463312058c16f009601541e583c303c202c46c580a5019a047406bcba521b6418c0bf40cda51e1c44b9840b1809601541e483cb07861c243a387530ea21d346ea8309274e)) (q (ReplayFast.packedGroup 6 0x84c77b404da75e05fc0058165046e1e3c2cb804d0c960f5c824876b0ee2340a026c1f9046e3bfc071823d0251007632581388017007400581f901ae08da00ec1f9046e002c45a836302ca23347f880e303f2013411b800b170e11fc11e8eff0252564a005c165003a002c1eb401d846e4f049019209054e0794b14400b83f2059408a836300b2013411b877d03ca058c0718343297e05fc8fd816f042613b40b884a52372066c9d990c10d3240fc005959300ae458400e893d06f2041a02cc04d02ca07e477e82370efa04540f28363297e05fc27684a505b6066c8a780192b1615dc250404d82ca01343be823703f2016406bc8b50b51016602681650efa05940b181f9047a08dc45a835d06c6068c06b865509d601640c140d783f208f4071800d0bb501360b2816303f208f40718eff1dfa08dc0f284410d3e1d0c06b817509d64d7c207804c82eb08dc77f81f9047a05940f284410d3e1d0c1fd80d7888254f433380d70ef254b40ba8bf282ff059476a95dd02ca55f4a71417d95a6062456a41758b3a564a0b6c05707dd05ae2bd95390b2e56620b2c16301c6047200fc3a5003d058e77e83a72cde4822094d3af025215ec3c785db2b32167400d870f0e2a14140c993c107d23bdc96a83a7078254b4582415fa08e411405d835e82bb0ad410689cc82b31b3436190fd099102e605c817d03f500be8d2870f211e1b8c7fb970f1f7e054c01783f4829f4e941d84063801a196a017c6e30f1200bc27380630026053c1c14153826257a422b95e6829f4df490a814a828f1ca40a3414b8cb626ac02f8618828f4df448c901d128d04ee0188033027505069be814119ae057a0a0d37d2b4238d40ab413ba3062fb2035d5a100d64e4469240918122022c43640919a46024462f41378e223e2a084c1091d0d04ae1c78b24824720fc77b4117914a120207ec00318c903ce2a082fa81d742ac09540e38f1e361a06ec4390935035e32482f881a30f3c02583d081971d3406840c386fe3702057cdb918f102a63c088d0814b1c5427b40a18e8e20d203fc36b02c501561c490ee809b176c0c1404b809602a443d83c30792012c0268055014201fc05783cb014902be145805f236901fe1e183cb0142436c03f811b2c790286026804b01520f2c1e180a101c602ba058ce9d14b902be0b9810d27522562050c04d009602bc025805507922c1405483cb078605cc9139541021a580c0508259252a26e40f6818c80ab012c1e480a907960154b52824e80ab1364026804b0796015409980b114f229d43e28a7a80ab01340258055051502be53a89b90f8e29ea02ac0a900960f2c1e496a500a902962c2817e81434f041d780ae80ab2d5402a4097814226f203dc05118461df2026c04d022601fa02ac38f21d9013606183c9078601ec9e083cb03de025c16e804b009a203c02a9221014a2c144a480c9ad8e420a026c07b07920f0c1e5804d012e07bc06193c101924b0405240c987860f2416e808f079633bc064804b015225240659541031d032e4a483c300960f2c5ce85611ea1032615989490ec21d8c06482e91c422e7471240c38796038c1e183c900f6012c94091fb244e0bca047c4a501ad01ee02583c30aee032c047807b0eae03f4864408f826655a203dc0a9009605cc0869541011e0a1404b804d05ba0f241e583c300f640ac06183691e8a304c6778f711c2a015417582e1014a273407581f1068e144c429407b8152012c0b9810d011e0a1404b80dd032e01ea065c0a90096550404782850512025c1e483cb07861df40c780ca81bb0b741e483cb078625241b480a500aa33ba065cc7521da0372047c097009602a41e583c3011e04cc0b995412c06063c4dc408f811e025c16e83cb0786032c07990db205e3c040d2896b0786436c1e583c91e8a045c4db836d1632030c52c411780962be2079c09701960f2c1e183c91e8a012c58280c32459032e047809705ba012c1e483cb078609e4065807b01e60a644f88855104e048c08b81a126de426405286f51299045e054811682470b7405490db205e045e43d8cee81e70b7407990db205e486c4b540f385ba02a407580a503c24dbc6778f09021a4b140d28b0512d636e434c877c81d728f452087c51485032e0478097009a0b7402583c907960f0c07580f303fa125416880c30196380c0d2896b01fb436c58240f3856628fa075c08f01d60134159837314b503ae04b804d05ba012c1e483cb078607f424a82d10186032c70181c9034a03ac7128b9d1c42220cab58e1e81d70acc08087610642212443e81431bd24ecc68580eb1c42046c193867b083650b464240eb885e1a52065c2e9019226b40a185bf02b2392c2428093171e0bfc67040c98ec21d8c78a8b9d1e21023e02689250196023c07580c90566281a075c09705ba0f241e583c300f6281c05281e126de33bc9d59210811f025c02583c901520f2c1e180eb00f605ccaa0810d1ee233bc3b1808e81d704cc026804b0566489c07984d9026d032e04b804d07920f2c1e18f45019603ac09881592cda5a8466740eb812e0f2c1e183c91e8a1f64064c04b0191032e04b83cb07860f2472b40c9944a030e1e483cb1f962e747584097812e012c4d583c907960f0c0509083137a540491280b18e82032c69040978822025c0258279050a02c403d89ab0142) (q (ReplayFast.packedGroup 6 0x12c96394ed00ca406c007804504e6035407180f5961e563c09e40e3a45a03643208eaf1e1634c47b78f750952262a06cd22d1e162bca06bc0a324b6012c15290290c8e4b1ca7692fb00ca1ca400880470b42097c0cd823920364f543df899f1cce0fcc73740cd811e490c05183c71fe604a47e28064811f4fd404740bb88aa34c47848247125d023e066809d005a02ec1a083c7018a03641e0804b01ae223c071934d25ae023c026895919722d446418ed7041a271a06bc0d725ae487a06bc3690fb208dc77e936f2b1e0fcc66340cd878e03641e080cd01ae4b5c91640cd805a02ec1a093f502e644241e380c507820334071c4551da103360b980d901760f1c1e0934d011e057c1b0835f12624aacb6d80cd0d8e1b441028717054a01e426792e501e9035e06c921e805b0ca4071802d03c6489c06b8129878e012c3c480d91fe64b1c7be806481c70f1c19e922703c600b41e0804b01c63cacb5094e100860cbc98d901b08da3fcc278811c81c7012c1e083c703ba0ca425280e312b2041c0f18ed7209222b4641411792b2320c76b8107041a271c46f815b2de5041e7948e0905da3be2071d22703c600b41e383c101c641240f6921f01d70414a5c900081c7012c79596a129c23fcc0fc922c81af0cf4913802d078e0f04071925b01ae48b40738a4b142a1c54b8f811c81cf11544cf8e5e81c70d040f58227078e0f0418a9049243e038c0af80d70976047206cc0bb078e04cc1a08227244e07ac82480d901c607b4b6d804e81770f1c1e0804b01d602ec083811702e2039a08bc3c1078e041c194812b033e0cb402f93f51da24eec6d087b1226d041e06f818a817703ac19683c70782041c1da874d21b61c9c02f8079019a41147f580bb002a07da083c32d023903d614f8da081d70f1c9588329009603ac095922c81d70f1c95881ec81cf4fd41e3817307820334768864129ca3682071c0cd0a2e336487a8cde81af0f1c1e0804b005a078c91381dd065209b474d873303da035c3c591950e02180423340d7a30a50d405840c581c601f61e0804b018a07fc06b834100fa013413640d7805a0cfa062d5e911ee229402583c106de32e406296b50aee489c04e822701ae12741368133037a42141b48743022e09843b783f501cd03161e08131018a17ec8ca40c580960f041b781ed078205c4098804b018a03ac0ee8d7904da17e48d0404982624c3c0248fe5018e04b2075c0c5067a3bb2062c17111ee012c1e0836f19720d0403e826d037a421434c80eb2c5501f602583c106de0d048158133013a05cc03e80e3114a56d4987804903fe134487e812d06d204c406280c70bf208bc27980eb9fb2039e467912e81c70d0402583c106de40ac09990b906d24fd4058407d868202740b980d700960f041b7902b02664f24134804d14560da407180590c8201f44cf878d079a454c0eb407d9ca23254722807d2021038e09883cd261d035e1e0804b06823a6c9ea804d013a00dc06b88f7261e101c0de40d78682012c1e093d5013a04cc1b78e9b009a0da481580e32d06003c06b40e3868200dc02683c1080e4f2c00a80d781aa02c64678ed080b30d0402c81f5050a02c41e08b3d013a00dc06b82371dfa4faa06bc04125fe558c81c84072065016602c80b1a7ea055a02cc341026642e41b4804b078201649fa80cd2a4a461400881bd04d901663a1804b0782016437e9185013a03340b9803720ce47b202cc6cf04020ddca9280cc809b012c1e093c1037206f40ff90b90dfa4c3c04e8407006d002e7b3827714fd000600581f90032013402c80a329c200049e09203170e0342000c00b03f200640268059014653841e0877d03ca0d64abe8ff12a5a52fc1d2936f094a5a843c783172736038c52580d70b3a19ecaa180f5016226ac311861f1e7a3d747138d4500023c62058c1330412256427480b1042e10ac0678d091b3e4a946d340b18162295a071c3c10efa07941ac957d1fe227b202cc51f06c101360fc804d275e013c02c404d809a33f491381050239013600580a303f25384026957d03de4eac00580a303f2538402680432d4203441d38019025e59b458280d782de40a42e58650809b52fc08c83c103c6480c1a04019a97e002c05181f9003201341e092d724064934a70405986c20e9c08e404d81a2002c05185170e520e9c08e8019823652fc00580a303f204cc9cd801906ba0d8c8fd83c1094a5a84a70867b0a2e4dbc2b5910921c20644a3880eb272e0a7c4ac8b5b003f38bc79082e91ecd006600580a303f200641e092d7116a538200cc2a905561c8438b87110266156400580a303f21e3c00c8463003e15ac2b9864f07da1ddc18b959520721a3475786e70026562c12f84ab09b9007e95b800a80330a1c005c1f901c608f40b2800b02fe013400f80190c96175a00cc1f9047a038c11b852300b2006498688b5006a0fb42eb401983f21e3c1b180e704c2176c2b585730a1e0fb400c8b8680b31dc41eb401f803e01340bf8059046d007e00f804d02fe564c91382a6803f013411b817f05b6002c0b2816303f208f40718eff1dfa15ac2ba85732abe01641098171239e0794726801f04be04dc1b1864f214a105424891df09560a7c2358a9e80b30f5cac98b86809b05fc005816503f208f40718eff046e4ebc9db804d0b3a04a40b585730322) (ReplayFast.packedGroup 6 0x28b43259672813b02749878de28123260c08e408f821a17dc28285a508ea1e34603849722ae10dc7ef8171013d020e25294ad07f501f62ff83ea80e34a7c01881be80d3442432a4065816a16ea02fc04d0ba901661d480d0809b01d4b638047937a01640238147009a256202cc059008e051c232908300ea174c1e9834f23fa465c0344059808e051c84180750266173402c805f23fa465c0328069924a22cc4b54065869e01d202cc047028e17348418075026649ec35b89ab2caa0d3c03489251516111c4598a872d9e25aa026c18b07a61c9a023d08312da420c03a8133137a011c9b9804d23ce174445e8131069e25644cf87272e02177434d805909f616cc9378e81114250bc3ac8d7280b3294c90689ee809b01d40c5834f12b1011e023850704d5011e49d8047117a01d402c804d0bfe25dc39882970f0e13e43ae82bd13b9013639391970099016603a838d01be0d3c259404780ea062c023404d92b201341ca8926809b11344f0402fa3ce115c2e796570dc604ccb71802f0655011e1a78a6a805f017c0a98f2b005d01162fd805e805b0cd426f4025821e0b4a004c119001100461f18dbf02b63372004c3c1078e00240228f2b2d4219ec0518043065e011c02c86e71fe6082400891b9009600b4881841b2182030c47b8c4f0b32066c399804d065a06e422a922d004a36d470a8d3318c22c22026c04b078e00240228f2b2d4200b488183c10cf6028c021832f008e1b9c061804d026217ec7f9811c80b31b9cb8696f71bfe04c4853835c809b1b9c00091190ca1011e00480450cf65a840169028808b004400491b9078e0f0418a804b005a011402c8133065a03142528047009a23dc0dc807d08aa0194a8b876b0d1201c41894065899601942a782311a623db4b698f7480fb5514152902908aa2604b93404d80b2011c00483c7005a04cc8dc804b0002487c02691252a8a0a94055902921fa3134576404d87820f1c00491b900220164099832d005a031425280470096000490f93c119720134022807d0a9e08c44cb407d87820f1c19692610266487c03e876b08760f848e7855706a901f6265807d2a2e44bc08b8e331a3e28a4325892880fb153c11880831a3e24aa023c04700b300b400491b9078e0f04025834100fa017c32281710426023c02c80eb21264a6408e405980be0f4c09895e90bf604747f983f700b1023e77e812b01ea047203ec02d00fa0d043938009078e023c0988d790239023e03e8171005a0d0439383c7078203ac08e407d805a0d043938009078e012c03e808f026202f44dc407d82562c12022c02d00120f1c025807d008a08dc0009246808b0024048813100fa01140b883c70176089c4dc8727017b2c14b3584c281770f1c04881ed001201f402280ab02e200b48dc83c1065a031422a8f6f2146188c4d5409180fa01140b8802d00120f1c1e0804b2782488c65c808f02660cb40268071094a25640838ed7190608344fa89fb0f8a27e2047c9b901922c1203ec04502e2017c023c009065a12941e3802d018a04cc00891b90782012c4ac8071008e01f49e0804d1972041c64188ad1dad01f647b9163037232e408b4047826601c44ac82371dfa4dbcac78c83008e233c8b18cfb2e4d01c690f922d008f4f041534045805a004400491b9078e0f040258173006e1004218903f083610cc02294b9008e03ac095805983da2bb2022c61523720f1c1e0804500b20196032921f000248b2032c12b033e0c9202cc3c70782024402c94e5078e0f0481a8f6f1eee401c7b88db5030a075454e405981220d5c79a8f751b7e3e4c69b81d502062a22022c7d50089011e1e383c1008e08dc45a9209245a2bb2023d21f15d9011691190db174a57a420c4011801222941e383c1062e4ecc04e930f00fa05cc3ea832d075e04c40248597231a0472004c08f0146490c01680590012199c348830100220c5c02094ed25fe4b240ac80791e05004604780a300120c04348802d0482199c02c9103078e0f0492d9243009600440228ba501ea1b1c80d9039258e003cae080ef0c82498439380bc808b012c1e0804504da023c0518059078e496c91683c7078204741968455017640d2022c08f01460024016805922060f1c1e0804b02ee01141a08c2b0239011619686972795004616d808f01460024348802d0482199c02c83c70782496c921804b04da0114008811d065a4fd422a8082802309b41b483f30fb208cc0cd801100ca5c344cf8a6d1ca501161e0808f014600243488667005a490c02292612b1e0f4c362819b00223c0a022c3c121b61a6c004c059011e00b405183c70782496c921804b001248b4022878b21b62e94071831700ca127402380d51baa28549ce8071068101161e0821f008a0b6c136956304dd016601680cc808b028c1e383c124b6490c9168f0b1cbe267c5258a150e1e1c547bc811c80130f041e3808f248600b4051925b009604a4022922d01c600247858e5f133e172c28680d88013012c047802d07820f1c92180d7008a028c92d8129245a038c2329103083618541218009133e292c50a85cb2b361c3c02c864521020472004ce631c8a39440e680091055038e05183c70782496c921878b2bd60c5c24e80d5878e0f04073899f065a1c9c73590f50c8a3992022c08f0146490c09483c1078e00b406b910324b6)))) (q (q (ReplayFast.packedGroup 6 0x1df476d83c523b2055a05ac7450eea13647e68ecd0efa036c5bf80bd1e8202ec30a8969036e02d205ec0f9016f10a405b8663282e3bc410493ac8177036c6f88025135502de0e881cb1de20b6c78e40b588664f62010c0211301002e010800a80a7008402940b1804205f2057c0212a0102ae010922c8147008490f409f8042097a04ec02115a502360108390811300842ed40859faa42fc04290ad06c9021e0ea88aa8103008404085ff23fa2aa43a5878b074e05bc1de83c1075644c415f809b010e0224971869b05aa0382044c0210bfe2aa48fe808107820eac3a5816f2262021c395803a810f453c3be91d5242102062b5804480e7046c13140578caa308c32b4045804226ec4dc878100a20d0c86983a7132e436c3ea855d1366262c2e385eb134217ec02b804524be09fc4ac8295128d014601089bb0f0225b4b918959024e01ccb8087270456262c4cb89b30bba0c344a34039914a008a012c091000a17fc2fe85dd004a00e42b58745249e01441968edb17561ffc76e4079a3124b0c32d406fa61e000a028c17b12b2251c39c82ee807300842ff811c800b51b400280258bee2682002c0210a9214fc2fe80790bee185400292ff256a009401c8647021a028c025805100de39ec68b8e751ae239e472a810322d6070c0ea90c11d0101be0108039000a191c01285fd25fe152429f80790bba149c30a809100de3eec7de8d431ba202340a181031f022b741e3809d1ddd01be0108039000a012c32380790bfa4bfc012853f0a4e18540378fc31a8e375c79f84210116050c0818f87078e3d7c3b180e480df008401c8091000a012c0b480250bfa4bfc2a4853f00f2177429386151a9e01bc6938d071a9202640a181031a6a2b741e3851d1ddd01be04684a72646201c3f84051804200e432380250bee001495a85fd25fe152429f80790bba149c30a8051012202046a7806f1a7e3ea46e784a702862b748b6406f8042020430a852700f214fc2a485fd000a4bfc2fb92b5004a00e4323805100de29247de851b1ba1020601080790a7e009401c86471b1901be010803902d200942fe800525fe01e4683851b1a91014673d8d171cea39e47398421011a129c0434039804217dc00292b500f2055c1b385fd0bba0bdc048403180420472012c5f7003700845ad40058042152429f854b0a8e17fc2fb833100f2177430a8005016e1c0c4708ef70262562423c812300363a9c23780250b720242012c8e10242149c37087630842159c44c88931096218c0129145006200e417182df05ce32fc0de866b0806140c8f084508073291c18f83ff039e2fcc6cb8cbb029a3a2a012c2dd01d2291c18f83ff039e074c0288bf31dc1006e01085f700f2001447090a52b1202fc00d80390262048c1a185fd0a7e02dc2638081114a4764087802505ba027c65f824b27ee29dc044839d0fde01ba04fc02104be0ca48144005804201e42fb8647013e001400484d905ea2b9c01140058042027c03c8d630042027c32385490a7e01e42938615012216e48b380fd1f9e0fc40028d4f112e042204fc0210a8e17dc09884a505b200ac395409d8ec63d6204dc02104aa4d2c26c81e6812300844dd40759f2201ae7c38d351b7a386c4588f8080bb24644b68947052e4dd2027c11100d500be017895903e600bc58c804f00ba1d04568868d1366213c45f88512dad017686d839312b21b5c14c9716809f00bc4ac89470b7a2c7a017cb190f8a00bc023c9bd128e1e2c1d58727023e08aa017c7c5052e00bc4d0805d00ea013c02340758f8a26f4b2d899680bb1f14b8089bc809f1e044d9804d8bca275a017c7c5005e011e4c58b1b137900be2d585e106da113c09288590b150086026802f0b06013c0108075008e1cb40bc4021871e57ec9be8021001a05a42d3802f0b06013c4be809112f2574c45188a710e6201448c805d055a146c0b04021abf600bc2c18559004202464be89790b5d021e1ec808680d748c43a38472805f26840178453012217349be878900ea051c0358171013a0484a1880cf013e1914082809a813f033c04f855d12ee14142fb912b00fa1d4c2a686510d7a1b4420e409f801236cc4f0937f1b2902762e6814726fa4e44383943512ee1914067855d1ade376c0a48d4080d717340a3807502664df43c48141070202749c8820712ee157403588e1084e04fa035c06b2ace052a04ec0cf0242026e541885f13c1024601785cd26fa051c49d402f82a200ba022c72704560112047d1bd00050166191805881071d3486d82a3255a2bdc872807103ed00861c3802080fb01f42fb808f0122020c516809b13064e341fd83bd119e02aa04dc08f00fa17dc1fd8083013e35e4048808f0bee020c4c18eec811f024403e85f70a0a11d483885a50b9a003422e86d10d8a59ec025817102de02740478eff00a63bb43a2926725e202c41db83c104e21df40ef80ae811f02442fb90712cf601f400688cf271a0ef404789830155023e04885f720e21734b3d807d001a0f1c90880c11dda023c3be409180fa17dc8698105012241c479d93af077a026a048d0d30bee0414041809080fb17dc03e810521a615ac08e407d8ad217dc2828135016a1d2c8bf91fd2cf6104ca568fb100f902ae4ac970313725b940aa80570b8a02ac7d140b58ad63eca055c5cd1dd9021e0439508813f) (q (ReplayFast.packedGroup 6 0x1ac3b6804f02e244240f28073007e15cc3ab80070c8a193c016811b1f923d9c6f08ef3003e026408089590216016c10583bd1f2101ae01f80030ae600643258011003600e400386450c9e00b47bd806f0e121d043a3804f00d6233c7178fc91ece3f447d180fb04460eda037cf7b0eae2b44055804900d63f247b38de11f22026408083bd011a3e8c10488cf05ba042a024c00d0e4e42f420b83bd258a01bc03a403f8006004400d80190c8a192c025802d1e8600fc7bd806b0e4e1d04962804880d70fbc7f280a48093012c3bb8ad101563ccc1de800d04b2233c79c403f8096192c00c801b000e36940168f2502e2000c88481c30eae00e408d80730ece1db40f28efb042a3b8470582e901660ad479b402180920c3a001c64b002200b400c801b023615f4221864f00423efc21d93d3000e05c43228003112a012401f830f09564c0c54f80b1013a2a1c235800d06e60ef4035400389a658fc00184ab01610086098899f1cba1874740401b8102021a00cc0110c8a192c327801b0032008401fd181018e04b4627908a80334ec40104011802215ac009c08b0061004600883bd009600640b8801305460994009802b00220ef4016800703de012c00c808b068605c4322864b0236021444a830904c64f240b689b91992332c3b08ef51bca057467f401380220ef400386450c9600b49628013007e3354665895905ca38bc645815b1abd00fe045803e810b022c288803f868605b2009c011077a012c00c878f02e21914325864f1e46549418b9201010a42fc009800f007e53d44c5801b09550046325804b0032001c016864502e20d0c04581ef0142028c0b680108143001c3c786450c96193c7919525062e4804b6d934d0026003c01f829f01463e446df81451cd100b6050804b02e20f041e3800d00120cdc1918333005a15a40038fb300324f040cc8afa814b47c44de40a180120cdc057409f9fae012c128401986fe191400c4037866e00da04dc7110e421dd42a98437239902560d08f4a8127084c2708062811f23ec7068166804f0eb4013408b874e0032043c56b006100d62b580350061020e7f59277248901e63a3832d09b20e245fa92770ae60fb2038c78d0e8e0cb426c8c33053645d424582f080c30cb41d480d101420232022c32d01a100de1be80d0806b01dc006c00d004f009c41d400d8122003401a8045263e17ec3a690db15ee0a8c01b81f6806b00340229165263d00363ea8ba521b60114a7e931f0e9a17ec1e9800d255a00d4375878b00c226844978b49034226cc4cb898b220e431a030c5dd0f2626844b68781125e26cc4c5899703e6113c03887e5128e0294244400d808a1d3498f83d30faa1e2c97f91bd2586003421388e0808b1f54048804524c24e741e989a100c216e404740618faa2e9486d8959008a4e744d0926107a6492c048803500c234ec57b81c10b722d2450d8a1d140e58e428082950fae02a2030c09108aa268409885b9133e39ba01ac04b00c21f5486d8ba5006a2564a7e931f0dd617742fd896d125e02444d089b31316265c03881ab128d01c61b6829707f900d603090db174a1f540488203006a09e4048878105ba11544b6892f134226cc4c581f3049a113c3ca882480c3009c3de83d30bf6436c5d2808312b202448178061078a0dfc0c080f12c46024a030c0270f761b1c8ff92ab06ba0344852904725d6139202cc3d500831df4220911a806f2e94871874d21b601c458b40358bf61ef43df871524c5003603c92c3001900a68ec919923ad009e01387410089009e3a080ae804700748b7400b812e26aa003c00702e2403a003d6a50226009c02580230c9e192c00380d100120b1c016843b2df2002a003c0270c96193c01183c1000e010424980292211001e08980270782008c325864f000e002c01b8029a69650d401482a080172f8c07b40078226009c1e084390c8a012c01191810c96193c373801901721164003803708024424ac6843b08864d2ca1a95c12dee0f9c26c86cd09ae00d4165868700b20eac14f800b133e26e43b08e8280b301143aa4035a32e01647d940078226009c0118035010e001c0309434810f009c0d99434800f012c322801907820edc3c5943509b2001a011d5410a2e1914892843902264c249a5859f002e027c0118003013603cc25584cb1315019619b80d0807f132c7e090b72bfd009ea7480270a2e5504322957d0872167c00d40278a2e5504322957d077a012c0438003004e3d9c6a68f431cfe00fc7d140278a2e55f400183bd00964494043802719523ce47118d391f363d4c73780730116336c07d8fa513c61faa013c5172afa000c0258087004e34346f68e111c1600fe01f8248804f145caa086452afa000c1de84390b3e18540259125010e009c68b8e5d1b0239e472a808b05ca03ec03984a903a60d342168e80804f01947af8d2d1e4a02642548cdb007e1fc42e08881004e136a032c7b105ca01943fd885d05020e84afe8125048647f4065895480834b2424c80411039021e1628008810302045d24005810e18e44d580050ca9021e3a2877509b21c2c405877d0eae3f3476680b51f6a3f645bf854d1f7a043c7f584231bb60b4c07f8f1d0cda021c05d8f40810f025404340b59d9a3f343a2877509b21c2c405877d016a38ac0d88ddb01fe02ec05b8f408177) (ReplayFast.packedGroup 5 0xe9414e847b05210046025801500c602b4008800f000e0eec1d4964309a90056007807700323ecc1d480148033003c1d280158302457401a857c802301dc7d9400f80ee00c4005828f051a001c1df804b001d002e03b800a801f015422591090081002609d8eb0800f02440038379128d001e03b800b0062012c04881390f02001c1d283a3077e0e4c004828d051e01a488485dd0efa1a344de894712b224bc39c82950dea1ecc48088ff11fa444c46d87d30dae199428a90e680130eec03b800b0062012c04881390f02001c1d283a3077e127c0c0856b013e265c4d085010012247c4a6895f0dbe4e8c2d896ee8013061c39b894725ba2562003c0ab072609e4003891912da251c02e81f110aa2084108400780ee002c018804b012204e405583bf051a0a14147844b22120edc034807b022a17744de80310016442476d868d00660244497896d128e170c472897d0e6e024c0478996800b00143a087bb0dfe49842ee883b21b600243c38091000e00bc50e8a231436156c27c827f0dde0a5c3468ad1140d002604880050e820034b4880070f0200143a087bb0dfe498486d896d029e00244ac898b132e26cc4a3829500990026015896c800b024486d8019002225ac002965d24c21d043dd86ff0bba2a345438009001e256491b873d187100463a0883b001a02444d5802f125d003e6a58045065a1c4418c400985820192003c00d13550016930878b0a7e020c00c965d0e821eec37f86c70d6e436c00689ab15d2017c00d8009002225a49938c6301da00ec00a800f09b202340cd800700b208ec05394eb000a29da004d2610a7e1d04b2e80190262003402f808301a2493c004815680374984b2e800d00be14fc022800d1356436c0088969065a016200cc02b24c2006429f87410f761b1c86d82830052097200cc00d21b60064008806d2cba2bdc3a087bb0dfe1b1c41d802b000e07041ea801b01360d9200dc00d237a2ba402f8564803359743a087bb0dfe1b1c86d800d0f1641b491292ab06ba09848528721025e010c00c805f01a2057c0168ef680331dd4b898552802301b41e38577244e469a001c71107aa045418c8002800f002c00380110eae1022008c019135626e41dd90db078a012cac786ff002201b400d8c5b205e2564033863b2d1e381200dc74121b6044401e9062803340ac4dc401180821df44b481e926ce1a7c148843d0452497404440078776002c93080ae80074b5400881710c8a192c327804b0236006400d8007000615cc884806b0ece079400f8021001a467402483bd2036014a010c6450c96193c1f780a51f7e0084b0d401f8036000c00c864b0072))) (q (ReplayFast.packedGroup 4 0x5a40b8843700fe1a640908fdf133d001e0068947019e02444b6837305ba001c4cb856b00fa00941fd899f02d201fa003c0912e2a001a006c09112da0dcc9338997001a0e2403c806512b20e4c80b400da4ce265c26c82af012225b41b98919285623ac47c800d12b21d1c023927700c2008c39b8575125e00e41a98fff00e2061a006c091157e001e80b89bd07260032000c9ab01220d0c04589bd002200ac4ac87390002499c1be923b29c600dc0b6892f0726001c37a8ed50f6655f447e95dd0fa64abc48c40018056256404589bd0122251c1bc80cf052a003c497839b002624640fc837f160236f46da81390a4a001c000401392b20a5404883790025003e04883790f1e003c48c8013a85620dc4784011802626aa007d4bf06fe14a2005c3ab00090026017896c800f002c00383bb077e004400a80ad001e0a2403d91090012493a007c015015a0044007800707760efc025953f052204dc23d4015802a001c0089267001e01dc1dd804b00c615d42b9919b1a3a0eda00ac011001e001c1dd83bf00960e9414e818108f601ec0318015003a024200ac04b0022003c1d28181077e0eec003829d08f601ec031915d10822fe493384d900ee015c06e94df01a61d0c2068363002e57fc26686128023003c00383bb0096005403180ad0022) (q (ReplayFast.packedGroup 2 0xe9c004400380021f2404840018002171c04840019356000400189b900a200c2001c09112da0dcc0068947052e033c0038959001e265c27c800b137a1cdc80c80a907264b8444485210ab23b6c3468061065a03443a380910f0227cc14289b300060254185400f865a02442b580251d8e0fec76d88ef01d2) (ReplayFast.packedGroup 0 0x180970001000e0488001004e24bc00189b9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36656 : (runProg 6 (evenMask 217) (s36656,get4 s36656 0) p36656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h56 h64 h78 h79 h96 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4105 u15 15) u56 56) u79 79) u120 120)
  have u66 := (R (R (R (R Z4106 u15 15) u56 56) u79 79) u120 120)
  have u3 := (R (R (R (R Z4107 u15 15) u56 56) u79 79) u120 120)
  have u67 := (R (R (R (R Z4108 u15 15) u56 56) u79 79) u120 120)
  have u14 := (R (R (R (R (R Z4747 u15 15) u56 56) u78 78) u79 79) u120 120)
  have u42 := (R (R (R (R (R Z5017 u15 15) u56 56) u79 79) u106 106) u120 120)
  have u50 := (R (R (R (R (R Z5043 u15 15) u56 56) u79 79) u114 114) u120 120)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s36656 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),Z5194,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1788 u3 3),Z6494,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2435,Z7217,Z2435,Z2435⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z3696,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5525,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1959,Z6749,Z1959,Z1959⟩,⟨Z2659,Z7393,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1377,(R (R Z5864 u56 56) u120 120),Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),Z7579,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5000 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1530 96),Z6210,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2294 u106 106),Z7073,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7750,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,(R (R Z5294 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z6562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2461,Z7260,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z367 68),Z3737,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z5675,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1976,Z6777,Z1976,Z1976⟩,⟨(R Z2716 u114 114),Z7435,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z599,(R (R Z4921 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1420 u32 32),Z5998,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6967,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z2944 121),Z7627,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z917,(R (R (R (R Z5032 u15 15) u56 56) u79 79) u120 120),Z917,Z917⟩,⟨(R (R Z1578 u15 15) u32 32),Z6278,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2345,Z7108,Z2345,Z2345⟩,⟨(R Z3206 u128 128),Z7789,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3575,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,Z5338,Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2484,Z7304,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z427 65),Z3787,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5721 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2018,Z6813,Z2018,Z2018⟩,⟨(R u117 Z2742 117),Z7464,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4944 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1444,Z6078,Z1444,Z1444⟩,⟨Z2223,Z7013,Z2223,Z2223⟩,⟨(R u121 Z3026 121),Z7678,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5055 u15 15) u79 79),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u96 Z1638 96),Z6338,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u14 Z2364 14),Z7135,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3263,Z7827,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1166,Z5417,Z1166,Z1166⟩,⟨(R u117 Z1914 117),Z6722,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7354,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z517 u3 3),Z3841,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1344,Z5809,Z1344,Z1344⟩,⟨Z2058,Z6851,Z2058,Z2058⟩,⟨(R u53 Z2763 53),Z7508,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z674 14),(R (R Z4967 u15 15) u79 79),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1497,Z6138,Z1497,Z1497⟩,⟨(R u42 Z2254 42),Z7053,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u64 Z3070 64),Z7720,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5134 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1694 65),Z6414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,Z7167,Z2403,Z2403⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5206,Z1076,Z1076⟩,⟨Z1802,Z6510,Z1802,Z1802⟩,⟨Z2444,Z7228,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z339 4),Z3713,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),Z5540,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1964,Z6760,Z1964,Z1964⟩,⟨Z2663,Z7406,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z566 4),Z3892,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1388,Z5872,Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z7588,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u50 Z873 50),(R (R Z5005 u15 15) u79 79),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u96 Z1537 96),Z6226,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2318,Z7077,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7756,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3545,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1116,(R (R Z5309 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u4 Z1834 4),Z6586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2465,Z7280,Z2465,Z2465⟩⟩,⟨⟨(R u68 Z377 68),Z3754,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5685,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1986,Z6783,Z1986,Z1986⟩,⟨(R u53 Z2723 53),Z7441,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z644,(R (R Z4926 u15 15) u79 79),Z644,Z644⟩,⟨(R u96 Z1425 96),Z6014,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2194,Z6985,Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z7643,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z5037 u15 15) u79 79),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u96 Z1584 96),Z6294,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u42 Z2349 42),Z7118,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3211,Z7799,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3585,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z5369 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u53 Z1877 53),Z6666,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2491,Z7322,Z2491,Z2491⟩⟩,⟨⟨Z436,Z3803,Z436,Z436⟩,⟨Z1329,Z5727,Z1329,Z1329⟩,⟨Z2024,Z6825,Z2024,Z2024⟩,⟨(R u117 Z2747 117),Z7475,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4949 u15 15) u79 79),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1470,Z6094,Z1470,Z1470⟩,⟨Z2233,Z7027,Z2233,Z2233⟩,⟨(R u121 Z3036 121),Z7693,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z978 4),Z5076,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1646 96),Z6358,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u14 Z2368 14),Z7140,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3276 64),Z7837,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3647,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1174,Z5449,Z1174,Z1174⟩,⟨Z1937,Z6733,Z1937,Z1937⟩,⟨(R (R u50 (R Z2585 u49 49) 50) u58 58),Z7359,(R (R u50 (R Z2585 u49 49) 50) u58 58),(R (R u50 (R Z2585 u49 49) 50) u58 58)⟩⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,⟨Z1349,(R (R Z5819 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2071,Z6859,Z2071,Z2071⟩,⟨(R (R Z2805 u114 114) u120 120),Z7520,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z758,(R (R Z4972 u15 15) u79 79),Z758,Z758⟩,⟨Z1505,Z6154,Z1505,Z1505⟩,⟨Z2273,Z7058,Z2273,Z2273⟩,⟨Z3087,Z7730,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z1015 68),Z5158,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1712,Z6434,Z1712,Z1712⟩,⟨Z2409,Z7179,Z2409,Z2409⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5220,Z1098,Z1098⟩,⟨(R Z1813 u67 67),Z6534,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2452 u79 79),Z7244,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1231 u120 120),(R (R Z5581 u56 56) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1968,Z6767,Z1968,Z1968⟩,⟨(R u50 Z2670 50),Z7417,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4909 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1392,Z5966,Z1392,Z1392⟩,⟨(R u42 Z2138 42),Z6919,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2934 121),Z7600,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z891,(R (R Z5011 u15 15) u79 79),Z891,Z891⟩,⟨(R Z1551 u78 78),Z6246,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2322,Z7085,Z2322,Z2322⟩,⟨Z3158,Z7763,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,Z5322,Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z6610,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2469,Z7294,Z2469,Z2469⟩⟩,⟨⟨Z387,Z3775,Z387,Z387⟩,⟨Z1299,(R (R Z5702 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2005,Z6788,Z2005,Z2005⟩,⟨(R u53 Z2729 53),Z7449,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4934 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1430,Z6030,Z1430,Z1430⟩,⟨Z2210,Z6992,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z7647,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z952,(R (R Z5041 u15 15) u79 79),Z952,Z952⟩,⟨Z1592,Z6310,Z1592,Z1592⟩,⟨(R u42 Z2354 42),Z7125,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u64 Z3221 64),Z7805,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3591,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5389,Z1157,Z1157⟩,⟨(R u53 Z1888 53),Z6690,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2501 u128 128),Z7333,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z3809,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1335,(R (R Z5743 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2028,Z6834,Z2028,Z2028⟩,⟨(R u117 Z2751 117),Z7481,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4954 u15 15) u79 79),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1475,Z6114,Z1475,Z1475⟩,⟨Z2238,Z7039,Z2238,Z2238⟩,⟨(R u121 Z3040 121),Z7700,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z986 4),Z5090,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6374,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2388,Z7154,Z2388,Z2388⟩,⟨Z3317,Z7849,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z3674,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1178,Z5480,Z1178,Z1178⟩,⟨Z1946,Z6738,Z1946,Z1946⟩,⟨(R Z2635 u49 49),Z7367,(R Z2635 u49 49),(R Z2635 u49 49)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3876,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1367,(R (R Z5833 u56 56) u120 120),Z1367,Z1367⟩,⟨(R Z2080 u120 120),Z6870,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2819 53),Z7557,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4977 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨Z2278,Z7064,Z2278,Z2278⟩,⟨Z3094,Z7736,Z3094,Z3094⟩⟩,⟨⟨(R u53 Z1032 53),Z5170,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6456,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R Z5254 u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z1817 u67 67),Z6546,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u64 Z2457 64),Z7252,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u4 Z353 4),Z3730,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z5585,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1972,Z6773,Z1972,Z1972⟩,⟨Z2701,Z7424,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4917 u15 15) u56 56) u79 79) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),Z5982,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u42 Z2149 42),Z6934,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2939 121),Z7618,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z5026 u15 15) u79 79),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1568,Z6262,Z1568,Z1568⟩,⟨Z2334,Z7096,Z2334,Z2334⟩,⟨(R Z3183 u58 58),Z7782,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨Z175,Z3568,Z175,Z175⟩,⟨Z1124,Z5328,Z1124,Z1124⟩,⟨(R u68 Z1857 68),Z6630,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2473 64),Z7298,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3782,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u58 58),Z5707,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2010,Z6796,Z2010,Z2010⟩,⟨(R u117 Z2738 117),Z7456,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4938 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1435,Z6046,Z1435,Z1435⟩,⟨Z2219,Z7005,Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z7656,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z964 u67 67),(R (R (R (R Z5051 u15 15) u56 56) u79 79) u120 120),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u96 Z1633 96),Z6326,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u14 Z2358 14),Z7131,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R Z3258 u128 128),Z7812,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u14 Z242 14),Z3596,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1162,(R (R Z5408 u56 56) u120 120),Z1162,Z1162⟩,⟨(R u117 Z1907 117),Z6716,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2505 u128 128),Z7344,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z3835,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1339,Z5789,Z1339,Z1339⟩,⟨(R Z2053 u56 56),Z6843,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 (R u50 Z2759 50) 53),Z7496,(R u53 (R u50 Z2759 50) 53),(R u53 (R u50 Z2759 50) 53)⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R (R Z4962 u15 15) u56 56) u79 79) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2242,Z7044,Z2242,Z2242⟩,⟨(R u64 Z3057 64),Z7714,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5111 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),Z6390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7160,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3341⟩⟩,⟨⟨⟨Z323,Z3689,Z323,Z323⟩,⟨Z1182,(R (R Z5504 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1952,Z6743,Z1952,Z1952⟩,⟨Z2647,Z7384,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R (R Z5843 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6876,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2843 117),Z7568,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4995 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u14 Z1519 14),Z6194,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2290 u106 106),Z7069,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3101 u128 128),Z7743,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5188 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1764 u66 66) u106 106) u114 114),Z6474,(R (R (R Z1764 u66 66) u106 106) u114 114),(R (R (R Z1764 u66 66) u106 106) u114 114)⟩,⟨Z2429,Z7198,Z2429,Z2429⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),Z5196,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1789 u3 3),Z6498,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2438,Z7218,Z2438,Z2438⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3707,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1209,(R (R Z5528 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1961,Z6754,Z1961,Z1961⟩,⟨Z2660,Z7395,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1379,Z5866,Z1379,Z1379⟩,⟨(R u57 Z2100 57),Z6888,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2848 117),Z7582,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z859,(R (R Z5001 u15 15) u79 79),Z859,Z859⟩,⟨Z1531,Z6214,Z1531,Z1531⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7751,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3534,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1113,(R (R Z5303 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u4 Z1828 4),Z6570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2462 64),Z7261,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3738,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),Z5680,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨(R Z2717 u120 120),Z7438,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4922 u15 15) u79 79),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1421 96),Z6002,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6972,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2945 121),Z7633,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z922,(R (R Z5033 u15 15) u79 79),Z922,Z922⟩,⟨(R u96 Z1580 96),Z6280,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2346,Z7109,Z2346,Z2346⟩,⟨(R Z3207 u128 128),Z7791,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3581,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z5339,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z6654,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2485,Z7305,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,Z5722,Z1325,Z1325⟩,⟨Z2020,Z6814,Z2020,Z2020⟩,⟨(R u117 Z2743 117),Z7469,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4945 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1447,Z6082,Z1447,Z1447⟩,⟨Z2224,Z7018,Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z7682,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z970,(R (R Z5056 u15 15) u79 79),Z970,Z970⟩,⟨(R u96 Z1640 96),Z6342,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u42 Z2365 42),Z7137,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u64 Z3265 64),Z7833,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3642,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1167,(R (R Z5427 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u117 Z1917 117),Z6725,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u50 Z2576 50),Z7356,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z3854,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1346,(R (R Z5811 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2061,Z6852,Z2061,Z2061⟩,⟨(R u117 Z2787 117),Z7510,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4968 u15 15) u79 79),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1498,Z6142,Z1498,Z1498⟩,⟨(R u42 Z2256 42),Z7055,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u64 Z3071 64),Z7724,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z1010 68),Z5137,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1698 65),Z6418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,Z7168,Z2404,Z2404⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,Z5213,Z1087,Z1087⟩,⟨Z1803,Z6514,Z1803,Z1803⟩,⟨(R Z2449 u79 79),Z7234,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u4 Z340 4),Z3716,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R (R Z5555 u56 56) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1965,Z6761,Z1965,Z1965⟩,⟨Z2665,Z7407,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4905 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z6908,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7592,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u50 Z877 50),(R (R (R (R Z5008 u15 15) u56 56) u79 79) u120 120),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u96 Z1539 96),Z6234,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2319,Z7078,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7759,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3546,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,Z5311,Z1117,Z1117⟩,⟨(R u4 Z1836 4),Z6594,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2466 64),Z7283,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3756,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5689 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1995,Z6784,Z1995,Z1995⟩,⟨(R u53 Z2724 53),Z7444,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z645,(R (R Z4928 u15 15) u79 79),Z645,Z645⟩,⟨(R u96 Z1426 96),Z6016,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2196,Z6986,Z2196,Z2196⟩,⟨(R (R Z2998 u106 106) u114 114),Z7644,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R Z941 u3 3),(R (R (R (R Z5038 u15 15) u56 56) u79 79) u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u96 Z1586 96),Z6298,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2351,Z7119,Z2351,Z2351⟩,⟨(R u64 Z3217 64),Z7800,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3586,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z5371,Z1146,Z1146⟩,⟨(R u53 Z1879 53),Z6674,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2493,Z7323,Z2493,Z2493⟩⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,⟨Z1330,(R (R Z5728 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2025,Z6826,Z2025,Z2025⟩,⟨(R u117 Z2748 117),Z7476,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4950 u15 15) u79 79),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1471,Z6102,Z1471,Z1471⟩,⟨Z2234,Z7028,Z2234,Z2234⟩,⟨(R u121 Z3037 121),Z7694,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z980 4),Z5079,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1649 96),Z6362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2376,Z7141,Z2376,Z2376⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7843,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3649,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1175,(R (R Z5450 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1939,Z6735,Z1939,Z1939⟩,⟨Z2613,Z7360,Z2613,Z2613⟩⟩,⟨⟨Z535,Z3873,Z535,Z535⟩,⟨Z1351,Z5821,Z1351,Z1351⟩,⟨(R Z2077 u120 120),Z6860,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2806,Z7522,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4974 u15 15) u79 79),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u14 Z1506 14),Z6158,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2274,Z7059,Z2274,Z2274⟩,⟨Z3088,Z7733,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5161 u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u50 Z1718 50),Z6442,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨Z2412,Z7183,Z2412,Z2412⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5231 u56 56) u120 120),Z1100,Z1100⟩,⟨(R Z1814 u67 67),Z6535,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2453 u79 79),Z7246,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u4 Z347 4),Z3725,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5582 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1969,Z6768,Z1969,Z1969⟩,⟨(R u50 Z2680 50),Z7418,(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4910 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1393,Z5970,Z1393,Z1393⟩,⟨(R u42 Z2140 42),Z6922,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2936 121),Z7601,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z895,(R (R Z5021 u15 15) u79 79),Z895,Z895⟩,⟨Z1553,Z6250,Z1553,Z1553⟩,⟨Z2323,Z7086,Z2323,Z2323⟩,⟨(R u64 Z3172 64),Z7766,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3551,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R (R Z5323 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u68 Z1851 68),Z6614,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2470 64),Z7295,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5703 u56 56) u120 120),Z1300,Z1300⟩,⟨Z2007,Z6789,Z2007,Z2007⟩,⟨(R u53 Z2735 53),Z7450,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4935 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1431 96),Z6034,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2212,Z6995,Z2212,Z2212⟩,⟨(R u57 Z3003 57),Z7648,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z954,(R (R (R (R Z5047 u15 15) u56 56) u79 79) u120 120),Z954,Z954⟩,⟨Z1594,Z6314,Z1594,Z1594⟩,⟨(R u42 (R u14 Z2355 14) 42),Z7126,(R u42 (R u14 Z2355 14) 42),(R u42 (R u14 Z2355 14) 42)⟩,⟨Z3237,Z7806,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z225,Z3593,Z225,Z225⟩,⟨Z1158,(R (R Z5393 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u117 Z1900 117),Z6694,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2502,Z7334,Z2502,Z2502⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z3823,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1336,(R (R Z5748 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2029,Z6835,Z2029,Z2029⟩,⟨(R u117 Z2752 117),Z7483,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4957 u15 15) u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1476,Z6118,Z1476,Z1476⟩,⟨Z2239,Z7040,Z2239,Z2239⟩,⟨(R u121 Z3041 121),Z7701,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5098 u56 56) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6378,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7155,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3331⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3675,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1179,(R (R Z5484 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1948,Z6739,Z1948,Z1948⟩,⟨(R Z2639 u49 49),Z7373,(R Z2639 u49 49),(R Z2639 u49 49)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z3877,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1369,(R (R Z5834 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2081 u120 120),Z6871,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2820 53),Z7561,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4978 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1510 14),Z6178,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2285,Z7065,Z2285,Z2285⟩,⟨Z3098,Z7737,Z3098,Z3098⟩⟩,⟨⟨(R u53 Z1038 53),Z5171,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6462,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R Z2423 u15 15),Z7193,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3505,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1105,(R (R Z5264 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1818,Z6550,Z1818,Z1818⟩,⟨Z2458,Z7253,Z2458,Z2458⟩⟩,⟨⟨(R u68 Z361 68),Z3732,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),Z5586,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1973,Z6774,Z1973,Z1973⟩,⟨(R (R Z2713 u114 114) u120 120),Z7428,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4918 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1417 u32 32),Z5986,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u42 Z2151 42),Z6940,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2940 121),Z7620,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R (R Z5027 u15 15) u79 79),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨Z1571,Z6266,Z1571,Z1571⟩,⟨Z2336,Z7098,Z2336,Z2336⟩,⟨Z3203,Z7783,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3569,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,Z5329,Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z6634,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2474 64),Z7301,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3783,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1311 u58 58),Z5717,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2011,Z6802,Z2011,Z2011⟩,⟨(R u117 Z2739 117),Z7457,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4940 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1436,Z6054,Z1436,Z1436⟩,⟨Z2220,Z7009,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z7663,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z966 u67 67),(R (R (R (R Z5052 u15 15) u56 56) u79 79) u120 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u96 Z1634 96),Z6330,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u42 Z2359 42),Z7132,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3259 u128 128),Z7819,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u14 Z243 14),Z3606,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1163,(R (R Z5413 u56 56) u120 120),Z1163,Z1163⟩,⟨(R u117 Z1909 117),Z6718,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2506 u128 128),Z7348,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,⟨Z1340,Z5794,Z1340,Z1340⟩,⟨(R Z2055 u56 56),Z6844,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 (R u50 Z2760 50) 53),Z7499,(R u53 (R u50 Z2760 50) 53),(R u53 (R u50 Z2760 50) 53)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4963 u15 15) u79 79),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1487,Z6130,Z1487,Z1487⟩,⟨(R u42 Z2243 42),Z7048,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u64 Z3058 64),Z7715,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z5112,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1672 1),Z6394,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7163,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3691,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R Z1203 u32 32),(R (R Z5505 u56 56) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1954,Z6744,Z1954,Z1954⟩,⟨Z2648,Z7388,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1374,(R (R Z5847 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6878,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2844 117),Z7574,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4997 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u14 Z1520 14),Z6198,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2291 u106 106),Z7070,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3102,Z7744,Z3102,Z3102⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5189 u56 56) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨Z2430,Z7199,Z2430,Z2430⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z5203,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1790 u3 3),Z6502,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2439,Z7221,Z2439,Z2439⟩⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨(R u96 Z1210 96),Z5533,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1962,Z6755,Z1962,Z1962⟩,⟨Z2661,Z7401,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z563 4),Z3889,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1385,(R (R Z5870 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7584,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z864,(R (R Z5003 u15 15) u79 79),Z864,Z864⟩,⟨Z1533,Z6218,Z1533,Z1533⟩,⟨Z2299,Z7075,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7754,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1114,(R (R Z5307 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u4 Z1831 4),Z6578,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2463,Z7263,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z372 68),Z3739,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R (R Z5683 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,⟨(R (R Z2718 u114 114) u120 120),Z7439,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4923 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1422,Z6006,Z1422,Z1422⟩,⟨(R (R u42 Z2162 42) u58 58),Z6976,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2973 121),Z7639,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z935,(R (R Z5034 u15 15) u79 79),Z935,Z935⟩,⟨(R u96 Z1581 96),Z6282,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2347,Z7114,Z2347,Z2347⟩,⟨(R Z3208 u128 128),Z7792,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3582,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z5359 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1865,Z6658,Z1865,Z1865⟩,⟨Z2487,Z7310,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z430 65),Z3797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,Z5723,Z1326,Z1326⟩,⟨Z2021,Z6819,Z2021,Z2021⟩,⟨(R u117 Z2744 117),Z7470,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4947 u15 15) u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1450,Z6086,Z1450,Z1450⟩,⟨Z2225,Z7022,Z2225,Z2225⟩,⟨(R u121 Z3028 121),Z7688,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z973 4),Z5061,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1643 96),Z6350,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u42 (R u14 Z2366 14) 42),Z7138,(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨(R u64 Z3267 64),Z7834,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3644,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1169,Z5428,Z1169,Z1169⟩,⟨Z1924,Z6727,Z1924,Z1924⟩,⟨(R (R u50 (R Z2581 u49 49) 50) u58 58),Z7357,(R (R u50 (R Z2581 u49 49) 50) u58 58),(R (R u50 (R Z2581 u49 49) 50) u58 58)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z3861,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1347,(R (R Z5812 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2065,Z6853,Z2065,Z2065⟩,⟨(R u117 Z2788 117),Z7513,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4970 u15 15) u79 79),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1499,Z6146,Z1499,Z1499⟩,⟨Z2261,Z7056,Z2261,Z2261⟩,⟨Z3072,Z7725,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z1012 68),Z5139,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1700 65),Z6426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,Z7170,Z2406,Z2406⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3488,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1088,Z5215,Z1088,Z1088⟩,⟨Z1805,Z6518,Z1805,Z1805⟩,⟨(R Z2450 u79 79),Z7238,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u4 Z341 4),Z3718,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R (R Z5562 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1966,Z6764,Z1966,Z1966⟩,⟨Z2666,Z7412,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4906 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1390,Z5958,Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z6913,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z7593,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u50 Z882 50),(R (R Z5009 u15 15) u79 79),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u96 Z1541 96),Z6238,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2320,Z7079,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7760,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3547,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z5313,Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z6602,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2467,Z7285,Z2467,Z2467⟩⟩,⟨⟨(R u68 Z379 68),Z3757,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1282,Z5691,Z1282,Z1282⟩,⟨Z2003,Z6786,Z2003,Z2003⟩,⟨(R u53 Z2725 53),Z7447,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4930 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1427 96),Z6018,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2198,Z6988,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7645,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5039 u15 15) u79 79),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u96 Z1588 96),Z6302,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u14 Z2352 14),Z7123,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u64 Z3218 64),Z7803,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3587,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z5386 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u53 Z1881 53),Z6678,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2495,Z7327,Z2495,Z2495⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z3806,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1331,Z5729,Z1331,Z1331⟩,⟨Z2026,Z6829,Z2026,Z2026⟩,⟨(R u117 Z2749 117),Z7479,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4951 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1472,Z6106,Z1472,Z1472⟩,⟨Z2236,Z7031,Z2236,Z2236⟩,⟨(R u121 Z3038 121),Z7695,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5084 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1653 96),Z6366,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2377,Z7142,Z2377,Z2377⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z7844,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨Z281,Z3651,Z281,Z281⟩,⟨Z1176,(R (R Z5477 u56 56) u120 120),Z1176,Z1176⟩,⟨Z1942,Z6736,Z1942,Z1942⟩,⟨Z2623,Z7365,Z2623,Z2623⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3874,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1358,(R (R Z5828 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2078,Z6865,Z2078,Z2078⟩,⟨(R u53 Z2817 53),Z7528,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R (R Z4975 u15 15) u56 56) u79 79) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2275,Z7062,Z2275,Z2275⟩,⟨Z3092,Z7734,Z3092,Z3092⟩⟩,⟨⟨Z1023,Z5163,Z1023,Z1023⟩,⟨(R u50 (R u42 Z1720 42) 50),Z6450,(R u50 (R u42 Z1720 42) 50),(R u50 (R u42 Z1720 42) 50)⟩,⟨Z2413,Z7184,Z2413,Z2413⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z5232,Z1101,Z1101⟩,⟨(R Z1815 u67 67),Z6538,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2454,Z7248,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z351 4),Z3727,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z5583 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1970,Z6769,Z1970,Z1970⟩,⟨(R Z2691 u56 56),Z7419,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4913 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z5974,Z1394,Z1394⟩,⟨(R u42 Z2141 42),Z6923,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2937 121),Z7603,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z901,(R (R Z5022 u15 15) u79 79),Z901,Z901⟩,⟨Z1564,Z6254,Z1564,Z1564⟩,⟨Z2325,Z7090,Z2325,Z2325⟩,⟨(R u64 Z3173 64),Z7773,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3563,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,Z5324,Z1122,Z1122⟩,⟨(R u68 Z1853 68),Z6618,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2471 64),Z7296,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z5704 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2008,Z6790,Z2008,Z2008⟩,⟨(R u53 (R Z2736 u49 49) 53),Z7451,(R u53 (R Z2736 u49 49) 53),(R u53 (R Z2736 u49 49) 53)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4936 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1432 96),Z6038,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2215,Z6997,Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z7649,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z958,(R (R Z5048 u15 15) u79 79),Z958,Z958⟩,⟨Z1597,Z6318,Z1597,Z1597⟩,⟨Z2356,Z7128,Z2356,Z2356⟩,⟨Z3256,Z7808,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z228,Z3594,Z228,Z228⟩,⟨Z1160,Z5396,Z1160,Z1160⟩,⟨(R u117 Z1903 117),Z6702,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2503 u128 128),Z7339,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3830,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1337,(R (R Z5749 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2032,Z6836,Z2032,Z2032⟩,⟨Z2753,Z7484,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4958 u15 15) u79 79),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1479,Z6119,Z1479,Z1479⟩,⟨Z2240,Z7042,Z2240,Z2240⟩,⟨Z3050,Z7703,Z3050,Z3050⟩⟩,⟨⟨(R u4 Z989 4),Z5103,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6382,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7158,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z3677,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1180,(R (R Z5490 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1949,Z6741,Z1949,Z1949⟩,⟨Z2645,Z7379,Z2645,Z2645⟩⟩,⟨⟨Z546,Z3878,Z546,Z546⟩,⟨Z1370,Z5835,Z1370,Z1370⟩,⟨(R Z2082 u120 120),Z6874,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2821 53),Z7564,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4991 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u14 Z1517 14),Z6186,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2287,Z7066,Z2287,Z2287⟩,⟨(R Z3099 u128 128),Z7738,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5174 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z6466,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R Z2426 u15 15),Z7196,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3527,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1107,(R (R Z5281 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u4 Z1822 4),Z6554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,Z7254,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z365 68),Z3733,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5656,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1974,Z6775,Z1974,Z1974⟩,⟨(R (R Z2714 u114 114) u120 120),Z7430,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4919 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1418,Z5990,Z1418,Z1418⟩,⟨(R u42 Z2154 42),Z6942,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2942 121),Z7623,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R Z5028 u15 15) u79 79),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6270,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2342,Z7103,Z2342,Z2342⟩,⟨Z3204,Z7787,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3570,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,Z5333,Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z6638,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2481,Z7302,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z422 65),Z3784,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u58 58),Z5718,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2012,Z6808,Z2012,Z2012⟩,⟨(R u117 Z2740 117),Z7462,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4941 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1438 96),Z6070,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2221,Z7010,Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z7673,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z967 u67 67),(R (R (R (R Z5053 u15 15) u56 56) u79 79) u120 120),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u96 Z1635 96),Z6334,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u42 Z2360 42),Z7133,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3260 u128 128),Z7823,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u14 Z248 14),Z3611,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1164,(R (R Z5414 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u117 Z1911 117),Z6719,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7349,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z3839,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1341,(R (R Z5807 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2056 u56 56),Z6845,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2761 53),Z7501,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4964 u15 15) u79 79),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1495,Z6134,Z1495,Z1495⟩,⟨(R u42 Z2245 42),Z7049,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3062,Z7718,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z1004 68),Z5130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1674 1),Z6402,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3692,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R Z1205 u56 56),Z5506,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,⟨Z2649,Z7390,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,(R (R Z5848 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6879,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2845 117),Z7576,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4998 u15 15) u56 56) u79 79) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1527 96),Z6202,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2292 u106 106),Z7071,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3103 u128 128),Z7745,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u117 Z1062 117),Z5190,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1782,Z6482,Z1782,Z1782⟩,⟨Z2432,Z7204,Z2432,Z2432⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,(R (R Z5204 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1797,Z6506,Z1797,Z1797⟩,⟨Z2441,Z7223,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z335 4),Z3712,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R (R Z5538 u56 56) u120 120),Z1211,Z1211⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,⟨Z2662,Z7403,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z564 4),Z3891,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1386,(R (R Z5871 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z6897,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u58 58),Z7586,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩⟩,⟨⟨(R u50 Z871 50),(R (R Z5004 u15 15) u79 79),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨Z1535,Z6222,Z1535,Z1535⟩,⟨Z2316,Z7076,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7755,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R (R Z5308 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u4 Z1833 4),Z6582,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2464 64),Z7278,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3741,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z5684,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1984,Z6782,Z1984,Z1984⟩,⟨(R u53 Z2721 53),Z7440,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4925 u15 15) u79 79),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1424,Z6010,Z1424,Z1424⟩,⟨Z2189,Z6978,Z2189,Z2189⟩,⟨(R u121 Z2976 121),Z7641,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5035 u15 15) u79 79),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u96 Z1583 96),Z6286,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2348,Z7115,Z2348,Z2348⟩,⟨Z3209,Z7797,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3583,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5362,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6662,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2489,Z7316,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5725,Z1328,Z1328⟩,⟨Z2023,Z6820,Z2023,Z2023⟩,⟨(R u117 Z2745 117),Z7474,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R (R Z4948 u15 15) u56 56) u79 79) u120 120),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1469,Z6090,Z1469,Z1469⟩,⟨Z2228,Z7023,Z2228,Z2228⟩,⟨(R u121 Z3029 121),Z7692,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5069 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1644 96),Z6354,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u42 (R u14 Z2367 14) 42),Z7139,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨(R u64 Z3270 64),Z7835,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3645,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1172,Z5447,Z1172,Z1172⟩,⟨Z1935,Z6732,Z1935,Z1935⟩,⟨(R (R u50 (R Z2582 u49 49) 50) u58 58),Z7358,(R (R u50 (R Z2582 u49 49) 50) u58 58),(R (R u50 (R Z2582 u49 49) 50) u58 58)⟩⟩,⟨⟨Z523,Z3866,Z523,Z523⟩,⟨Z1348,(R (R Z5813 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2067,Z6857,Z2067,Z2067⟩,⟨(R u117 Z2789 117),Z7518,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4971 u15 15) u79 79),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,⟨Z2267,Z7057,Z2267,Z2267⟩,⟨Z3086,Z7727,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z1013 68),Z5157,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1706,Z6430,Z1706,Z1706⟩,⟨Z2407,Z7173,Z2407,Z2407⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,Z5219,Z1090,Z1090⟩,⟨Z1808,Z6526,Z1808,Z1808⟩,⟨(R Z2451 u79 79),Z7242,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R (R Z5568 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1967,Z6766,Z1967,Z1967⟩,⟨(R u50 Z2668 50),Z7414,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4907 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,⟨(R Z2131 u106 106),Z6917,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z7599,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z5010 u15 15) u79 79),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1544,Z6242,Z1544,Z1544⟩,⟨Z2321,Z7080,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7761,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3548,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,Z5315,Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z6606,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2468 64),Z7287,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨Z1288,(R (R Z5698 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2004,Z6787,Z2004,Z2004⟩,⟨(R u53 Z2728 53),Z7448,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1429,Z6022,Z1429,Z1429⟩,⟨Z2207,Z6989,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z7646,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z948,(R (R Z5040 u15 15) u79 79),Z948,Z948⟩,⟨Z1590,Z6306,Z1590,Z1590⟩,⟨(R u42 Z2353 42),Z7124,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u64 Z3220 64),Z7804,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3589,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,Z5388,Z1156,Z1156⟩,⟨(R u53 Z1885 53),Z6682,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2498,Z7328,Z2498,Z2498⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z3808,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1334,Z5730,Z1334,Z1334⟩,⟨Z2027,Z6830,Z2027,Z2027⟩,⟨(R u117 Z2750 117),Z7480,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4952 u15 15) u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1473,Z6110,Z1473,Z1473⟩,⟨Z2237,Z7038,Z2237,Z2237⟩,⟨(R u121 Z3039 121),Z7699,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z984 4),Z5088,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6370,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2382,Z7148,Z2382,Z2382⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7846,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3671,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1177,Z5478,Z1177,Z1177⟩,⟨Z1945,Z6737,Z1945,Z1945⟩,⟨(R Z2634 u49 49),Z7366,(R Z2634 u49 49),(R Z2634 u49 49)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3875,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1363,Z5830,Z1363,Z1363⟩,⟨(R Z2079 u120 120),Z6869,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2818 53),Z7535,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4976 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u14 Z1508 14),Z6170,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2276,Z7063,Z2276,Z2276⟩,⟨Z3093,Z7735,Z3093,Z3093⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5168 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u50 (R u42 Z1729 42) 50),Z6454,(R u50 (R u42 Z1729 42) 50),(R u50 (R u42 Z1729 42) 50)⟩,⟨Z2415,Z7189,Z2415,Z2415⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨(R Z1816 u67 67),Z6542,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2456,Z7250,Z2456,Z2456⟩⟩,⟨⟨(R u4 Z352 4),Z3729,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5584,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1971,Z6770,Z1971,Z1971⟩,⟨Z2700,Z7420,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4914 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,Z5978,Z1398,Z1398⟩,⟨(R u42 Z2147 42),Z6928,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2938 121),Z7607,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z911 u66 66),(R (R (R (R Z5025 u15 15) u56 56) u79 79) u120 120),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1566,Z6258,Z1566,Z1566⟩,⟨Z2328,Z7091,Z2328,Z2328⟩,⟨(R u64 Z3174 64),Z7778,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3566,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1123,Z5325,Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2472,Z7297,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z415 65),Z3780,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z5705,Z1305,Z1305⟩,⟨Z2009,Z6791,Z2009,Z2009⟩,⟨(R u117 Z2737 117),Z7455,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4937 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1433 96),Z6042,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2216,Z6998,Z2216,Z2216⟩,⟨(R u57 Z3011 57),Z7650,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z961,(R (R Z5049 u15 15) u79 79),Z961,Z961⟩,⟨(R Z1605 u79 79),Z6322,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u14 Z2357 14),Z7129,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3257,Z7810,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u14 Z237 14),Z3595,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1161,(R (R Z5399 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u117 Z1905 117),Z6713,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2504 u128 128),Z7343,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z3833,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1338,Z5750,Z1338,Z1338⟩,⟨Z2052,Z6839,Z2052,Z2052⟩,⟨(R u53 (R u50 Z2758 50) 53),Z7491,(R u53 (R u50 Z2758 50) 53),(R u53 (R u50 Z2758 50) 53)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4959 u15 15) u79 79),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1481,Z6122,Z1481,Z1481⟩,⟨Z2241,Z7043,Z2241,Z2241⟩,⟨Z3052,Z7712,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z990 4),Z5108,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6386,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2398 u78 78),Z7159,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3337⟩⟩,⟨⟨⟨Z310,Z3682,Z310,Z310⟩,⟨Z1181,Z5500,Z1181,Z1181⟩,⟨Z1950,Z6742,Z1950,Z1950⟩,⟨Z2646,Z7383,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1372,Z5837,Z1372,Z1372⟩,⟨Z2083,Z6875,Z2083,Z2083⟩,⟨(R u53 Z2822 53),Z7567,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4993 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,Z6190,Z1518,Z1518⟩,⟨(R Z2289 u106 106),Z7068,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3100 u128 128),Z7739,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5183 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),Z6470,(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨Z2428,Z7197,Z2428,Z2428⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3530,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z5288 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u4 Z1825 4),Z6558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2460 64),Z7259,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3735,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5659 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1975,Z6776,Z1975,Z1975⟩,⟨(R (R Z2715 u114 114) u120 120),Z7434,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z595,(R (R Z4920 u15 15) u79 79),Z595,Z595⟩,⟨(R Z1419 u32 32),Z5994,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6961,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2943 121),Z7625,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R (R Z5029 u15 15) u79 79),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R (R Z1576 u15 15) u32 32),Z6274,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2344,Z7104,Z2344,Z2344⟩,⟨(R Z3205 u128 128),Z7788,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3574,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5336 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z6642,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2482,Z7303,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z424 65),Z3786,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,Z5720,Z1315,Z1315⟩,⟨Z2013,Z6809,Z2013,Z2013⟩,⟨(R u117 Z2741 117),Z7463,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4943 u15 15) u79 79),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1439 96),Z6074,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2222,Z7012,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7674,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z968 u67 67),(R (R Z5054 u15 15) u79 79),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u96 Z1637 96),Z6336,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u42 (R u14 Z2361 14) 42),Z7134,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R Z3261 u128 128),Z7824,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z1165,Z5416,Z1165,Z1165⟩,⟨(R u117 Z1913 117),Z6721,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7353,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3840,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1342,Z5808,Z1342,Z1342⟩,⟨Z2057,Z6846,Z2057,Z2057⟩,⟨(R u53 Z2762 53),Z7502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4965 u15 15) u79 79),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1496,Z6136,Z1496,Z1496⟩,⟨Z2248,Z7050,Z2248,Z2248⟩,⟨(R u64 Z3069 64),Z7719,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z5133,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1689 65),Z6406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,Z7165,Z2402,Z2402⟩,Z3353⟩⟩,⟨⟨⟨(R Z330 u67 67),Z3694,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5507,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1957,Z6746,Z1957,Z1957⟩,⟨Z2658,Z7392,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1376,(R (R Z5849 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6881,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 Z2846 117),Z7578,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4999 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1528 96),Z6206,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2293,Z7072,Z2293,Z2293⟩,⟨(R Z3104 u128 128),Z7749,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u117 Z1064 117),Z5191,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1787 u3 3),Z6486,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2433,Z7205,Z2433,Z2433⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36656 ok36656)
