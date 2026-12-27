import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31841 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227993) (lf 8191210129628363997196) (lf 90119)) (node (lf 33538393350157) (lf 95663149137948) (lf 882806687403638840) (lf 33538393350157)) (node (lf 52232104501263) (lf 138546787418156) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 1035951066443448416) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 8925904924) (lf 8191093041535610290198) (lf 11476885643)) (node (lf 34638307581975) (lf 1144031961552699420) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1144014369366392884) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 1130525562327777302) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 139647037456428) (lf 8117459189826991996954) (lf 10256632912558071889926)) (node (lf 16980091067) (lf 123157516910646) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 1008906378532257846) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310388959) (lf 1130506872911527992) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013838499) (lf 126452897726548) (lf 7231970443788607258660) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 136354877866086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 9298167931624653324364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 6124994649384040972300) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3506533) (lf 8560289126291302236172) (lf 1204363)) (node (lf 105015240155303) (lf 138546787024924) (lf 7969876248729490063420) (lf 105015240155303)) (node (lf 12396644407632502259728) (lf 1035923578652360750) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973843176) (lf 1022407284762116108) (lf 15973843176) (lf 15973843176))) (node (node (lf 1171471) (lf 11678048302) (lf 8191201127926667378710) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1144052852273938460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 981897974504865844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 1130504672277626912) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 102263641554996) (lf 792721500716531744) (lf 5972893719)) (node (lf 140200551866551) (lf 139650460008506) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245099727) (lf 1144014369366769718) (lf 122610245099727) (lf 122610245099727)) (node (lf 3416479) (lf 124807186874428) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 1144037459110920199) (lf 6936768496512700645414) (lf 56628540153895)) (node (lf 15638012103) (lf 1144009971319816236) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 9298140911126400680014) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 6051252709085342334988) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3424627) (lf 7010501416418004992014) (lf 1368199)) (node (lf 1369121227842846736) (lf 1008908577555300380) (lf 8117450202418946539582) (lf 1369121227842846736)) (node (lf 5973385285) (lf 9371783754641110941742) (lf 5973385285) (lf 5973385285)) (node (lf 111830139851395718072385586) (lf 1022405085873045518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 15436128358) (lf 6936696432321592819738) (lf 3288473613)) (node (lf 16711622809) (lf 11677368366) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1117010363385823284) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 1022418281489170468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738707987) (lf 1144014369836744758) (lf 7969849211738563002400) (lf 50031738707987)) (node (lf 104466222547104) (lf 136353267253326) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510338129) (lf 1135009369000935482) (lf 6510338129) (lf 6510338129)) (node (lf 3326221) (lf 1022435875822960708) (lf 3326221) (lf 3326221))) (node (node (lf 3825541159) (lf 11677319196) (lf 8117423167627042734118) (lf 3825541159)) (node (lf 14698504387) (lf 1135007169977434156) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1135026961187029076) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 7231862344203410636812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3539325) (lf 990869989521752078) (lf 1646737)) (node (lf 12550824099) (lf 1117005965339246620) (lf 8191345268403510935620) (lf 12550824099)) (node (lf 119311441649815) (lf 9371954891426951331886) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 1130491477466808342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 679955) (lf 112159112134700) (lf 8117360110635189665818) (lf 679955)) (node (lf 9224227824150620029082) (lf 13825065012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 1135033558256894004) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1022421580158320678) (lf 2072701) (lf 2072701))) (node (node (lf 4093911069) (lf 981896877879017548) (lf 8191345248612301635616) (lf 4093911069)) (node (lf 11953868503918762827842) (lf 138552827412566) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 123709890961569) (lf 9298086866831360507980) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 1022438076188426328) (lf 3490077) (lf 3490077))) (node (node (lf 15637815465) (lf 3490021404) (lf 882802289357127728) (lf 15637815465)) (node (lf 121509793849485) (lf 1144027563506122796) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 9371927891819419615318) (lf 2056363) (lf 2056363)) (node (lf 3490125) (lf 7231952416195958210572) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 8191237151226128269324) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1144009971319816220) (lf 990893079265935416) (lf 90673421238057828838834188)) (node (lf 122609439694991) (lf 1144040757645852716) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958119) (lf 9372081019704308629600) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 113258757996572) (lf 8191102048734865047574) (lf 42333143965709)) (node (lf 101717107957911) (lf 1135026961187029020) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 1116994970222805044) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 1022413882771505178) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 918829990421299246) (lf 8191345245313766752282) (lf 118207768879251)) (node (lf 69823216705591) (lf 138550679928886) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 8486466144289054965814) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443547838) (lf 1022424879901212728) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 1008923973335646294) (lf 8191201135623248773156) (lf 1351717)) (node (lf 4899528773) (lf 139654620758136) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 9372062994310682837068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506479) (lf 8191029985643268849676) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3539303) (lf 8117243010447808053262) (lf 1597587)) (node (lf 105015105904807) (lf 927841584031383580) (lf 7969885255928744820796) (lf 105015105904807)) (node (lf 6107603027) (lf 6863008546213539004462) (lf 6107603027) (lf 6107603027)) (node (lf 15973810352) (lf 1022420478901846028) (lf 15973810352) (lf 15973810352))) (node (node (lf 113811198713999) (lf 12214919222) (lf 8191210135125922136086) (lf 113811198713999)) (node (lf 66524279136309) (lf 12482723884) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350227) (lf 1117005965339246644) (lf 122610379350227) (lf 122610379350227)) (node (lf 2039929) (lf 1022424878290599968) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 9060515892) (lf 828750297735561248) (lf 3825475609)) (node (lf 12819341497) (lf 119860458373196) (lf 12819341497) (lf 12819341497)) (node (lf 9371954918371161194702) (lf 9372062982216054931510) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3547567) (lf 1022438074309378108) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 139646903238756) (lf 6936804525309719674918) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 113254932578348) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9298194954321929224270) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 6936696424625011425292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335897) (lf 3252619) (lf 8117360104038119899150) (lf 335897)) (node (lf 1450159) (lf 963882476215304220) (lf 972881979022901310) (lf 1450159)) (node (lf 48934106587159) (lf 8265069182209072152622) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007251) (lf 1130504671069667342) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 16912539772) (lf 8117288053041151606810) (lf 5436219409)) (node (lf 94905178124558541550665770) (lf 113261375242286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 119853479051316) (lf 53332555816989) (lf 53332555816989)) (node (lf 9187586568371679461560) (lf 1022424878559035428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102264984453258) (lf 102263507550266) (lf 7305793446681575456800) (lf 102264984453258)) (node (lf 97322144410151951708749891) (lf 14630469716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510321753) (lf 9371927876426256826426) (lf 6510321753) (lf 6510321753)) (node (lf 3178773) (lf 124807857963078) (lf 3178773) (lf 3178773))) (node (node (lf 7046766629) (lf 13690830876) (lf 8191246172719034187814) (lf 7046766629)) (node (lf 44535388921925) (lf 102261292744748) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 1135030259721961556) (lf 1958125) (lf 1958125)) (node (lf 3547567) (lf 8191093036038052151308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 6125012669280108625942) (lf 7379454317793767374980)) (node (lf 4094074931) (lf 119852807913500) (lf 990910671452045392) (lf 4094074931)) (node (lf 9076798002144061571270) (lf 9372062977818008420398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 1130504671606538262) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 5637505031) (lf 8117396139432208695322) (lf 14161207443)) (node (lf 1548349) (lf 15033172020) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 1144052852273938484) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104127525053) (lf 1130512369261789222) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6241624093) (lf 1135019265209892940) (lf 7969741127546529169444) (lf 6241624093)) (node (lf 112163609419908) (lf 126458467762266) (lf 112163609419908) (lf 112163609419908)) (node (lf 123709958095008) (lf 112156897607756) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326241) (lf 1130525567025397852) (lf 3326241) (lf 3326241))) (node (node (lf 3020251171) (lf 5637505052) (lf 999895880608383024) (lf 3020251171)) (node (lf 1062970472097464516) (lf 126450682986540) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501029) (lf 1135024762163855446) (lf 8389501029) (lf 8389501029)) (node (lf 3244369) (lf 7010609501709550452748) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 9518817198302440800262) (lf 3490139) (lf 8191246158425383026700) (lf 9518817198302440800262)) (node (lf 34637904994319) (lf 113254932578332) (lf 7231979464182001549372) (lf 34637904994319)) (node (lf 1071978770998051014) (lf 819750793317351470) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 9372063008604333998182) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797112474236461066) (lf 9060515868) (lf 7010591492808599076886) (lf 9887797112474236461066)) (node (lf 135802102669463) (lf 126450683117596) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930329) (lf 112155823800372) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 124804905173018) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 95666437914670) (lf 6789140497428692369440) (lf 963853893275631750)) (node (lf 1432213954964701238) (lf 12482936890) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364451407) (lf 8265123229802647207990) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523849825) (lf 1022438074040942648) (lf 8523849825) (lf 8523849825))) (node (node (lf 10773348923201055662114) (lf 1144031962157006934) (lf 7969849213937586257956) (lf 10773348923201055662114)) (node (lf 5436416069) (lf 837765192095219756) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1135020364117213262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 6789095450437302304780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3441003) (lf 6936669404126758780942) (lf 1351813)) (node (lf 8781505959783715651750) (lf 1008906378532012060) (lf 999902477678149692) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9297978763947629002798) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 1130511268005314572) (lf 958515) (lf 958515))) (node (node (lf 927837190414786694) (lf 13825531982) (lf 990874387568263190) (lf 927837190414786694)) (node (lf 11511308765289750265880) (lf 14362001452) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733373595) (lf 119852807913524) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121032761) (lf 990879885596262432) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416393367) (lf 139646432870407) (lf 7010609512704666730528) (lf 12416393367)) (node (lf 12819308705) (lf 138552156323916) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621446862) (lf 9150503897146556252218) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227913) (lf 1022424880303865918) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 1135033558995271782) (lf 8191183122324250886182) (lf 127005875364007)) (node (lf 6107521035) (lf 123151745187884) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129196200) (lf 1035945568885194836) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277113) (lf 720652911562194956) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253511) (lf 3187075) (lf 846754800640425998) (lf 1253511)) (node (lf 1466419) (lf 1035940071326973980) (lf 8191345265104976052286) (lf 1466419)) (node (lf 48934106488855) (lf 95664223191086) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1022425976594284558) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 95666437472300) (lf 8117306067439661121562) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 123156980039726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 123152013983796) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024123) (lf 137999715794980) (lf 1024123) (lf 1024123))) (node (node (lf 981886983751221386) (lf 1035930177802911802) (lf 891800692518862880) (lf 981886983751221386)) (node (lf 13624729795) (lf 16643981396) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 1116994970223149114) (lf 6510321697) (lf 6510321697)) (node (lf 3211543) (lf 1130525565549002822) (lf 3211543) (lf 3211543))) (node (node (lf 11342766245) (lf 14630469660) (lf 8191183127821809025072) (lf 11342766245)) (node (lf 51132727140365) (lf 112155823800364) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 139646433263700) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 7010555458514021908492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812062219) (lf 3244417) (lf 6789122477532624715798) (lf 1812062219)) (node (lf 4094074917) (lf 136347495596060) (lf 8560289168072744091736) (lf 4094074917)) (node (lf 9076798002144061472918) (lf 927841584031383604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1130507970141470742) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687635) (lf 126452763508780) (lf 7969840201240773361690) (lf 5704687635)) (node (lf 33539064438813) (lf 16912449588) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 9297996782744185028662) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548160517701820) (lf 1022438072832983078) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756950164750401552) (lf 1135020364721520718) (lf 8117360116132747804708) (lf 10625756950164750401552)) (node (lf 118210990497987) (lf 126458870415456) (lf 118210990497987) (lf 118210990497987)) (node (lf 843875) (lf 1144026463994544204) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 6493893502061884063756) (lf 3162407) (lf 3162407))) (node (node (lf 11745452195) (lf 6711246876) (lf 8191201146618365050936) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1135024762163740716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 8486511200076538052698) (lf 8389500973) (lf 8389500973)) (node (lf 3424597) (lf 7969840193544191967244) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 8117540246923703418892) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 123151745187868) (lf 8117423179721670639676) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 95663149187118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718383) (lf 1022395190134030348) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174300680324) (lf 139647037456412) (lf 7010609507207108591638) (lf 79174300680324)) (node (lf 135802505322647) (lf 1135033558256893980) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117012018962432152) (lf 112156897542196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130743) (lf 1130493677161185312) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1135002772669693998) (lf 7010510433512864399392) (lf 1253401)) (node (lf 12819292335) (lf 12483067962) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 9371954895824997842998) (lf 140202833862875) (lf 140202833862875)) (node (lf 211114689265784) (lf 1130507972691607612) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 92370051022980) (lf 1135026961925505114) (lf 8191237164420267802660) (lf 92370051022980)) (node (lf 7047094345) (lf 963865983540641836) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 9298122896727891165262) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 7969687071156861091852) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3285391) (lf 6493974567954688507918) (lf 319495)) (node (lf 8781505959233624260750) (lf 1135007169977434140) (lf 8560262131081817030716) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 8264979110216524578862) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007667) (lf 1022438071088152588) (lf 1007667) (lf 1007667))) (node (node (lf 2214731791) (lf 14630838362) (lf 6051252716781923729434) (lf 2214731791)) (node (lf 16711622839) (lf 15435874348) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 136347495596084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 1130525562998865952) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139161) (lf 981884783385329718) (lf 8191201133424225517600) (lf 14564139161)) (node (lf 12685025441) (lf 119860592590926) (lf 12685025441) (lf 12685025441)) (node (lf 6510338141) (lf 9150512904345811009594) (lf 6510338141) (lf 6510338141)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707362447494) (lf 1144050653854679160) (lf 8191201136722760400934) (lf 8486322024707362447494)) (node (lf 13758980235) (lf 837769590141796396) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1008926169741606996) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 8560009903114404757516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3416479) (lf 7305793436785970806798) (lf 1253509)) (node (lf 3959840787) (lf 963883575726948380) (lf 8117459212916736180292) (lf 3959840787)) (node (lf 119311441748119) (lf 9298122879135705120814) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 1022439170734014478) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 9060122668) (lf 8117315074638915878938) (lf 1204243)) (node (lf 103916399583387) (lf 139649654702126) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 136347495727156) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072827) (lf 1022413883576811558) (lf 2072827) (lf 2072827))) (node (node (lf 4093878299) (lf 1144016568860000314) (lf 990879885126402080) (lf 4093878299)) (node (lf 55531042021443) (lf 123159664394326) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510223393) (lf 9372062984415078187066) (lf 6510223393) (lf 6510223393)) (node (lf 3326231) (lf 124809468690512) (lf 3326231) (lf 3326231))) (node (node (lf 11879653541) (lf 16643981340) (lf 8191201142220318539824) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 1144026463994478636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1144050653250650196) (lf 1958059) (lf 1958059)) (node (lf 3342663) (lf 8117360102938608271372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624254603) (lf 1089564) (lf 8191075027137100775446) (lf 13624254603)) (node (lf 34638441930775) (lf 117654455762972) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1008906378532012084) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 137998776270870) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678521868306) (lf 138547391594540) (lf 7969849208440028119066) (lf 1243039678521868306)) (node (lf 68723570810925) (lf 113261912113206) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 9298077847537477845046) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523735135) (lf 124806381568048) (lf 8523735135) (lf 8523735135))) (node (node (lf 15100813457) (lf 123151745449991) (lf 7969822192339821985828) (lf 15100813457)) (node (lf 127008023044291) (lf 15435874404) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 8265123241897275113548) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 7969633027961332547596) (lf 3309863) (lf 3309863))) (node (node (lf 12550758539) (lf 139646432804892) (lf 7969849224932702535736) (lf 12550758539)) (node (lf 44535523106831) (lf 1144034160575987756) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 9298194960918998990938) (lf 16980484301) (lf 16980484301)) (node (lf 3424599) (lf 7305766414088694906892) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 8560145011103226118156) (lf 155655)) (node (lf 33538124849165) (lf 963865983540641820) (lf 8191237175415384080440) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 139646433263660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 1144037459110953056) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 3489890311) (lf 6936723451720333836310) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 1008926169741606940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297449857048) (lf 963872580610506804) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 1022405086678351898) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 95666437521454) (lf 990876586591518746) (lf 10256777027746147745798)) (node (lf 16912982202) (lf 12214632502) (lf 16912982202) (lf 16912982202)) (node (lf 53332690034767) (lf 1116992771199762486) (lf 53332690034767) (lf 53332690034767)) (node (lf 140203773386943) (lf 855785090914435128) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476983971) (lf 138547525812308) (lf 846766895268331556) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 138553901154406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 9298194953222417596492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 7010438364923710062604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3408231) (lf 6124994650483552600078) (lf 1335435)) (node (lf 97318524477583) (lf 139646432870428) (lf 8117450201319434911804) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 1116988373152989230) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723297968) (lf 1022408384273760268) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9961448974183116652550) (lf 1089588) (lf 855766397941694486) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 11677319212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1008919572671742004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1022420480244023328) (lf 16577781943) (lf 16577781943))) (node (node (lf 270361) (lf 112159112134708) (lf 8117360113933724549152) (lf 270361)) (node (lf 140200551866543) (lf 113263388508236) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612375) (lf 9298194941127789690934) (lf 140202699612375) (lf 140202699612375)) (node (lf 3449251) (lf 138001326407740) (lf 3449251) (lf 3449251))) (node (node (lf 56628540203047) (lf 126452763508836) (lf 7010555472807673069606) (lf 56628540203047)) (node (lf 14564270277) (lf 100059182432300) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 9371927887421373104206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 6125039685380314759180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3473779) (lf 6936723447322287325198) (lf 1630343)) (node (lf 1369121227708629008) (lf 1116994970222805020) (lf 8191237178713918963774) (lf 1369121227708629008)) (node (lf 6241820741) (lf 918829987132964910) (lf 6241820741) (lf 6241820741)) (node (lf 2023669) (lf 1022407284896333838) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 15436144742) (lf 7010483408616565243930) (lf 5435957261)) (node (lf 1116994424628641944) (lf 100067235512366) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555817045) (lf 1135024762163740724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531563521933528) (lf 1022420480512458788) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10404224881745549475850) (lf 1144014369970962486) (lf 8117423164328507850784) (lf 10404224881745549475850)) (node (lf 104465954111648) (lf 138552290541646) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332689952801) (lf 9298122885732774887482) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 1022438074846249028) (lf 3162383) (lf 3162383))) (node (node (lf 7046766631) (lf 426012) (lf 8191210143922015158310) (lf 7046766631)) (node (lf 14698504331) (lf 1144014369366392876) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1144034160575987796) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 738667310071709708) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1384601) (lf 3359103) (lf 8191327224318187470862) (lf 1384601)) (node (lf 12550824083) (lf 1135020364117164060) (lf 990900775847329862) (lf 12550824083)) (node (lf 122609976631447) (lf 1135002771931299886) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1022407285433204758) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 112155286667271) (lf 8191147086930162090010) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 688180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 1144040757645852724) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389369917) (lf 1130507971215212582) (lf 8389369917) (lf 8389369917))) (node (node (lf 6241394717) (lf 112159112331340) (lf 8560280130087163756576) (lf 6241394717)) (node (lf 918844288368394372) (lf 139652339056726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709958095064) (lf 963882476215369804) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211553) (lf 1022439175700070488) (lf 3211553) (lf 3211553))) (node (node (lf 15637881001) (lf 100059182366748) (lf 8117450194722365145136) (lf 15637881001)) (node (lf 121509793800333) (lf 119852807913516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1008923970986836054) (lf 1663147) (lf 1663147)) (node (lf 3490127) (lf 828739302619283468) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 891789697402585100) (lf 548875)) (node (lf 1433647) (lf 100059182432284) (lf 999900278654894136) (lf 1433647)) (node (lf 122609439662223) (lf 1135043453861691436) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089199) (lf 1135033558256894052) (lf 2089199) (lf 2089199))) (node (node (lf 42334217707533) (lf 9060384796) (lf 8117360108436166410262) (lf 42334217707533)) (node (lf 105015777091735) (lf 1144034160575987740) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 1135009369000722484) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 1022418280818081818) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 95666437783598) (lf 8560280126788628873242) (lf 118209782161559)) (node (lf 69823216705583) (lf 139650191573046) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 9150548930943806783542) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555359906676926) (lf 1130512370469748792) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528894308389) (lf 117656670470230) (lf 7231979450987862016036) (lf 55528894308389)) (node (lf 5436416071) (lf 139654889193596) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 9372081008709192351820) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522863) (lf 5903651734897633214476) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597603) (lf 3309929) (lf 8191029986742780477454) (lf 1597603)) (node (lf 96218744414351) (lf 100061195714588) (lf 8191246184813662093372) (lf 96218744414351)) (node (lf 6107619411) (lf 7896026214343152943150) (lf 6107619411) (lf 6107619411)) (node (lf 15839592624) (lf 1022421578413490188) (lf 15839592624) (lf 15839592624))) (node (node (lf 783705509597364358) (lf 12483338298) (lf 8560145016600784257046) (lf 783705509597364358)) (node (lf 66524279119913) (lf 13690830892) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350219) (lf 1135020364117164084) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147449) (lf 1022425977802244128) (lf 8121147449) (lf 8121147449))) (node (node (lf 5972959257) (lf 126452763508788) (lf 7969822190140798730272) (lf 5972959257)) (node (lf 12819341489) (lf 13691027532) (lf 12819341489) (lf 12819341489)) (node (lf 1008928926708973774) (lf 9372080996614564446262) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3383707) (lf 1130524465366270012) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 139647037456484) (lf 7010591501604692099110) (lf 127005875314855)) (node (lf 5302231115) (lf 5637570604) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 9372081009808703979598) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178809) (lf 7010483400919983849484) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205152083657228294) (lf 3408249) (lf 6936804512115580141582) (lf 9740205152083657228294)) (node (lf 11879702673) (lf 981896874993221660) (lf 990896377800818750) (lf 11879702673)) (node (lf 52232775721031) (lf 9298086850338686091310) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 1022420479036063758) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 17046741118) (lf 8191075029336124031002) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 11677630510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 1035947767908483124) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531562716496056) (lf 1130511269615927332) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 119857170497674) (lf 963872583899070522) (lf 882793493264105504) (lf 119857170497674)) (node (lf 13356277955) (lf 15033172052) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 1008908577824047162) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195157) (lf 1022435875957178438) (lf 3195157) (lf 3195157))) (node (node (lf 3825606697) (lf 13825064988) (lf 990883183661285414) (lf 3825606697)) (node (lf 51132727140421) (lf 1116994970222805036) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1144037459110920276) (lf 1941731) (lf 1941731)) (node (lf 3490115) (lf 7010510422517748121612) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1138699) (lf 3473791) (lf 7010456384819777716246) (lf 1138699)) (node (lf 33538930286629) (lf 123151745450012) (lf 999917870841004112) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 9372080992216517935150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 1022420479572934678) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 123151745122311) (lf 8191183115727181119514) (lf 12013756563)) (node (lf 33539064504365) (lf 819252) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977997) (lf 8264979114614571089974) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054703836) (lf 124805710479398) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280076) (lf 1135019265344110668) (lf 8191102056431446442020) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 123709958062240) (lf 1035940071327039564) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195173) (lf 1044959922884509788) (lf 3195173) (lf 3195173))) (node (node (lf 3959791659) (lf 117653515894812) (lf 7010609525898806263864) (lf 3959791659)) (node (lf 990904631520952460) (lf 136347495596076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693645) (lf 9298276023513268551766) (lf 7315693645) (lf 7315693645)) (node (lf 3260753) (lf 7231970430594467725324) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 972854491232206860) (lf 1138821)) (node (lf 61026184060943) (lf 5637570588) (lf 7305766440476973973564) (lf 61026184060943)) (node (lf 1071970524325265550) (lf 837765192095268910) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 9372081023002843512934) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270329483274) (lf 126452897726492) (lf 828744800177422358) (lf 9887797121270329483274)) (node (lf 105015642841255) (lf 136347495727132) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570696) (lf 963882476215304244) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114800375) (lf 1022438072027676698) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026202252887867526) (lf 95666572132398) (lf 7010501426313609642016) (lf 7896026202252887867526)) (node (lf 12819325111) (lf 117660227125306) (lf 12819325111) (lf 12819325111)) (node (lf 69825364418639) (lf 9371927874227233570870) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523817057) (lf 1130524465097834552) (lf 8523817057) (lf 8523817057))) (node (node (lf 10773348927599102173218) (lf 119855693725786) (lf 8117423166527531106340) (lf 10773348927599102173218)) (node (lf 5973286981) (lf 918829986595848236) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1144027563506171982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 6936669403027247153164) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3457387) (lf 7010456380421731205134) (lf 1613957)) (node (lf 8781442908838841073806) (lf 100062269456412) (lf 1044938474622943292) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 7600896323561772761134) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1022425976460066828) (lf 974947) (lf 974947))) (node (node (lf 927837190347636870) (lf 1089620) (lf 999881586957221910) (lf 927837190347636870)) (node (lf 11511308765289616048152) (lf 14630469676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245066907) (lf 123151745450036) (lf 122610245066907) (lf 122610245066907)) (node (lf 8120901689) (lf 1022438072430329888) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563877015) (lf 837769595309211702) (lf 846764696245076000) (lf 14563877015)) (node (lf 12819243169) (lf 139651667968076) (lf 12819243169) (lf 12819243169)) (node (lf 1144036915530088654) (lf 9298077849736501100602) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260681) (lf 124807321092158) (lf 3260681) (lf 3260681))) (node (node (lf 6715398561535624495238) (lf 1144040758115811430) (lf 7010609516003201613862) (lf 6715398561535624495238)) (node (lf 13893214411) (lf 126450682724396) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 1117010363385823316) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 7969714092754625363980) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3219847) (lf 8117414147233648443406) (lf 1384583)) (node (lf 3691421747) (lf 1117004865827602460) (lf 8560280146579838173246) (lf 3691421747)) (node (lf 52232641372183) (lf 1135002771931168814) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 124804099866638) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 95666571690028) (lf 8191093043734633545754) (lf 11879456909)) (node (lf 105016045559987) (lf 126455514972206) (lf 105016045559987) (lf 105016045559987)) (node (lf 51133398229021) (lf 1035951066443415604) (lf 51133398229021) (lf 51133398229021)) (node (lf 1040507) (lf 1022435873675477028) (lf 1040507) (lf 1040507))) (node (node (lf 2214830107) (lf 1035930177937129530) (lf 8117459193125526880288) (lf 2214830107)) (node (lf 14161600707) (lf 16912449620) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 1135009369001066554) (lf 6510288977) (lf 6510288977)) (node (lf 3227927) (lf 124809065988176) (lf 3227927) (lf 3227927))) (node (node (lf 11879653543) (lf 15033171996) (lf 846773492338098224) (lf 11879653543)) (node (lf 51132458639373) (lf 981896874993221676) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 1135033558256894036) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 7231916387398939181068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3277185) (lf 7010483406417541988374) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 138546787287068) (lf 8560289170271767347292) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 100061195714612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 1022424877619511318) (lf 7852564565) (lf 7852564565))) (node (node (lf 5704687641) (lf 126450682658823) (lf 8117414153830718210074) (lf 5704687641)) (node (lf 68723570860077) (lf 17046683700) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520908) (lf 9371783759039157452854) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 1022418282294476848) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297089471455625232) (lf 1135020364855738446) (lf 8191147092427720228900) (lf 1297089471455625232)) (node (lf 118211393167559) (lf 136354475212896) (lf 118211393167559) (lf 118211393167559)) (node (lf 811075) (lf 8486466156383682871372) (lf 811075) (lf 811075)) (node (lf 3211559) (lf 6936615359831718608908) (lf 3211559) (lf 3211559))) (node (node (lf 12550791339) (lf 126450682658844) (lf 8560136028093227171896) (lf 12550791339)) (node (lf 1062970472097415308) (lf 1008926169741606956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315497005) (lf 9298167939321234718810) (lf 7315497005) (lf 7315497005)) (node (lf 3473749) (lf 8117414146134136815628) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 8191327223218675843084) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 6711312412) (lf 8191210156016643063868) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 963865983540690990) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 1022399588180606988) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 1089580) (lf 7305757412386998288406) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 1144040757645852700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843141784) (lf 1035940071326974004) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 1022408385615937568) (lf 17114783975) (lf 17114783975))) (node (node (lf 204823) (lf 1144009971790233646) (lf 8117315077937450762272) (lf 204823)) (node (lf 17114325175) (lf 126456320278586) (lf 17114325175) (lf 17114325175)) (node (lf 123710025162959) (lf 1035927976699265078) (lf 123710025162959) (lf 123710025162959)) (node (lf 211114689265760) (lf 1022424880169648188) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 11074289796) (lf 123154228609120) (lf 8191246171619522560036) (lf 11074289796)) (node (lf 7047159881) (lf 981880382318559276) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 9371909873022863589454) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 8117261023746805940236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3482023) (lf 720654011073822734) (lf 581639)) (node (lf 1450033) (lf 1144014369366392860) (lf 8560289152679581302844) (lf 1450033)) (node (lf 51132995625029) (lf 837765194913890350) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 1022439170599796748) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 15033491552) (lf 6125039693076896153626) (lf 3288473615)) (node (lf 136901614297257) (lf 16643981356) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 138546787287092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 1044959918857977888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320454294) (lf 1008906381149601846) (lf 7231979448788838760480) (lf 972878685320454294)) (node (lf 12416589985) (lf 123159127523406) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 9298086856935755857978) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 1044959920871243838) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707295297670) (lf 1144052852743716988) (lf 7231979452087373643814) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 918834384642424876) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 119853479051348) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 6125057699778824273932) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3441021) (lf 882783597659455502) (lf 1384581)) (node (lf 12550856883) (lf 981897974504865820) (lf 8191246189211708604484) (lf 12550856883)) (node (lf 122610110881991) (lf 9371927869829187059758) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 1130525561790906382) (lf 1859795) (lf 1859795))) (node (node (lf 188435) (lf 100064618266668) (lf 6936768489915630878746) (lf 188435)) (node (lf 105015911211163) (lf 12214255668) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555767837) (lf 138546787418164) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089211) (lf 1022418281623388198) (lf 2089211) (lf 2089211))) (node (node (lf 6241361947) (lf 1144016568994218042) (lf 999887084515360800) (lf 6241361947)) (node (lf 55530505183301) (lf 14362116182) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 9372080998813587701818) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162395) (lf 138003608223824) (lf 3162395) (lf 3162395))) (node (node (lf 12416524453) (lf 16912449564) (lf 7231979457584931782704) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 113255335444524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1144052852273938516) (lf 1859787) (lf 1859787)) (node (lf 3375437) (lf 8191147079233580695564) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10403045515) (lf 1105948) (lf 6936714444521079078934) (lf 10403045515)) (node (lf 65425170178103) (lf 1035945568885194780) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769431) (lf 1035927976698888244) (lf 66526963769431) (lf 66526963769431)) (node (lf 16913465589) (lf 1022435872735952918) (lf 16913465589) (lf 16913465589))) (node (node (lf 1243039680132481042) (lf 138547525812268) (lf 8117423161029972967450) (lf 1243039680132481042)) (node (lf 68723570810909) (lf 12214501430) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553297944780) (lf 9371864823832450269238) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523735103) (lf 1022438073504071728) (lf 8523735103) (lf 8523735103))) (node (node (lf 123156108083344) (lf 8926298196) (lf 8117396144929766834212) (lf 123156108083344)) (node (lf 127008023109831) (lf 16643981412) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 9150566957436944203852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 8117206980551277395980) (lf 3375405) (lf 3375405))) (node (node (lf 837765199679471754) (lf 95661001654300) (lf 8117423177522647384120) (lf 837765199679471754)) (node (lf 61029271347279) (lf 1035951066443415596) (lf 61029271347279) (lf 61029271347279)) (node (lf 1957999) (lf 9371981937213971415130) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 855760900383555596) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 548871) (lf 3293529) (lf 7969876222341210996748) (lf 548871)) (node (lf 90673421238059478307651620) (lf 95664222879772) (lf 8191246182614638837816) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 1117019159478976556) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735087) (lf 9298194964217533874272) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 9060122652) (lf 747680006884605974) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 119853479051292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 981886979388424244) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 1022407285701640218) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 837765197128482862) (lf 999883785980477466) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1135007169977679926) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555360443678942) (lf 1022421581366280248) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013887651) (lf 139646903238740) (lf 7969840206738331500580) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 139653412798566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 9371981929517390020684) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 7969669056758351577100) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3424615) (lf 6936651389728249266190) (lf 1597579)) (node (lf 105015240155279) (lf 837769590141796380) (lf 8191237177614407335996) (lf 105015240155279)) (node (lf 1728595) (lf 1135002771930906670) (lf 1728595) (lf 1728595)) (node (lf 130857723297968) (lf 1022413881831981068) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9961593089371192508422) (lf 1105972) (lf 7969849206241004863510) (lf 9961593089371192508422)) (node (lf 9076653868811560468630) (lf 426028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 113256409186356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1130506871300915232) (lf 16577650871) (lf 16577650871))) (node (node (lf 466969) (lf 112159246352436) (lf 8191147090228696973344) (lf 466969)) (node (lf 140200551833775) (lf 13690896460) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 9371981917422762115126) (lf 140202699612367) (lf 140202699612367)) (node (lf 3482023) (lf 1022435875286089788) (lf 3482023) (lf 3482023))) (node (node (lf 88858040197222780681601030) (lf 138547391594596) (lf 8117360117232259432486) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 102258474123308) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 9371954909019137376334) (lf 16712016103) (lf 16712016103)) (node (lf 3473719) (lf 6493974566855176880140) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204817) (lf 3506547) (lf 8117315068041846112270) (lf 204817)) (node (lf 11879702697) (lf 1144016568389681180) (lf 8117459209618201296958) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 7896125293534955274286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 1130494775464869902) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 16644104312) (lf 720660608143589402) (lf 3288604689)) (node (lf 1531963) (lf 102266258800686) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1144031961552699444) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521933496) (lf 1130506871569350692) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073868947) (lf 918836587491065914) (lf 8191210140623480274976) (lf 120409073868947)) (node (lf 103366442483872) (lf 139651802185806) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338081) (lf 981886980059775034) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 1022439174357893188) (lf 3244303) (lf 3244303))) (node (node (lf 3288670245) (lf 12214255644) (lf 8560145025396877279270) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 981886979388424236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 123152013983828) (lf 614443) (lf 614443)) (node (lf 3309887) (lf 7969732107153134878732) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646745) (lf 3383707) (lf 8191345238716696985614) (lf 1646745)) (node (lf 837769598262853778) (lf 1144027563506122780) (lf 8191327255104513048646) (lf 837769598262853778)) (node (lf 122609976533143) (lf 9298194936729743179822) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 1130494776001740822) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 113254932512775) (lf 6936804518712649908250) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 14362001460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51132995575837) (lf 1135043453861691444) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852565098911132447113276) (lf 1022424878693253158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4093878285) (lf 112156897542151) (lf 6936723459416915230756) (lf 4093878285)) (node (lf 109964384813188) (lf 123159932829786) (lf 109964384813188) (lf 109964384813188)) (node (lf 1013431976714764448) (lf 981896874993287244) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244321) (lf 1044959922616074328) (lf 3244321) (lf 3244321))) (node (node (lf 1400875) (lf 112155286667292) (lf 8191246178216592326704) (lf 1400875)) (node (lf 130305886822541) (lf 123151745450028) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 9298167937122211463254) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3178833) (lf 8117396131735627300876) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 7969885229540465754124) (lf 286739)) (node (lf 34637904994343) (lf 102258474123292) (lf 8191327247407931654200) (lf 34637904994343)) (node (lf 131405532684431) (lf 1144050653250650156) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958095) (lf 1144040757645852772) (lf 1958095) (lf 1958095))) (node (node (lf 42334217805837) (lf 117656804573212) (lf 8191147084731138834454) (lf 42334217805837)) (node (lf 135802505339063) (lf 123152013983772) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043033) (lf 1144016568389681204) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 1022420479841370138) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 95666572001326) (lf 6125057710773940551712) (lf 118209782145171)) (node (lf 69823216672815) (lf 112162668904506) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 9298122883533751631926) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 124806918438968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 117656804687958) (lf 7305766427282834440228) (lf 55528894341157)) (node (lf 5973286983) (lf 95661001654316) (lf 5973286983) (lf 5973286983)) (node (lf 108202919607636519910162470) (lf 963883575726997582) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3178801) (lf 6125012663782550487052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 5903651735997144842254) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 963870381587218460) (lf 972880879511273532) (lf 131403384938639)) (node (lf 14698602707) (lf 8264961095818015064110) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 1022424876948422668) (lf 958563) (lf 958563))) (node (node (lf 927820697673220230) (lf 12483354682) (lf 8191237156723686408214) (lf 927820697673220230)) (node (lf 11511025036863824265240) (lf 13825065004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 1144027563506122804) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528440295481) (lf 124805307826208) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5973155865) (lf 126452897726516) (lf 8117396142730743578656) (lf 5973155865)) (node (lf 12819341473) (lf 126457528238156) (lf 12819341473) (lf 12819341473)) (node (lf 1144037465621479638) (lf 8043699252721969889338) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 1130525564877914172) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360931) (lf 1117019160485757030) (lf 828753596270444582) (lf 100617059360931)) (node (lf 6107537483) (lf 117653515960364) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 1008923970718318676) (lf 16712016073) (lf 16712016073)) (node (lf 3211577) (lf 7231844329804901122060) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1106053) (lf 3424633) (lf 8191183109130111352846) (lf 1106053)) (node (lf 1450153) (lf 1008918473160097820) (lf 8191327250706466537534) (lf 1450153)) (node (lf 65427317923927) (lf 963865983540953134) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056439) (lf 1130506870092955662) (lf 2056439) (lf 2056439))) (node (node (lf 10805715087) (lf 17046683655) (lf 6789140494130157486106) (lf 10805715087)) (node (lf 94905178124558541550600218) (lf 117659421818926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1117012562409111604) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121530463204868280) (lf 1130512369127571492) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119859250946194) (lf 102263507681338) (lf 8117450185926272122912) (lf 119859250946194)) (node (lf 13624713411) (lf 819284) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 9298167921729048674362) (lf 6510321745) (lf 6510321745)) (node (lf 3277077) (lf 1022438074980466758) (lf 3277077) (lf 3277077))) (node (node (lf 7046832169) (lf 688156) (lf 8117540261217354580006) (lf 7046832169)) (node (lf 59928820162629) (lf 1135009369000722476) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056429) (lf 126450683117652) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 8117315066942334484492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 8117261029244364079126) (lf 1006739467)) (node (lf 4094107701) (lf 6711574556) (lf 999920069864292432) (lf 4094107701)) (node (lf 9076798002144061571222) (lf 837769590141796404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 1130506870629826582) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 123154362794028) (lf 7010609509406131847194) (lf 14161240211)) (node (lf 33539064504349) (lf 15435874356) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 837769592960401462) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703804) (lf 137999850012710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 1144026464464650316) (lf 7010555471708161441828) (lf 1318945)) (node (lf 56630687948871) (lf 138553095848026) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709823844512) (lf 1117004865827668044) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260709) (lf 5903597691702104670220) (lf 3260709) (lf 3260709))) (node (node (lf 3959808043) (lf 119852807585820) (lf 7969840217733447778360) (lf 3959808043)) (node (lf 1062962225558880396) (lf 139646433132588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 9372081014206750490710) (lf 7315693613) (lf 7315693613)) (node (lf 3342673) (lf 7305757406889440149516) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 990868890010124300) (lf 1204357)) (node (lf 34637770711055) (lf 117653515960348) (lf 855787288662622268) (lf 34637770711055)) (node (lf 1071978770998050958) (lf 918829986595897390) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 9372081032898448162936) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121271134814221) (lf 138547525812252) (lf 8117396137233185439766) (lf 9887797121271134814221)) (node (lf 105015642841239) (lf 138546787418140) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008925627905540248) (lf 981896874993221684) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 1130524463084568602) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386017198214) (lf 1116988374160179246) (lf 8117306070738196004896) (lf 963870386017198214)) (node (lf 12819325103) (lf 119859250413626) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 1008906378800791606) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389599329) (lf 855787289937690684) (lf 8389599329) (lf 8389599329))) (node (node (lf 92370051022980) (lf 119855827943514) (lf 8191210142822503530532) (lf 92370051022980)) (node (lf 7047028805) (lf 927837185984806956) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 8043744299713359953998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7010456379322219577356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3506539) (lf 7969687072256372719630) (lf 122887)) (node (lf 8781505959783715651726) (lf 1035927976698888220) (lf 8117540273311982485564) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 837765193840148526) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 124803965648908) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1106004) (lf 8117540252421261557782) (lf 1187857)) (node (lf 12416639145) (lf 15033172012) (lf 12416639145) (lf 12416639145)) (node (lf 122610245001371) (lf 6711574580) (lf 122610245001371) (lf 122610245001371)) (node (lf 66527500640313) (lf 1130524463487221792) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458905) (lf 927841587856785462) (lf 7969840204539308245024) (lf 12416458905)) (node (lf 12685090993) (lf 13825114190) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 9371864826031473524794) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1022435875420307518) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 846767994779959334) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 136347495333932) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 1135024762163740756) (lf 1007725) (lf 1007725)) (node (lf 3326265) (lf 8117288045344570212364) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646727) (lf 3375485) (lf 8191201123528620867598) (lf 1646727)) (node (lf 3959857203) (lf 1135019264605519900) (lf 8560289153779092930622) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1144009971320127534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1022435872199081998) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 8925904940) (lf 6936723453919357091866) (lf 11879587985)) (node (lf 105016045559963) (lf 136351119769646) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 1135030259721961524) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007707) (lf 1022438072698765348) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 1135009369605242938) (lf 8191246169420499304480) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 17046683732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1144016568390025274) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 124809334456400) (lf 3277079) (lf 3277079))) (node (node (lf 12416524455) (lf 819228) (lf 7969840213335401267248) (lf 12416524455)) (node (lf 59929625468941) (lf 1035940071326973996) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056431) (lf 1144040757645852756) (lf 2056431) (lf 2056431)) (node (lf 3227975) (lf 792710505600253964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 3309953) (lf 7969714098252183502870) (lf 10403029131)) (node (lf 1499191) (lf 139646433132572) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 963870381587218484) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 1022425977131155478) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704687645) (lf 126452897726508) (lf 8191201130125690634266) (lf 5704687645)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135155916) (lf 8486421108292781178934) (lf 123160135155916) (lf 123160135155916)) (node (lf 2089087) (lf 1022420481317765168) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164750401552) (lf 1144027564110495822) (lf 6936804524210208047140) (lf 10625756950164750401552)) (node (lf 127007486189767) (lf 138553498501216) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892579) (lf 9150548943038434689100) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 7010402336126691033100) (lf 3227943) (lf 3227943))) (node (node (lf 11745452171) (lf 136347495268380) (lf 7231979461982978293816) (lf 11745452171)) (node (lf 1695823) (lf 1117012562409111596) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 9371954915616207143002) (lf 2072813) (lf 2072813)) (node (lf 3490133) (lf 8191201122429109239820) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 8191345237617185357836) (lf 1335431)) (node (lf 97318524510375) (lf 126450682724380) (lf 8560145037491505184828) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 981880382318608430) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040927409) (lf 1022401787203895308) (lf 16040927409) (lf 16040927409))) (node (node (lf 112159649513604) (lf 1105964) (lf 7969840199041750106134) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 1135043453861691420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454455960) (lf 1144026463994478644) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 1022413883174158368) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 8191102054232423186464) (lf 2214797335)) (node (lf 17114325167) (lf 136351925076026) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862871) (lf 1116992771199893558) (lf 140202833862871) (lf 140202833862871)) (node (lf 211114555015264) (lf 1022425979681292348) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 11275640964) (lf 123154362826848) (lf 999889283538616356) (lf 11275640964)) (node (lf 13490512069) (lf 1008901980485435436) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 8265123242996786741326) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 8191048000041778364428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171591) (lf 3359091) (lf 8117288046444081840142) (lf 1171591)) (node (lf 11215841098488869093392) (lf 927843783054671900) (lf 7305793463174249873470) (lf 11215841098488869093392)) (node (lf 51133264076869) (lf 9150422825756193669166) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 1044959917515800588) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 1089636) (lf 6493974574551758274586) (lf 5435957263)) (node (lf 136901614297241) (lf 16912449580) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224362949183415074970) (lf 139646433132596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 1022408385884373028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 7305766425083811184672) (lf 1269787)) (node (lf 104466222612656) (lf 13825245262) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510338137) (lf 1008908577555513402) (lf 6510338137) (lf 6510338137)) (node (lf 3260685) (lf 1022425980218163268) (lf 3260685) (lf 3260685))) (node (node (lf 2751782949) (lf 1144052852877934716) (lf 855775194034716710) (lf 2751782949)) (node (lf 14698537163) (lf 100061195714604) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1035947767908483156) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 6936714439023520940044) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3473789) (lf 8191237152325639897102) (lf 1253521)) (node (lf 12282388643) (lf 113256409186332) (lf 999906875724660804) (lf 12282388643)) (node (lf 135804653084887) (lf 1008901980754280494) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 1022401787874983958) (lf 1859763) (lf 1859763))) (node (node (lf 221203) (lf 102263507337260) (lf 7010555466210603302938) (lf 221203)) (node (lf 102816351084699) (lf 12482723892) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 139646433263668) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056411) (lf 1022420480646676518) (lf 2056411) (lf 2056411))) (node (node (lf 33537051025421) (lf 112159112200268) (lf 8117540257918819696672) (lf 33537051025421)) (node (lf 55531042054213) (lf 126458199326806) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 8265069198701746569292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 127558583386192) (lf 3277083) (lf 3277083))) (node (node (lf 15637749925) (lf 17046683676) (lf 8117423173124600873008) (lf 15637749925)) (node (lf 121509793849541) (lf 981897974504865836) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 8265123247394833252438) (lf 1859755) (lf 1859755)) (node (lf 3440973) (lf 6936804511016068513804) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11476787339) (lf 8925839388) (lf 7010501420816051503126) (lf 11476787339)) (node (lf 31339772698647) (lf 1117010363385823260) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 1116992771199516724) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 1022438071759241238) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132513816) (lf 139646903238700) (lf 8191210137324945391642) (lf 1243039680132513816)) (node (lf 68723570745373) (lf 117659958689846) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 9298086854736732602422) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523604031) (lf 846777891659677752) (lf 8523604031) (lf 8523604031))) (node (node (lf 2617548835) (lf 9060515924) (lf 8191183121224739258404) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 16912449636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 9298140910026889052236) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440941) (lf 8190993956846249820172) (lf 3440941) (lf 3440941))) (node (node (lf 33538393350181) (lf 819750793317302300) (lf 8191210153817619808312) (lf 33538393350181)) (node (lf 52232238784527) (lf 1135030259721961516) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 9298276025712291807322) (lf 8523735143) (lf 8523735143)) (node (lf 3178841) (lf 7969849200743446724620) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155659) (lf 3342681) (lf 8117450174931155845132) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1135002771930857500) (lf 972878680488017976) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 1135033558256893996) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 9371981940512506298464) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 112159246352412) (lf 8117315072439892623382) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 1117012562409111580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 1008908577555300404) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 1022408385213284378) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238889312262) (lf 837765197262700590) (lf 8117540254620284813338) (lf 10256777044238889312262)) (node (lf 34638576148527) (lf 136351656640566) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 1144014369366638646) (lf 53332690001999) (lf 53332690001999)) (node (lf 1148555360443678910) (lf 1130507972423172152) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8338730055520019054755) (lf 139647037456468) (lf 8117414159328276348964) (lf 8338730055520019054755)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 9298276018015710412876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 8117243009348296425484) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7305586271203111387150) (lf 1335443)) (node (lf 131403519221903) (lf 918834384642424860) (lf 891816085681651772) (lf 131403519221903)) (node (lf 5839167571) (lf 1144009971319865390) (lf 5839167571) (lf 5839167571)) (node (lf 15973843120) (lf 1022418279878557708) (lf 15973843120) (lf 15973843120))) (node (node (lf 9961593105863934074886) (lf 12214902838) (lf 8117423158830949711894) (lf 9961593105863934074886)) (node (lf 1515577) (lf 12214255660) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 1035941170838618164) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9372063017957162926262) (lf 1022421579755667488) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 729113) (lf 8926298164) (lf 7010591498306157215776) (lf 729113)) (node (lf 1144019321196298414) (lf 117661435084876) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699579599) (lf 9298276005921082507318) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 1130522266342981692) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 138547525812324) (lf 8191147093527231856678) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 112155286732844) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 1135020364117344334) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 6789122472035066576908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 598033) (lf 3539315) (lf 6936768483318561112078) (lf 598033)) (node (lf 11879702673) (lf 112155823800348) (lf 8191246185913173721150) (lf 11879702673)) (node (lf 1761367) (lf 9298077843139431333934) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 1022413881966198798) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 16912523388) (lf 7969714100451206758426) (lf 5436088337)) (node (lf 33539064487963) (lf 112161863598126) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057755) (lf 1008926169741606964) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521802424) (lf 1022421580024102948) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868939) (lf 927843786880041018) (lf 8560145022098342395936) (lf 120409073868939)) (node (lf 4765294659) (lf 14362001492) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 9298140900131284402234) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260687) (lf 1044959921273897028) (lf 3260687) (lf 3260687))) (node (node (lf 3825541157) (lf 12482723868) (lf 8191237165519779430438) (lf 3825541157)) (node (lf 1679437) (lf 1008908577555300396) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1035951066443415636) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3350935) (lf 8117306059743079727116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646761) (lf 3408255) (lf 5903651740395191353366) (lf 1646761)) (node (lf 3825639475) (lf 117653516222492) (lf 8191345269503022563398) (lf 3825639475)) (node (lf 135804653068439) (lf 9298276001523035996206) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 1022418280549646358) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 8926167084) (lf 7010591495007622332442) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 14630469684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1144050653250650164) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 1022425978204897318) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6241361933) (lf 1035940073407561804) (lf 7010510435711887654948) (lf 6241361933)) (node (lf 112163408068740) (lf 14630551642) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013431976714764448) (lf 1008918473160163404) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277089) (lf 1022439175968505948) (lf 3277089) (lf 3277089))) (node (node (lf 3154485291) (lf 113254932512796) (lf 990888681219424304) (lf 3154485291)) (node (lf 130306960629901) (lf 6711574572) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 9371954913417183887446) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 8191183108030599725068) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 8117459182130410602508) (lf 548883)) (node (lf 26941189316623) (lf 112155286732828) (lf 8560289150480558047288) (lf 26941189316623)) (node (lf 131406606491791) (lf 1144052852273938476) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958063) (lf 1144052852273938532) (lf 1958063) (lf 1958063))) (node (node (lf 9887652997286160605194) (lf 123154362794012) (lf 6936804516513626652694) (lf 9887652997286160605194)) (node (lf 101717107859607) (lf 1135030259721961500) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 927853678659469364) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 1022424877887946778) (lf 7986798647) (lf 7986798647))) (node (node (lf 819738705199775878) (lf 963865986829303854) (lf 6493992592248802672672) (lf 819738705199775878)) (node (lf 1432179320012849198) (lf 113262180548666) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825364451415) (lf 9371909859828724056118) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849849) (lf 138001057972280) (lf 8523849849) (lf 8523849849))) (node (node (lf 10773132750418941878306) (lf 1135024762902249558) (lf 855774094523088932) (lf 10773132750418941878306)) (node (lf 7047028807) (lf 819750793317302316) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 113256409235534) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211569) (lf 6493947545257412608012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3391851) (lf 6125012664882062114830) (lf 1155205)) (node (lf 7010555477762724118670) (lf 981884780365135900) (lf 990895278289190972) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 9150404811357684154414) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 882782501033508876) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 13691314252) (lf 8191246163922941165590) (lf 7600842263877932630150)) (node (lf 94300641405253634983526424) (lf 688172) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510733439131) (lf 117653516222516) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032793) (lf 1022435873407041568) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805780631) (lf 139646903238708) (lf 8191183119025716002848) (lf 10805780631)) (node (lf 12819308721) (lf 136353133035596) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479630) (lf 8265060181606887161914) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211529) (lf 1044959920737026108) (lf 3211529) (lf 3211529))) (node (node (lf 127005875298467) (lf 1135033558861054054) (lf 8117396146029278461990) (lf 127005875298467)) (node (lf 6107553867) (lf 119852807651372) (lf 6107553867) (lf 6107553867)) (node (lf 16712016041) (lf 117654455763028) (lf 16712016041) (lf 16712016041)) (node (lf 3227961) (lf 7305631306099873546252) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187975) (lf 3449251) (lf 7010609502809062080526) (lf 1187975)) (node (lf 1450129) (lf 112156897542172) (lf 8560262132181328658494) (lf 1450129)) (node (lf 52232775720983) (lf 1008901980485746734) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 1022424877082640398) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 17046757502) (lf 6936714446720102334490) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 119858445107246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398294557) (lf 1144034160575987764) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 124805576261668) (lf 2056315) (lf 2056315))) (node (node (lf 119859250946186) (lf 102263641899066) (lf 8191237162221244547104) (lf 119859250946186)) (node (lf 14161584323) (lf 15435874388) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 9371954898024021098554) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 1022439174492110918) (lf 3162391) (lf 3162391))) (node (node (lf 7046897705) (lf 14362001436) (lf 8117396151526836600880) (lf 7046897705)) (node (lf 44535388872717) (lf 1144016568389681196) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 136347495727188) (lf 1941707) (lf 1941707)) (node (lf 3260741) (lf 6936768482219049484300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1812045835) (lf 3539327) (lf 6125039690877872898070) (lf 1812045835)) (node (lf 3825639461) (lf 126450682986524) (lf 8191345279398627213400) (lf 3825639461)) (node (lf 9076770979996205891734) (lf 918834384642424884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 1022421579084578838) (lf 8389566549) (lf 8389566549))) (node (node (lf 945853788618670227) (lf 8926298156) (lf 846761397710192666) (lf 945853788618670227)) (node (lf 68723570860085) (lf 16643981364) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 9150422830154240180278) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054572732) (lf 1022435873809694758) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297054836503805968) (lf 1144026463994478599) (lf 7969786163542802956324) (lf 1297054836503805968)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 1135019264605585484) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 6124958620587021942796) (lf 3309861) (lf 3309861))) (node (node (lf 3959775267) (lf 123151745122332) (lf 8117414170323392626744) (lf 3959775267)) (node (lf 1062970472097464460) (lf 1008923970718318636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501005) (lf 1008926170010091610) (lf 8389501005) (lf 8389501005)) (node (lf 3375445) (lf 846753701128798220) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 999876089399083020) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 119852807651356) (lf 7969849227131725791292) (lf 91277957943850287122169894)) (node (lf 1071978770998018190) (lf 927837185984856110) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718415) (lf 124807858315334) (lf 17114718415) (lf 17114718415))) (node (node (lf 112709673787531) (lf 139646432673799) (lf 8191183113528157863958) (lf 112709673787531)) (node (lf 105015642742935) (lf 139646433263644) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 1008918473160097844) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 1022407286104293408) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 1135002772535476270) (lf 8191093047033168429088) (lf 963870385950048390)) (node (lf 17114325179) (lf 123157785346106) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195727) (lf 9298167919530025418806) (lf 123710025195727) (lf 123710025195727)) (node (lf 1729451534465302624) (lf 1022421581634715708) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 92370051022980) (lf 1135026961791287386) (lf 8560145024297365651492) (lf 92370051022980)) (node (lf 5973352521) (lf 95663149137964) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 8265105228598277226574) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326257) (lf 693631313797922828) (lf 3326257) (lf 3326257)))) (node (node (node (lf 188423) (lf 3539307) (lf 8117261024846317568014) (lf 188423)) (node (lf 8781505959783715618958) (lf 1116992771199516700) (lf 8191327249606954909756) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 8043618181331607306286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 1022435872064864268) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 14362402902) (lf 8560289131788860375062) (lf 1140973581)) (node (lf 12416639129) (lf 819244) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 126450682986548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643491687329514818043960) (lf 1022439171941974048) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563942553) (lf 963870384875814966) (lf 8117414157129253093408) (lf 14563942553)) (node (lf 12685090977) (lf 117661569302606) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051153) (lf 927843784531230778) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 1130524465500487742) (lf 3326217) (lf 3326217))) (node (node (lf 8486322021408760414342) (lf 1135043454599921784) (lf 8117414160427787976742) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 139646432870444) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 1144031961552699476) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 8191075021639542636556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3391869) (lf 8117423154432903200782) (lf 1187973)) (node (lf 3959873587) (lf 1144026463994478620) (lf 891820483728162884) (lf 3959873587)) (node (lf 122610110882003) (lf 963865984480493614) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 1022438071222370318) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378060) (lf 3490021383) (lf 7010510430214329516058) (lf 792721505079378060)) (node (lf 103916399648923) (lf 138550143057966) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767885) (lf 1144037459110920244) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007675) (lf 1044959919126413348) (lf 1007675) (lf 1007675))) (node (node (lf 1946378253) (lf 1135009369739460666) (lf 972865486348484640) (lf 1946378253)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 9298276008120105762874) (lf 6510288929) (lf 6510288929)) (node (lf 3293463) (lf 138003473989712) (lf 3293463) (lf 3293463))) (node (node (lf 15637749927) (lf 15435874332) (lf 8117414165925346115632) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 1117004865827602476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 1135043453861691476) (lf 1958091) (lf 1958091)) (node (lf 3260743) (lf 7969786150348663422988) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476770955) (lf 3342721) (lf 8117288050842128351254) (lf 11476770955)) (node (lf 34638441930791) (lf 981902372551442460) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 981884780365135924) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 124804636737558) (lf 7852433461) (lf 7852433461))) (node (node (lf 1243022086335823890) (lf 136348502523948) (lf 855768596964950042) (lf 1243022086335823890)) (node (lf 33538661785629) (lf 112162400469046) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295962) (lf 9150503894947532996662) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523800687) (lf 1022424879364341808) (lf 8523800687) (lf 8523800687))) (node (node (lf 15100813465) (lf 119855693643860) (lf 7010591500505180471332) (lf 15100813465)) (node (lf 127008023060679) (lf 139653010145376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 9298122895628379537484) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 639588118269378572) (lf 3260711) (lf 3260711))) (node (node (lf 12550758563) (lf 138546786959388) (lf 855785089639366712) (lf 12550758563)) (node (lf 52232238784583) (lf 1135026961187029036) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941709) (lf 1117012562409193562) (lf 1941709) (lf 1941709)) (node (lf 3408215) (lf 7231979437793722482700) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 8560280119092047478796) (lf 1597575)) (node (lf 97318524510351) (lf 136347495333916) (lf 882808886426894396) (lf 97318524510351)) (node (lf 12396576851988690042896) (lf 1008901980485484590) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709681) (lf 1022405085738827788) (lf 15906709681) (lf 15906709681))) (node (node (lf 112159850864772) (lf 11678031918) (lf 8117414151631694954518) (lf 112159850864772)) (node (lf 9076653869361651925142) (lf 1144050653250650140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 113255335444532) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 1022418281220735008) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410071) (lf 102263507337268) (lf 6789194540624220913696) (lf 3825410071)) (node (lf 105015911309487) (lf 138550948364346) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862863) (lf 1135007169977810998) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 1130512370738184252) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 1135030260460388448) (lf 8191345250811324891172) (lf 1368103)) (node (lf 14564270279) (lf 1116988373152940076) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 8486484171881704013902) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 8559982881516640485388) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3391859) (lf 8191075022739054264334) (lf 1237127)) (node (lf 11215841098488869093392) (lf 102260219002908) (lf 7969876249829001691198) (lf 11215841098488869093392)) (node (lf 6241853525) (lf 9297996778346138517550) (lf 6241853525) (lf 6241853525)) (node (lf 679987) (lf 1022399588314824718) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1106020) (lf 6789122479731647971354) (lf 2214731789)) (node (lf 16711622825) (lf 17046683692) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 1008923970718318644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 1022413883442593828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738724379) (lf 1135007170716205110) (lf 855771895499833376) (lf 50031738724379)) (node (lf 104466222612640) (lf 126457662455886) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018337) (lf 1116994970223018042) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293453) (lf 124807723745348) (lf 3293453) (lf 3293453))) (node (node (lf 3288670247) (lf 360476) (lf 7969849215037097885734) (lf 3288670247)) (node (lf 13893197963) (lf 1116992771199516716) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 1117012562409111636) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 7010501415318493364236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3506557) (lf 8117459183229922230286) (lf 1384593)) (node (lf 12282388627) (lf 1035941170838618140) (lf 8117540277710028996676) (lf 12282388627)) (node (lf 122610110881943) (lf 9298167915131978907694) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 1022405086409916438) (lf 1728691) (lf 1728691))) (node (node (lf 417811) (lf 102263641554988) (lf 7969786158045244817434) (lf 417811)) (node (lf 9224227824150620029098) (lf 13690830900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 1117019159478976564) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056379) (lf 1130506871703568422) (lf 2056379) (lf 2056379))) (node (node (lf 2214830093) (lf 112159246417996) (lf 8191327234213792120864) (lf 2214830093)) (node (lf 55531042086981) (lf 136353804124246) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 927853680135880780) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 990910671921840216) (lf 3375389) (lf 3375389))) (node (node (lf 12416589993) (lf 95660598984732) (lf 8191210149419573297200) (lf 12416589993)) (node (lf 112713566560397) (lf 1008919572671741996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 9298140915524447191126) (lf 2056395) (lf 2056395)) (node (lf 3457357) (lf 7010591487311040937996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624270987) (lf 9060057116) (lf 8117306065240637866006) (lf 13624270987)) (node (lf 30239992635415) (lf 1135024762163740700) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 1135007169977434164) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 1022439171270885398) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 139646432804871) (lf 8117450182627737239578) (lf 1237015)) (node (lf 11658617006051033448476) (lf 119858981978166) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1826911) (lf 963870381587464246) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1022420481854636088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 126452763508820) (lf 7010609514903689986084) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 17046683748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 9371927886321861476428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 5903633720499123699724) (lf 3457325) (lf 3457325))) (node (node (lf 26941055082509) (lf 927837185984806940) (lf 8560145035292481929272) (lf 26941055082509)) (node (lf 43435743043599) (lf 1144037459110920236) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 9372081016405773746266) (lf 7449927759) (lf 7449927759)) (node (lf 3211609) (lf 8117423153333391573004) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p31841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f264ce86450c9a1b142d68cdb17920bb41778a9499b7175436f8f390c4d30069b286269793336c17a8a1a933b26544ce82c10c9a19143638491026e1b6c68a805900c61b7c0ce8c0105de0be45e44d1599ba1c446684c019e023a947918ec50ab209bc668499d932a016403186df1aa60b0466d8c01033a0bac762826f1e0126569bc8b7d0db62dfc322864d0d8a16942d685af0d8e1754388862705d21b7436786590c9a1b7c1958249132a124424681331a9638046f78c5d1bc60a7c6e286870616109c68a866f099a095c95b4995849e26544cdc99b133a01a24cac6dd13261b7c79c89130616121c4be84cd1e6e143c4c6898b26c9264e4ca899326c925f64be897b26c9244e124891312224d9279cc94f129a4d9279bcf390ab63cda9bcc5d526ef0cd4313537589061cce025873310054dce9b987309003108c400937390921fa296cc3350c4517862f085d525b201a401e8238a6e326a44d58068a6df10a426184a0a6db0d2c1c0536b90d6209c9a85369827201a29b3c2490685204636e86df0299053e344850f0856128c40888170f7e21b416685bf0dfd05360a7802102994d96127824d00d14d8e0f582f305994d863078234a6bf0a9414e80e502620442989c26304c24c4a990c6db0c324c823e0c7c10f92204a9aec6db0d36184438341ef83d607bc0c7533fa67e1c1a3fcc84f0ff14a9636b813f09a64a929adc7c90f81209e41d8826a60b171c98287bca6071b5c1849302a6b30dec2ca5357a5622152984c57126114d5606780aca6a7176c32d84bca6a30db42c4534f8bea1bb21ecc4df0be602341ec534d811a0d7c1ed53198dbe096c18982e6a4f70e9403452798dbe49e4172927b04c2098c98c52a78dbe1bbc378864b254d1d6e428875aa6971d9c9a4c733009549e636f85e303ee07e493c534790921eba3d9c8150f654d1636f83230e154d0e2c885b08e571cac3bd53418bee1882238c6df0c1611c299fc65305bd4cf63078626a67720cc2e353398c161c12992c3bd26494cde3078230a66b13b43778649096d4c5636f865f04c2098c98a84be90af19bc65c47218e42215a999c6df03e60c54171533183e61792404c86510114cbe36f81f9028e0b92996c06100ca05ea995c5f52653183431052ef8c161c2a24bc04b25de0aca08bc0e5022d124e2498065092d4c9e18084f688e30c5c385446b88e2194423553258c1a17921ddc3bf077600b2991c69d0e094c861918706864b0c94383531f8aea15e40da482d8e5620b42e3531d8dca171c42a886510591c9e3938810a6372164405531987864c5298bc083028a4c561e0802ca6270ee41da802ca55f4abc40553118052052a94ed30d10d11f7e2bb857900591ee642e878b90761f7a392c4f12539163e21484cb09410ffe0f98234843715c43dc87bd0e421c943c188231066086c2c783ff0b8d1ca6394878aa61f1e14986c84f10494c2e0f68216a50b4a142e3530986da163a3fdc82710761fea97bc6ff25ee085a983c5c7101e4c1641d8832a5534aa437f530384ae0b22980c1ed04ae0b4297fc133021d4bf62138454a5f7202443287daa5f3202443288548f0f20ec3c352f78f0e20ec43552f5816602c4010805d02214bce15892f180964bbe3d8873390721cca976c25f0cc203a414f52eb86960dfa0cbc03103a2065a974c04103a608840d952e7885a12e2972c0bf02dd4b8e08786a502210266307809f013217dc03c81f50bc949de3519276a5c3194c32f8468a5bf154c21052d18b220e8496851518aea164c2f2419782fe065a8a4d14907160e248a55149a2a20e448a452dd880a0d441be422984520b6c0c181faa4eb49d496e838106960fa296ec39d07d149d62029274a5b7002c2208360a5a3010496852d98082075403452d7a22e12b488a52d58292052c16d84b50bc94b4e1db85e4a5a306dc0158380a59f010c1d08068a59b0b540a452cb805e026231cc63d0c7218dc2e3858b105e2164411476b90a61daa964c1d1008205fc0db52c784424b1602081d303711f4e42887d2a5871b6c34992baa5831b4495e84a50596202431892bf8e56215437252bd8da21edc3df872b0e4e215440884a3094a18bc2db86e4a577186418e87068ebf1b5c1d6813f0ebe1cac3db8809254b0b3c31f84a68ebf1d7c3ed92a502d51c8e0c682f70e454ae615f82c100d14ade95a86e510aa1cac3db883d0592170c32052b58b6616e432082c9252f210442787ba8fbb1b7428b92968e4713941af8673011a15bc2c1881d0e461df43ee928f0b8a0f6a959c7e10b8e1c9c41a5289885a1b7494484bf07820dfa958c8650f6d4abe390886687b3106c1d583d8a55b1a5c3634435886a12fa955d2111fd20f3c90a528f8be64a3a954d29305994a2e2b786750bda4a2a953c5d105bd4a962ac83d8a5471d4c4248744a5431a94330529f8dba0edc25e46f38db217e41db86f30c9212f294ec5f90de14a6e1d186c2a5331b742168521252f0ef425b52958dba10b429083bd097d4a4e433929190b21ee2947c08d04114a3612a82c8a51706342c147e58e8621443f25289877a10b425f52878b8e219c942c859105d4a0e12b82cea5031b5421484cd094149fe1a5839d06c9218e4328862a4fb1c9c436527b897a197c1725279897a10d62198435005949de2ba86150362166293ac3510709) (ReplayFast.packedGroup 6 0x2524473895d130a25fc4bb82f303d617f41d684d126391b8e33686dd0db61b3c36f86e312da259c4a288e112c2242434382f3099a10a418592b704aa248a371c66d0bd200bc01880330ade1b3c1af84e30afe38c4765881d109e216c372820304e223522f0c23b0ade265c4dd8955135e25a434385fd049217ac1d688f9122e07ac18585c7106220cc417884f10762164412886b0f06162437f821906d61444050841312e106564c585af1226253c36e864d0baa191435485e10c4e065448386e3049e4d9495c81190d8e3a8409984911cc2067406d8e99038e09bc15987ad10a61d2c07b80fb09ce13dc75a45898bfa1622398c8490e62012a490c7ed02e21f1c3b448eb88421ebe9b9804a8dc72484489898b0bc206542ea86270b4a16bc2cd894f0c9a1914354824f26ca4ae408c86c708ea12340998491033a1ebc36e86df060613dc78086e31e251ebe36e87af1cf23b4406d826f038e0acc3d688530e9603ec07b84e712691ebe2ac80c70f5e23ac21087eb10721d9c0b948eb87160e44766936d1d951ebe2b786dd0db61ebc1c5826f197e335c6638cd3085617f428787fa8f5f071c21087e910921ebc39882b300960634475493b903a213c42d492187ea244c4c585e1032a175431385a5129e1b7436d864d0bbe1914124824f26ca4ae4363848d09220e0c2948cdb12423d6c1fc8e5b015e0094039836507da13cc6d04939844206d2483c993120e1b1a49bc7fd0e9f21443a7493589ee3d5a499c49100d124b6413880e92431b7436d8dee920f04d44c641958baa189c2d2859b0ade065419a890684ff17fc3479351104609fc41fc859107e1902483c5df007a17540218413008200fc36e86db0cb2193432286c70542241c4908e691cca09dc1958e709243177c01e85d50086104c36d86df124225d44a38309125a09f41958f06925b01041958ee292432484020803d125a09f477683f91c8924b678783f91c91248602180411e1609f4774490788ea250c49c893d126a17f4288893b090e24dc215836d0ff506562ef803d0baa010c2098041007e196432681950542241c7918f011c9a3b7c78f8e6d04fa243e1fc8934920f1b7c4be41958b4a1b0432b803f00861934237801d0db61b7c15c8249065e0654496890f120e252c7938f1f08a239b2483c6db0dbe256c46f89331242241c18682f91e3125f64a588df05f224824a5c2ef05e62362487c0410db61b7c4c8894b126e25f44874de19bc203e43ff8e0190a61d2a6f7c52919b63d426f3c2ef178d37965db82ef179d37861c984829bbf012c0478ddd8e721cba6d5c76502e936867b48da11b3b131c6ce493b92761c444a14da18dba36846d2cdb909c635e26d0c6dd0db613743888d7e9b3b13442668d669b37036c0814cdb8db6336c6cacd950a02140c2828d9a9b2b36546d2850d1bcd365628785111b2d336e36e86db19b637d468acd9d0a26377266dc6dd0db62f24283cde10a0e368a5e4c5090a1636522f0c5d50bc2189a4d2c9a5134f269c6c084cb1b91269e26184c51add26966f98d7d09ae37024cec241056226669a387909307095412b8c7e9233213c3d148418cea202e42788410c811d0e42887428bc3262c489894f0c9a191440586c7058216bc2d2864d0c8a1b1c4c1859b0ade1b7436786570bbe175448c824b0bc201a49678305044a00fc4d8846f082617f43438999134a263a48cc5a50c9a191436389830dbe0ae41979365258a255c4d88919127e25f6185897c932b209c3de49838db626f416093649017262c2d7880b129e1b6c4de8993130638244ca86dd049e2674034499b860e34aa3fdc68d08aa1fec2c449958db61b746ff85df0baa265428185011b5637b42088415091a033c9674983929e1b6c40589bd09224d92405c98b0d8216942d7859b122615bc4a786dd0bbe17544058491090e26644cd93650d121b3c2ef85d50dbe00f4020804312ae26c44c184130bfa269637f936b12e5267e3f3873990a61ce24cdc98f26c9266627f89990a1e14444c78d9900d2033c20a499989fe26646ef80690a26033c20a8da09017262c2d7894f0dba177c2ea880b1be626644cd84ff0a1614246d08ddf082a123406780689017262c36085a5129e202c702899f091a04cc6f2850f0d0e17f436f8d4d04761b3c32c864d04922ff462f81eb06164bdc0cf81a30542345a4cfc99f26c9202e4c586c10b4a253c36786590c9a177c2ea86df10164d944c585a50dbe14142ea85df0c9a196436786c11016253c2d78993132a1b7436d899d891a14b24cdc94f131616bc4c989950dba1b6c296848d26c926567ad85591d71264e09b898d81aa01a24c1c6590c9a0c14184830b053a0924618480b8a0a00fc01e80410086255c4d882a1082617f4343893f12e60c241d786ff10ce2164405936f1305262e2ea862092a70bcc17788d4925b254c4da892d127a23d40c682ef061245fa4bec1a31dc506560ef81949227253c2ea897d1226077c2d78622929f1754494c5ad0c41244e4be899d132a336c4c586db0dbe24a479c824f12260cbc9b8830b1e3124a612789292572253417789269253253c177892892fb2f244ca899d0c8a193436285af0b5a1b1c66d897d131726944d3936492fb1b7436d824f13264dc4388899b090e25f42668f2b0ab63cb4287898d131601a266dc5d50c4d)) (q (ReplayFast.packedGroup 6 0x6ea1c0c04307010e16021838486ff010c1bf437d80860df21c1c04307051c2636d87088e0f1b6c383470b8db61c2a382c6db0e091c3636d870c837301040dc44bb8dba12ea25cc6dd09710b9e36f82e6897f1b7425f44b78dba12da25ec6dd09791bce27786f28ddf1b64377409d805e02720c3c579030d02be01e80ae816700f405945998aea1662088c03f0221044e01f8112822b00fc08a40b1807a02c2055c03d015502b601e80ac813700bc04d409f805e027a087c03f021d165e2ba85968b2b15d42ca419d806206720ccc0310331066e018819a86c700cc1b1436780660d9a1b2c03306c90da6019836885bf1b7c16f42e18dbe0b82171c6df05c50b9636f82e48de31b6437846ed8db21bb2375c6d90dd52446368891092071b44481497b8dba4d4a4b1c041263d2586019927e92bb0e2c4754959815601f44a9c07f0bc92546256814c86a70e042bb83530cc125367bf815720cd021633080ef010925262ee81f903ee19844a2c42f086200b249ec93d2266154c89a493d8ab2155c91640858bba02123f1c127127902162ed80850fbd100e369860308061bfc93e87e292670d441bf492f8c8e193c361492b80fe02b2493c03d008208ca48fc575036225fa488c6d50dae351a485cb430a262d82482c5ed031a0812481c6d50da637fa47ec6970c1a15d42d29358857b010c23542bb857a0aea478d273233e15ec93048ef857a042c15046cda29a15ec88a46cb8d96190c36648e18d7e1af409d48dd918e15b246acfff02be450a468c43111550d561cf83a306a9231e24789328eff1dfc52a8d6f099e35f2460c15302be3e6a45ec13302621b1a455c48d08dd229e30683b30829227e3db802701ca06d415242bb857601a244dc16302be4072423d11704de44ba40fcfab02ce450a3dbc03f00820a923d1d02d02ae3db23cfc0190036052a3bfc77f0f0313942698dc08eff29cc2658a888b1743fc0ab900680b718344944017802e015e30782490c4d01362b886010d1e162a00bc8a3032a1dfc6ee88c700ae1e8c368879f002e24444a689a90616207a00bc8c7032a015c3d1877f0f3e3774026801700b606343c0827503661edc482891b0612229a3dbc89b03ce38c40c685f10ce21b440189167034626cc4a893030f6e211c95f4781832a231c02b87a30efe1e7c44f818d118e17c40ca8ddd0f46079c45e88ab0616250415c8781040a08ec181833c8f0315bc33886d10efa1e0442787c9103a21844b048bd831a231c3d188a780620c0c8bf489b860e0c344ac479f91a2377402b879f11560c2c465477f832a231c02b87a30efd162e0d1858a8f47254c48f82f911b91dfe02b87a30efe228a43ec12525e51dfe18286d10efe24444a6881f93161edc432885511811dfe18286d1031a1dfc482825503d60b243db886511ce242a3bfc18d0ade0c1433885f10da2079c42386e510ba20ec40f877f0b0208142cd823b0c55211e0f3818d0ade19c42f886d1098226ec423898b0f6e219440c877b11ce160c10483d312b9211e4a284e312911cae39587b68f47228c182879f80ae1b4446888dd11de262c3db886510aa238221dc64908b21b1a02bc04d00b6005c6f781b31c6200c4017889b1bba229c02b843b05f2240c497892b061a068c8b382031f9510ee01888d111fa2354478830d034609c48b34057809a016c00b81b3005e00c401987a311961a2c02b8903124e24ac30281e7061a15bc0d191bb22ce3f2c2bd81ff0b164c3c10b4057809a016c00b81b3005e00c402b891113460c340d1916723663f2c0ff826f23460cd48d540578d1617c4026805b002e06cc02c8057002a004c0c680ab021e10ec186889e8877094c338803122fe459c820907d04fa09cc8bb843b066a083c8b6443b8ade1b443ce879f10761f2440f8861108e160c37286410876242a3d1c6d1005e00c446888fd11aa23bc478830d0d1619c42f481a322ce3f2c3d186e502ce21f244dc04d00b6005c6f788a7113622f417c88a2917b235417d887c9137226c45e48c192f617c433886d10dca130427189bb12c5226e02d8017009a37bc0d98e311136228c0c688c09c8b15bc40c87990b0209cc2cd82a70d89239e33685e90ade1b4440c88550b06110c37248c1805e00c444f88c1034645947dd832d221a057c43c48e191c2239a3d1c25310b6213c3d1826f0505238633685e90da21b9426084e313762382718c57512fd37be34c825b0f0606d46f0c5a50c1218826eec6930e9536868ba907b04fa459266dc79d197f20ec3bf49bb805e00cc1f949af875e4a024cbc1571d05263685e81571f49105e30684168437180434781a30435262e0f6928c930b42ec0ab8fa292ff169434a86e292fb25b40cf89778476085a4b8c60d0c4d25b62d289698c12188a4b3c3210e9525862c186e5088626124adc42b0a1e128a4aad21d0af648424a7c9471f52055c860494782a6057c7c9493d8882378249ac6d703da0c1c16449239f42055c85c491784e6207c41d879c92272074427877c9213176431348f98f0e1ef2429c26f23e920ce94b8640905f146c2b548259bba012a3c1c2b906260a723a5c60b0e0d1b8e30485968d9f183c12486228bc30ae434c86c48bab20ec40f4195832a00bc019898b0b4a166c489856f0dba1b6c36785df0baa1b7c31383ed0bc217a433682490dc6) (ReplayFast.packedGroup 6 0x3a961ce8ea4a78b05f40c753c384e23b5a9e0c6df04b64a829dfc26305c94ef60f99318a77741cc7c193b981a2027a9dbc12f02294ed606680b0a767184c0d78598a763181437f53af8ba20b929d6c30127554db6337936ca6430c8c0f993210ca60b9a9d5c25b06260b829d0c2fd245b19bc916539f84b60c849cf93a0a7530b8417186530bb21c1a9c0c5eb27014e9e0f982e6a74b0eb41ed499f81da10dc012814a9293252416f4093933e024a9d1c0e50221227e44f81b50046052a9d0c69f06421c1a9cfc5d905cd4e762a983d6a737096c18982dea733184c350837b0b294e5e0c686750b014e56129880aa72718dc37f533585de214249cc31706024cd449c86eca7230a9c14f43258d3e1864192538f857219e4363538d8d02202a9c5c25d03694e262dc86e4a70f06341395385893e13da9c1c42909454e061af8582a6ff0b5c330537d877617929a7c2f5027e4d3a991c7090e16194c99152ef8c264bba9bdc5c109414d7e33885f126bd4de61828708a6e71a4c384537180e600b29b7c13f029d4ade33892b6a6db17bc372536b88f211129b1c5ef24e14d7e17c86e4a6b315c4347880a9d6b181c75a534b83f20b8a0b7d34b02dd4d56033806309394d4e2e192a4a6a3095c165534fa57a0b2a9a2c13302294cfe06883eca67707540dc533980be018c0bd49398b92174449c53358c86192c38393238bb20b7a98fc1a3236526664cc8242a63b0b540a6530f825e043a22ac42708a94c060f582cca5ff20743dd52f7884e11123d7c7af083d4bd603e80b29e6f01dc9654761876e3cda0b5c76102d54bbe1bd8410a5d71a6c3088704a5cf0c5494152e38cee202a3e4c7c90fd14b7e2ea857ea5bb06040cc47f386be11141eb878b0fe54b6e333842b08f23c2a968c4f123e94b361d38594a57f075c0d952bb81ca392295bc2fb0dc94ad61b087c70095115623c8454a5530e7c1d086c2a54b1c9c3204f0b86be3c2a94bc07b01553cae1d58f2a83e308d411b81f1036d4a36215847925024a2622a87f910194a0e0f982dea4ff49c4252527d80f602ca93ac72f0f2a0902907c59d1dc717ac771520d8d661abc9074f5b9eb64832785c4cb1e16163a939c4f10ad149c697c86e4a45b17c437251f58bf21baa8ddc07b1ce1468e03d80aca33f173c37551758ac21b2a8b6c3b3082145963498704a21b091c1228068a1770c7485cc6190e15419e2bf9041888a40b63fa88209f7717e427786ea9f471a744bf4fa1877a13b425b4f7f8bf21bb27b4c6171c993d6e35892709eaf17e43784f518856134479cc3ad09413cde27584b69e571b440f682f526393c9e0e592f29e4707640ce4f1f8cf21b12789c4291e1f0ebc2504f0b888a1fc44064f078e4e4a02780c72f0f2a090a776c46b08d210c40874ee98a2a10b425b4ee386be15fa76fc5e90dc93b4606a817a9d9b07b41684ecb8d263b1630b87049d73033c0584eb583ce20da752c34b07013a8640684a28b1f0eb42c74e458cea391213fc57104fd1d7e269875e92bb00ec4ae4d9b8da24ada4acc03d12b1227e12f889e8ff715c43fd498b875a4a924b3c7b726bd053e36b814e813300bc04c44358dba10d22dac5b52569256e3469350928f1b7499a49398db64cfa477c04324e923461cb92de9183010c94448ab8d2e23ba43bc10911a110ee328843a90eb1b6c4b343258db60c92432c163118121660b0894690a31b5c4c5484f806e366a2c4c5710b11213602089388f07096c3c148498da6256a422c6971155210e36b9362907b00fc97a483b860e4c022c7c6d50b1d20e61c992da903701d4966458d8ae21632166c6d7059915fe2b7857e820b00dc0824103806e040a083c037020d040601b8100814700d405140a5806a0292053c035014d069e01c81a6834b00e40d241a9807206a240bc6d725050dbe01d836e8fd7216440d47cb90ca1f2a008c83900211f3e41c87ce8eef20e43bb476d90721db239ec8390e791e4e41c87928e8f20e43a347d790721faa3eac8390fad1f3642487cc8eeb21243ba475390921d4a3e4c8490fa91ea63e487a88693205c1a447f5902e1fd23f0c8170fc11d8640b8760906f20ec99d481d909e21323cdc84f0f351fc642787f08fa3213c40e47c78f8e1f42403c7c7100d1fb63e387ec90571f1c43b47d98f8e1f6240ac81510551f1640a87c48f8720543e14795902a1e523bcc8150ef11dbe40a876e906b205443a477190a21dc2320c8450c8120c642186408f9720f432045c7906e171a39bc8350b8d1cd641885c686931f2c1a4404b8e6e012a397c73500951cb6397804a8e3f1cb402540118e3e004274cc30b0c0a1b4c09f81ed25510b2636b82c885a31b5c16842cb8dae0b2a167c6d7059d1b9636886e48dff1b4c37f44a58daa1292250c6d50941128e36a84a2894f1b5425345818ade16022c1c56f0b051c8e2f987229267010c499492b807a24aa1aac57706a939e601f92fe9bbb1b6c6ee474b8db61d2a738c03d26a91b8e2ba86e29cdb17dc4b841958db20652734c6db25dd399636c934e9cc31b6c99c4e5b8c324d12726c6db2645392601f92e29bff034c9654def80864baa08bc03f022d1c9636c872493771b7497349b380864b72114c081045126a60eb92d0934701d4965497f8db64aea0d9c041036506d602081b4836f01040db41bb8082))) (q (q (ReplayFast.packedGroup 6 0x535e03894d6a9c30474a70551d874e18a2a8dc71f0e9e213aa8cc5870351545e1cf813708b6157c24a551584de0acaa89c561026e1272a88c3a72a19543e3048626aa1b04dc525550b895a13daa84c02125951f3e3e7847eaa0f04e436082c2aa0b0194161550387420e02a80c1390d820e9c24c54ff81a2026aa7ec0d125950d2e1a5839d06c553ee06183cf012153e60378090a9ef0e2c1b754f596ee2dd4a79c70f16e553c608f81cf020253be15894ed8f661d5aa75c06d016e0292a74d3f30221539e0e082b085330a5414c8660919f0e7c1be40cb80e6032c04d48cb919e232c03454e58c2e1c2a009c013003201a2a71c05d00c21272a70c03702dd0d361a68362a9bf00ec1a392b4a9bb078c2d854db80ee01e42f24f6988be3da2a6cc3a506c9535e1fc80a49ed304cc9d14da59396274428889dc949700bc068806881270e4405e83cf00da024c20f49a58a4e3da23bfc77f134a369426c84dd1ac91dfe6ce89a4880f1dfc20394d709ce138c52554d7880e29a42748d64880f135426684d1148d089e203840d0bc9087e10f82270bc9535606e826f01ed534e1d08591126553462ae817aa99f04cc22f811088c71cbc3d982ac81d3118c07481109cf3039473c54cd88160df2a2dc0c528b5532e1c99348a99327744e3830b1381531e3f58822812b02fc04a47df80f61f7aa62c03f00824f3aa61d4ad1d8209c477f54c18172394aa5fc1271d5d52f6136812501ed52ee08d80db020152aea558f4707223d72a5cc271278952de03980aaa96b15e49e654b3819202ec72954b187460d92a57c27d18e552b6136826f1d8552ae1cc83951e7d52a60b081531d19529e05f80c71c692946528859d149d52160b0815f1c513aae00c804f01353636327865b08d2174c2ed84111d5a3aac75794851b1a3adaa3dc39f28f514fe29f8eaf1d6e14ec756453fa94e3d4c29f8f58a94f15542a18f62a94b1d5408154a39d52054c74754a19d5a054c748549f82a603743f1549d906e1ef41674d8d87ee112c6c6549b88823cc2a4ccd6d1ad616746b45497820624dc23f54958e86028aa49c57924f552461cb948ca91f0474081548d818a3c02a3ec03b006e39d2537ca6f0b3a29b26d8c5751b6216746d74547a8fa3acc2a38eaea8fb51f42aa854f1ec151f67aa854b1ea551e6a3c947ca917171425354898af2521e0ee8198a0cf17ac1af9066a903520475454859d52520e2208eaea903156479f547f8aee0d92a3ecead0aa63aba40ac8150e5d51ee2ba857708b60e02a3cc5570ab23d4a440c881110a01a22a3c5471d5951bea378a12a8ef058c0af8e38a8b71cc4a2d54758c9e19742ba857900c604e40da82a0a553193c32392a8a8e7144c59d54718cea15ec1394d158dea365468a546f9d3e09bc74b546d9e9e3d8c2288e7ea8d7058c7b554698c8e1baaa33c81326b60b2a9a1c3a126851cce399847ea8cb17242e88234a8c71f54401546182661184a2fc39f09314d0e0eb93428f9f1f3c401545d877a1052a2dc76502e551660ea81b6a34308548d0545784b61a8c14f545584c207dc16f52bf8b324afc2ca5453a19e055c7de5451828e4d2aa27c693286151367fa918903fe4762a25c0d307d951262fb80d107dd31465cb8c51031a3062a23c0cd252d51161db84eb09754c5632f9314a887178c0fb81f908695106314833b0d9550fe1af940883b7076c0ce543d804e0662a1dc5a50c4150e63059430a6c71a6414f4f519ea213449b1462ba6ca18a631585c90c51256e2b8895aa86f19e47325435825e0442a19c2530d221f2aa18c3170e0d50be34e8708a85b0dec9cc942908e6166473c81d7004e06ca98ac4bf07864c52a15c42d08d150a61bd86a108d136ae3988daaa84f01d4171542586024e6aa11c5a50bc1508628a89baa83f06d414e541d877a10423d4c7a90b01506e28a8760847b030411e808f28331ce43c7541784b60b7aa0ac60b1c99504e3578444a82320dc418540f8a3e4baa9c7c699271d3b2e28f8ecaa81b1754407540b86761b1aa04c57f07ae501e3f08820a5370da41d2929aa80b1464382540383ba0672a00c3a506d14ffe12987caa7fb07ac16449df83d6277a425c17f03651ea63f5884a850f01340d188290f520a1a9fdd3fb0266044473c8459052a4fe200bc5af002e01a29fdc0e701d24fe635e86b90cc14fde013802102124f1a9fac21503494fce07480e70cc14fc603980cb25954fbe30a8230835b009c01180cd025e02ac0d6810e87e717242eb83ec87d70fcc2e783eaa7db0f9c1f085e4a7d709840fb82e4a7d3082c05553e781861c7a04ac15f012920e641c80908fb31b041d385b08f8f0e942fb83628eb31f643ac4795807600dc857423f8e5e1e5411f474186c21f1c3a053e580c6126a9f1c101001a06929f0c3a107054f7e2e485d707dd4f7609b849aa7b71a7c38453d98d4618540d885968547071c01b811f26910a6e151865305354f5e4138830a7ab03ac3304291803e0d92144c291051219829e9c081029544f69e9913b070e44f489f53d3872244fa89ec38b227a0d2c1b253d180e6032c05653cf8cba193c15053cd83b2066293dc1db033100ce019927a9be30e5c2aa80c711d536f66f88dc7098e36f26f8c4d9099a37c29e5c2571b3503e621f80f8a7930a2c08a53c7928a11b210cc1ed0431) (ReplayFast.packedGroup 6 0x15bc2f5835f2c421cd2b15c0cd12b158a62818f129e1710a47855627875657cab12c5f709d6588e1db83eeac431fc4222561f8ae217fc1d78836a71b15c49c646578cae196caaa561da7e2104ab0dcff303fe461ab0cc5db0cc1580612b866f2c01585e1cd9526ac2b170c31e82c8ac27170c4055601884e5802b08c087040d583e2669382ab4b1334ad2560d8c9212f2b05c1571f69526ea4d8f34ac130e4ca9356078d2a1652b02c3ab106d3cae2f786071e55580e3038836ac031a446cd55ff8a322b3a3b7c041008616620c8c76f03211dde0d287770ea94f2e34293caabfb019c0da55d1885257420bfc17f036957ee8d18234abaf15c4aeb55f9877a145c25d502da05a160aafbd407274957d622287f50c8157ce2b885ff106d1f0609f95e70f820b32af8c42d0cc157be28a942aabdb17fc41653a589964e92af5c25f00594dae213936aabd30d941f555e7827e57027f1d269079e40627f0cfe307963f82af2c7c50ead578eab895c0abc3054c87455df8f76577625385c110155766214813f2bb1576e09f8b6eabb3574cae055d78d1a202aaeac6110d36165aae9c6d7101a204c405935b0b860b42ae0c4cb2b8157461d784a6a1bb132c1d690dca88b1464a224029804a00a40a455cf87660fbaae6c02902a1572e9ea8150a5a717dc96955b7899656da9cac685272955a62b89568ab9302342f98206a1bb4c1cae04fd1a1ba055c7e855c79fe6057c89b55c58be620daae1c16502ce44da98ad443262a0b922b2c4990ac9438632884be87cb43840ab8fd887bf0f7c1f285e4a74f0c8c9d35569834655a2adbc67306be56dcae0c4292b7f0eb425355bda9b6026aaddd41b029556e63e58818ab6f50342c155b581a6027aad9c5c92b5f175c1f448d5ab5e058c46a52838d2a165a18fc31f25054c460129310ab63536c6ff50bd80961fb420e48d582b642f240fc8d502c6207aad7d12302a643822d1c3990b4556b687481571fc90de602183790059517e0ea81b4a59b1264a2f92ccab5704cc08853ef83624fba041c08300ea0fbaad4c4e5099e35faad3ca9f0e463622ad2c429094d568e32f82d7097939c61188e710471568601280acab3f0984abe82e6ab3b126409981390535566e0da829aab33510c98a82e6ab2f17dc30683b3114e10449f8896107d9171e1d685c7106e4d6c407898aab2b1c9c252559380ea02723d2c1ed04ae068c14182170f0e1e92ac8ca711ada02345f5558f8b3608ec314558d878600b2219c433078212daac5c60d0a2e1052ac4d57d27d552760f686012939561e2fa874b0c861bb2a4ec6d7293956162f5856f031a079c17b882d0ef64a3aac1c6930e0d56062ce804c92fb25f4718557f87420df2a0dc42d283555f60118027029549fe1d684d124fd55ee3218706aaef17ac2f68bd0928f1bc42e78946a84f1b4c30281ed061620dc3de880f05a218fc2534077813a01dca13551999620eb464853fd84aa0bac9fe45818cea1ef43dd85d50f3616043588272913f227c0dc40178b5a005aa6fc3a306d1252636f89488f9f0e4c3e753f78712537a6f8c12b1be14a36341928c86a7010c1a952f78cde4bda0e1c1c32a314d3e02c93f68fb3078c3ec42878d1e0a1a906c4d5269d3c2e3398f0a9eb748347ad557584ae55daab3c6112ae955961c6956681fb049407e54d5824a5352a6bc0bd29ad54ce1e09532a97306f4a5c4573874612621a4c5730691234606488d0aa0f0e84ab2549583c6541a9e2c1bd278951d6099947492b717fc4ad53b38d464eca9d0c4e727414f2609893c89f43145c7d048778d2e21da427c11b109d16263438588909b074c42647838d321e0a41dc6d710751e3605d8241292a1e3243ac69f10e9212e0e8884aaaf30e8ca3f41958b9a06526f7c39d1bdd55de0f58309059155d634d92beaae71a4c73055718f820b3aab7d2af0dfd55b63518598aad70e9c24e536983be4da2ab4c83f0f420a0aa31c44b0a76559ca31847eaacf112c1fb836e92a700dc090873083eb07d41168952aacb16441bf43618b9e105207cc0dd024e056c07c40058f9a1cc40028360aac7034c4d15561819e4a5a07ec26f01f9557e09b817aaabb1b041a2555b8f261d9a541c4c7150629a426c8a88aab31bb427e5557810602042f255558c1a0ecc2fb85e4828b10d40a2802caaa717bc1d684d107ad1f3e3e78360aaa31a743a5554f8bee0ecc453821f843e55360678958a5ef138c97b554b87560f5aaa4c67925a1551e32486510d8d55162358697087611a211bcb63168a14345b7422f846e1764117553f8a3a147c59b5539aa7254fc5a55543897612f42168530aa7f54e4a9f84e716e955062d286caaa7f54e44e9552b84b60c4ca95528384b64a0aa9cd53909b2136c4ed553d819a468aa9dc0e9274612f2a9ccb5309c22732a9bc42d0a4612daa9ac24926c154ce01280290866052425e55318c960a7aa97c2ed0595372606889a2898f372426184c9098e29ca6dcca831b72139c6f9552d8bee078401983e8aa570ae414f5265a4ca29ac2718a4ca4cb13a42738d66a0c7418c93583f924c954a696583ea9b93372454784cd14d5372626a84cf1b91549e9a488030901205603380630929168e40a85a2a7ab03b49ea552580da5492a8cc2152a31549605b8090aa470d1ca7b552187224d22a8fc39f00d1)) (q (ReplayFast.packedGroup 6 0x16d600a82e906121a1412b86d70bea16d44b8805725be0aa4781880b0f7655d45cd89e88b6b0ba412b83090d0a58cc43380152bba16d454294288b6b1a141748257061216d400a8be32ce236eaaeecc9f150a32c27d0d5dd084a18ec389801505d2095cb0a80151f422b8ca148aaf0c06005417483090d0a095caba85810f7a4d6cb42886f1ad25b04a0d8daeabbb1c4c00a82e904ae17d4aee961599662f94aba85811b895776174825706121a14b198867002a1b5c27686eb0c923e8496f94290c061bfc27f8c01027a0b2c3dd880b0ade2d32781c32b1e0550a600a82e904ae2f6c6c785812ae94b7e12b86d7175632d4b259574994b20c435792de93ef0dec2394581831a17b42c04015802a1c4c57449e78c1a4d0210cc5f50d9d005610c801505d219a4387868504ae1b5c4f38a8913ee10a4aba87bb101615bc54a49e78432005417486850cd21c3c4f38bf786124d44aba813f17ed279e12b86d70f761efc39389e716d92a1630185110dfd279e214813f099e577210cc01505d20c2434285f513ce25c4994805704760cac19c859b150a270430281ed26061ef43dd935b0baa1e1c40e886f04321bfc05084ff114e15ac23a96be950b2e6c3dd85f506122a14278919e97370c249a89575260604fc0f68b9a950b1834aef965b103d279e2fa80150cd20ba43428257194a279caba87bb0f3658541548273031a2974a148a84ac2b2844a148a16994b0ba400a8ca4a33f19a434280f5233d32961848ca526a255d49e3c13f156532962fa86690d0a095c36b87bb01ea32942b7880b08522b9a652ccc9285232928cfc30904ae1b5c3e0880b08522ebc664967719291f062b785c319921f0464c49e793da50a44f346e3903a19a421384792bae202c35b856f0b361b8c5484015802a5ad2600c4b9097619248cf4015858a13b417485f50dd6190cb0a851528423ba42eb83c30292009c00a801b01ca4f1c242848918015afe33486850d6e0aa45078ee31435585627685f50dd619247d0866906121a1412b86d72d7e4d44aba93032c2a04f42df84b909fe1bfc434880b084e5b0c4f556bfad7e273cb61c0f515c95afe9ad886f0f7619a4184868504ae1b5c21396bf101603d42b789d4ad7f109c405856f0b765afc65256c18c065afe28986fead6b0b14181569d83d65ad4b4e56b38c0a5aca78ac70f1e295af6b578344ad770bb4578416b82d61efab5cc2ed18495abe02f805d05853c56b578f14ad6b1cacae44f15957a09d437a96b5064e0c243698b6113b62b5c41d82f11e295ad655e866913b65ad4b5bc5f700ad5abeb578ae9157a19a4a0d89db2d6b0bc4598967716f95ace3018c4aad630c9c19e52e9868a4ba419f56af8e1e2db22cac57127ae01321bbc5a70d4218241bb8594ad5b092419355f58ade0d7cafa5677ad3a07acac787bcabbf0eccb3b4d4b899e574caef948a978f07b49ab4a4194822f1c6a5569fad3e1baa41dc1ed04ae1a14334842710161eec41d81590591531eac094c7241d5aae306954ea82719a4a0950e18a4a0ef4870963aa6af0b249ab86e4a82315bca0856a98f3609cab53ce6d2ac2104ab52c0f513815a8e2f990dcad4304d40bd449d893a11bab4fc649096d5a761789574ad37190c3a5569983461eec48c8282ad2f17d402b56958b361b3ab49c8690dfd5a461278f36ad1b07ecb41c027029150a618482570a225a0a94ac42d0a4250a494a528d875e4a329bdc85b10aa202c404937aad135a246a649bb885a12fcb4689baad1f1a140d1804d0d620a0a9c4d2910e424e241644995932a0132b46c3b709f908be11781d703e13c0e19a8f02ad1707b4b3556898e1e353aa45c13f29160b42b43c59b26555a1636b81eb2b8b0eacae256838852180c37f8867263658ccb2482e909821bc2907c669241d50a6350837b285239e4239568183ae06e2b3fc5ed0e6d59f61248e6cacf7202c39396798b82129a489c913120953fe03a94fe9a5f08ec1538342978f2f1c3918d2eacef1834b0e896107d12ba64e980f515d1563e2ea8cbf1dc6563cae45675aaae0522b10c5eb075a15bc36986690c0a07b4b10882d0d5e206477156738bda59c612a82eb27fa06342c0541386be504c771566f8bea1bc2b36d2b1103159ae30383ab1059210e17988432459580e1d79602ac27133421486d12c1e4af44069613059d59a6124822eaccf197caf583c1097d5636219958d096d57b62b895ecaccb16749cb56638a1e2d62b30c31f28aa06d2a9bc3b72a6d4a361b6928ca93b15c4a4e565f819a02b2b2ec69f06361d2aaf5c25d2bd5596eada8626acb3148ca0a5657949a0d7c54652658bea1baa421d357108536069328d8109ca2a3ab2ac1fb0bc9594e09e9294aca318fc164564f86be334296dc50f25b55936a008620ac9715bc4194f5789de3d5ab24c5111e2558ce36b92912c65591e35186e2829f04fc267814eac3b5874ae75473a8e62d62624c6051891591611d8e6ca55f4abc7874c498c063122b21c511194559065bb8b650a222cea998c60f266158fe236846b085e0dfaaa7d54f1cd958f636d8619266158ee2928ec4ac73191c37656378a463932b1ac2d90bc958ceb0a883eab9f17dcae745279676149c5ac563187660fb2ae5d5572b9558be0b28f8aac5b203cb1453ff8d0a4ffab14c4c32c5158861d684cb0852) (q (ReplayFast.packedGroup 6 0x2744252c2570d0a4de433492ff2502205c04186850cd210a42678257094a0c1c182935d027e1b5c07a937b0e1613fc9c1880d271a2cb29bdc61918294de634284291d42132c36b825726a7202c4ea52ff8852205c334868504ae1b5c97f84cb1016275425295e7060a20349c6935d16f14bfe0418ea105e22aaa750c0831391205ea098669002a1a1412b88170852020c00a868504ae1b5c75084cb10162a5c968c2ed05e22eda40bc81713ba4a0621486d7027e579c9a995e2902f10a40418669002a1a1412b86d717b2295c0f595a9027e205a750cbd905e2295a652c31d04920cf264cc0151665202e334856f2bea0d7c2f58ca4810732649bc8ea10e2a0bbc574954b0106314427393ca8b6710a4266937b0dca16cc2db880b101a4a02750cea1193203d44ed4ea18bee4de430586db058a3a841db8fbb09de5a5c323864925a612f4aab968c9d43326475080f513a13a869bc92ff25a23a8297fc5f726f2182c64c868501ea10a424f82a90cd22ba423e95692af627041838621137e166c97f557b92fe092434e95dcaad3095c36b92eb217639a44eb956913814b462fb860b0e4a4b44313832b2af54bfe9fe92ff0d6d55a6182956893bf07b44ef5413802a2dba9bccc9901ea54da8cfc3ef07d64f7c1da94d92681326664c871515d25714aa5808309ce0bd49bc8ae699332bc464c95c52b5e2ba4573847d0d52467c7dd84ef0926190c4bf89c309b63d7c36b8ac128262b92ad7caf12b8a326496886431cc214645734c99893e5714aec820b2b5e326485d82492bbb39b429555afabb2571475095af12fd5766342825713861294aebc3071581571600a8af2ab5f190c96854458ade2df29e5d44526f319a428c8761084a19449bc93caa88b2d5cb0096b7060e2b3a041d54b13a20edca2284eb0c1617dc04183ef1bfe189aaa5c6690d0a095caa582f5027e1294b09830509fe39a2aa5c66908521334b5b89c1137e0c1c17993caaa6f00544ee552f860e2b62750c6690d0a095c36b842918a2276c09f84cf094a0c141838b6126ba2b5c5c190bb2bae13fc750552d860e58022e1c80d1026202c9ad85c3059d205e40b87bb2cf61efaa8cc5f70c4254b431354978a321d82a45c2eb181d50a62cd92aea84f100459b5413860e20ea9bec51921754d4611d95c8a55f182c9a0519f89de54da6a5c35f1a953c5699695129a97106caa54cc989ae362a64cc69d12fe2b02648c307184d24d612b893498a31474a0a4bf783da0b224fbc6a113ed2f9e23d8db493e3183420949478c06571248cc5ef0bd2293a3f7c60d26f91f0609094968df304fca9746e38bde58122c0c66704ae0aa40c693fd05d65aa43dd44a5827e1b5c33484291a950a162fb83a7074656bc9a04191950a14449574015850a005417881910e1e2af200ac015050b064438789da802b1c3c0c8828517ee1efc39387bb002a2d4c267813f094a10a4b3c401583221c3c3898015058a3c546e044a583221c4c00a868504ae1b5c16286691e2a10a440542858e1e06443898015058a127c78a8b5283230644389828515d232cc1768a6a850b00540c88285094a160417689e88b0359bc27684c10bea1c945098cb12a32324465a813f0bd615bca1380571831129617582f114250a1600a966f09823994331872503220c2434282570dae0a1425282ed13e215bc2c0842927fe20643f7941313c91606b3784ed13d91296b3784ed0982399433187250dae12942b786f90b0210a440588310c8220342ea87f52916504c5074581acde13b45d744a594363324aec8c98850b0054b3784ed0bea1c940c882eb05e2283c50d8a172c42015c4e041918e2612940c88ae917c906462529429002a0c2412b87250b020aa433581910bea1bc4260828526a2273409f8b48850b1eec3cd827313d22f9c5e88be30ade55dc1d6813f284e015c62841918b021294a14830903222144142969713810a1618493c726a1064633582a92852095c3dd879b04e603d418482570d0a2464141817d033e06f414280150dae399432186e313da10a4405884f0ade06443ab4581894a2eac00a8725094a50a4184868504ae1b5c33485810df24d444f0813f15cd1be63dd880b08522eba2c0c56f0f82286a252c71304ae55d44a395750f7e1c9ca14801504ae1c9437c8581233e35a453684a51b75467e12b95750b0203d44ea46f9aaea1efc393919f196a284c6488cb10ade1be28cfd5750f761fc43de85d5233e286c50b8a0f0852132ca09519faaea467c3dd54298e2650a4adfcae9169550a600a92df89da59ba4a3c9470b023e865748cb2928f2ba46e245b589da251a00ac70f002a16d45a94f038bea25c2252c4d3027e0eb4252863b094d16d600a85b50cce19ac65a481d89da32ca37cc4d3094b04fc0f586d7075a17cc25245b5802a1c4c7d085b5169512962e386f9094916d62da801505d20c2434282570bea3c0c15492df17c627a4474813f05961eec9ad879b12322074437827305062a140de8bdb12e24ca419583350672166c8fb91271be21ada96fc685002a16d478182e90612095caba935b0b0221bc6dd842b150a095c17495750b0217d400a942914da36bc4b8851b04760ce4939969d1ad13c0e2fa82e90612284c5d58cb12aea10ac9ad8caf10de57744b8851b04760ce4939969d19212e6e09f84d32b7d) (ReplayFast.packedGroup 6 0x172cb1c572793f2063454b57259c1e06346075723818a4bca135c26b15e5206e072881aae4309543e5571f83ae258ab64c5750aee5b227a1c64f0cba0894111829c99b7095433a81eb031a241466d82729dab3b542bd8f428fbf03943ef571d8c260decab6571b84da09bc8c357198d4a0c84b7a5717953e339c07a8dd8a4d35c5c2ac855724d15c5e8ae855322b15b2e6738cdd0b3a338a6e5c5d10bb2188a6e0cae91b952a0eb6584c71506136c6e05715a22a448c0ff8fb4ae2700ac0d7837e86c317241b055ebacee203a950d5eb2541499e2d685af00d14196936906507f2499ab88c05500a21252b7ec60d008600f4b7e570f8c221a6c3b751f58cf247d2b61c60d2d855c361cf8410a1730c7428f90b8ae171694b035709860216d2b83c6a504ba1982a8fc0432a3d1276087849cae0b2c1c1868ad4ae0748640b28ffe82d70bc4046816b26014dee26b937a933b072c4ce46f984aa1be2980c2f1260124b64969308ae0304c49d156ffa446110491a56fd8766104a783c601042d16de3df85b71e0d5bee404863b1e1d5be62f882fd0dc94a3e0f3928eadef0c24b0056f58a3a1c22b79d6af06855bc60af8fe8a69702ac94b934aaddf1c445b956ed8b7e1bfab75cffd0a7a4002b74c7e12afd5b9e18e9366a6131a3498456198dba586425f56e58d0e1bfa9bcc68f26f14b8e21492e29b3718ec31686330c7a366ab71c5750b615b8642e85d510155b7e17995748c630bcc2f881eb0f7e217c26a813f0dca18c4167557f8ade1b5c0f5967e91f315bc2f583ab0e6d165e1d7873686a316642cb83512afd085e1838935034623e410b56dd83c60b0a130c26103ee0b9ab6dc18d1d8d4c262ff9308adb302340c68fc6a56f13a42f792b6adaf01d401655f18dba57c2283cd950a0d4f6e18d93daa443110c91056d59626020c57e56d381062c22b68cb1501062bfa1aec35d0b4215fab67c2f509c24d5ab66c63f09455b2e2708a82a8870b6ca2152bf8c124afab64c3a106fd59de2b79676ad230edc2fb86272d220fb26a5c5eb1076135c6a5568b8dae5a2ab63c5f72d8b0edc27583e8ad87173c31056c18bc60fa2b5fd4db259511563418454ad53173c2eb8620ad3f0c6c9ae45898b3a1622b4ec30b15ad340669e80151a015a665a4850f168d5a3e3068410ad1b08240608204acf7135c26d8a54acf311f45744f0b8b1e3c2c40786af0baa20eab3bc5ed1d6930ce30186051865562e1de958aace314bc928566598b24f646864d4ba80e352ab25d1d720a6083c8db5633897e157425e561389f6158a617cc2f061230f29d9d61314e213a46b649f793ee0dec97793b3021a0eeab10c1ed2c0558564d784cd24e14b0626a82f525814e4e2d8862892ab25548bf48378da6180c1d588370f7a21ac9c982c8abef0d7cafb8a029bd711dc6f54f2b89d23caab09c4e309ce294ab02c4e3107624ec372538189fe4e02af1d59709f557661db84bea85b184ca1655c58c3e1792ae1c60b28093a862fb8ea0ab5f13ac94f556f88be124a6a9c50f2ade2122699cd531e1634caad4c86314f54e762c7880f0f160eb41af85eb273a3c2aacfc58f281a280aabdc617082155a6208954b873e0e029f1c4d525a520fe15c86990d8d025e04b80d68eeb094c33b883e86e70dcc20b421d83a6060c10e81b28ea71d4c3ba93e2a48f491c4b09242aa7f0454087869727e554de2fa94638cf21baaa09c74d01f54f2eac995b5277223529cbc1671f4d4e3641d835f2bed4e0623a856aa6fb031c3d75353813a564c0fc82e4a69f0bdc3d05331871a518a969c42b0a1a3c3a92fc50d1ea13f8e2fb86269ebf0eb441b4ee38bda5992750c6df2661149ea9f85269aef057cae14d7383ee567a64cc6dd25a53116028934e94f71a24b604a038ce64e0248bc5f72c6120ee3398ee2901717b49cb4181830249ea3d0c5ed272e063448b44a58bee188a041c669094a202c38a8ae91932146441d8a0309ce0bd49be80830bde1b9442a92b1126a39a418296011599020e3348083094a202c38a8ae9193220ec50184e705ea4df428c92eb04ae39a418293892c021e844118d732d1e3112501c80b1d42138c6bb8c99094a1c54574851910764bac34282570dae4d4c53d8a03298e29e26bbcc99094a202c38a937d15d120ee64c880b0e2a3144574480b9932129430596371016020c35482c51aee4f2c28c8ae909fa124c23e84db2a663d7c1b3925f1fc64e349ae830510760d7c5be538d8106129464c880b2796146427e86a90c1658dc2498ae908fa35dc26d82c52a660d9c92f938d1fc70c74124805728ca032c7f18b309aef202c4ed483b9016020c36b8c47107635da9e5c0831016326497590bb271b2cc4802cb7d1706531c56b480b8d52129464c88170c1658dc24985f515d2020cb26938d1016596c07a847d27960234575835f2009202e2528c99102e2ba49c684db0c1658dc07a868504ae1b5c9e58bad084e202c57553cb81062b7a9c6c4a51932205c305963715d21a1412b86d71d42135c4e79353884e4d4a9bdc5eb1a95326600a9537193257145bf8723157d226e44d916102ce3eda64cc08319314de612b96991269205e28c84ed102e1bacb4f86430bae501240bc5190b92173ca028651096d129640b84a501062b9c982cb2925ff2d9c3918ab2a50307b49828934902f))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc55f818d1d82247413c82a90b36398c5c48e790d91282601e8041047125062e985dd0aea4b24a5a8230923b3b0476b82771bca3af248dcdf1161509ae1f684fc842f5cdc10b81a11be209ac195891b123a34a248dc21704d60ce41958ea71be225044a181a10c9e191c36286c703c2093c79988c70ab23462135cdf10342193c2bc864704d61b140f0819929863202135cdf10c8e172c3768d2b0aea349469081a11a5216747018bc305f2320210bc1a1042e09ac504891b065624741248c68923b3c143588e06923737c45048e0904d6085c0d0864f0c8e390c48e891b06563c1477086c504fa16b49b288bd1cdd390e1248a089c1315d42bc81d3036d28267048df11c86382418a8a09060609aa721ce171c853916aed89dc9c87174c2ee82311bca3cea70bc5cb2d2938560f593569c234ac47224e09842e2b62504c2171c12309c50481a11be2193c2e985dd1c223c7c6f2973a9c2306846f885d30bba15d4b658ce71e76381c6f282309c1315e40cd8a0903425cf2504c26b060209ac579832b065a15e40cd8df10ba617741938a090b36379411993f1157e5d2c7048d55148a06340af8e209c1359b45bf4de58aea15e4648c1d7036d28262e586ce84d709ac5048af3034237c42ba8c911dba4b24a614c9183423bfc154827d1cd6068477f864f0af2191ca56948903323cbc03385871e3a5ccc3648b889413085c32e963914124b9c6204a0998d6309c17d8a08988337946ad948b19d12a6e7438e5d04fa3a2a38bc5cb00ad09ae2ba8b84842f15d42bc8df1041606ec0d085dd0cba085c13587171dc22a6c76e834505ca31046e481651c45310632e85dd05ca3b7476c8dc913f208047114a9b8af20b541968e8703363af4b9381531d351c5e13582170aea15e40d18e0d0e2e310416a832d19c62a6c0cd8c09031a3afc74b8e85041e055472193f11c4131062ba820b0342177432e85cb0c8e1bb41a282e51c26511c54d8c411dea083c7254c418aea3842135c217041606846f8864f0bba19742e585750c8e09ac0d1871706560ccc37682e51c262a6c704827d188232443638e791cd6384617e8c089c133bfc0b08e9e988315d41548ce284d715d42bc8df103763b841958edd03423b6ca5a826b1d79085e10b85750af237c410581bb18823b841058df1064d1c5e2ba8e0d0af2338c604819b2db5085e38b8257042e0ba45fb87bd104e0134704421783420b146f8820b042e5ac2601c66d1805085e32385cb0dda1c5c0f682c50aea15e46f8820b037608eca5a8e090c02068c10b97251d7938262ba8e0d181259b46714e079e0a3cec35993c3074e3cd2701ceff1e5e1acc9e183a71e49300e2f496ce8e2f15d42bc8df1041606ec0d0864f0ba6172c323859b0d8a188c60187171db63b84358832b0dda3b741798e148e2f193c32381a10b361b141058df10aea3244041871698832c6c0d18c409923384469481a318d106860d093ce936b3d247ae85871dd526ae1ca839b1e8126462ba857928b125d62ba8577070214841bf49539c5a110471b47178aea37546e844498ce6581213fcc911919068670185352a0a1b0435485751be215e40f181b70b36172c323973703420b0412793772ea506866f8864f0ba6176c32d8575007e00f40218943135626d4209846f12ea26441b68e171e923b9c7288f4b1cea0e5c0d080bd0892254c13f88710cda1c5a701d7510ba6381c2ee85751be215e40f181b704625d5468c8e030b360a9c32e85cb0c8e0cd466b86ed05be2ffc12986751c1237943d057559c0e54143609755066251e2baac5751be215e40f181b70ba61774b9dc2490461381e2ba8df10af2078c0db975129125cec70357538dda005a703cdf10aea381c7018c611a32335c0d18ebd031a2ffaba8c59b054e37c42e5864706521bb4ba88e031a32335c7048bff04a619d417c87a0aea3541419886c128f15d3e0f1864f0c8e241cb9b573baa0a522436085dd0cba172c3239479066e1bb416f973b2e4a3b3c2a98ed2ae773c942a98f20aa0b15d40f18df12a0a16c267dccfb1ae236240418d349be3191c6f88e6526ee37c43238e650b96174cba08626ae5b13b40a6566d901659b49fe572b81a65ca600992caae4f5c9c5115493874e4f0a4cbc15f132d4f0e0f096e2980715d4b968c029be35cec9e181e30ba617742e58575057216c4a49806107420e9c9bb939b2e5237947618f211e4a3c7401d80570c4e5c7c19d8edd1d4606f46f883f507f202c472553778ba6172c9bb5729ae7633a4a4985dd27365ca29e1d73b2e565d3cba693c31e5d5d3eb9d972b0bba5d34797939b1bc95d362e985cb25b15c966f2972519d137966f282f905e632329e1d493278633a2714ce291e360f3c79056058bd25812ba5ce1f1d3a07fc74b574983ae06d2ba3c3a72dc55d160e98962ae87018402f96e2ae775cecba19736ae535ca46ad57438c9e1974b9f833305395ceeb9d974106060c4c1a157418c9e1974195829d2e7f15d42bc824d049206d2b9ecec704de3c129b3c31926cd5ceeb9c94c315e55ce62bc93cd2e6f174c2e58626ae6b193c32386c6ae6715d42bb846107015cc626c84dd1ae15cbe2e985cb0c455cb6606859d181137566ea859d1bb15cae2cd93cf8ba6172c310484d8c9e19742ba8579053e21349e75729ae4a303c1758ec2ac73) (ReplayFast.packedGroup 6 0x5302487cdc70b3a3712475c55316e5221623687df825e05ea3d5c33b2e6d1e3e32785d306661c1a11ec1bf0402083c11e4779a98622123b9c06d0f191dc61fa850b2c811d9614789908ec73d842288e7c8ea31b1c3a4c5d30b964f0c313472f9b2a1c365e48d148387070c7ac83f91e9d0d76a36835d0896113c73a435d9e96114c73d42af825e4e8a111c03f01ca06920efceb302ce387a001c00328fe0e949e741c387fa10047a441a98e1e2daa0c9c64f0cb600fc021846e831f36f47028dd3098637e20bec03d26e105c6108878c81c316c431240df9b3a269a053c57514a1016626f84e11af9004e2e59468801b11fcb3c848080075cdc0068003002638b40af81651c063aa2009c0131e120494053872f1dca05f402c40a7801a000cab194a280b301640098f09296a3b24137800d024a15d42bc81d3036e09d442680a726921ec470340a781be3cfa02cc039006a05c2006c0131e12072c0e38e788007004c7848125000639cc06d805901ee05f4006405980263c242bc826f00b1003606d80371e7e004c78481250aea15dc3a4874d0e9e4d241c394ab07163cf41c08447020a09d413e8de51dc9000e79f80131e1204942ba803f01be03843d8874d014e000c72780350e5a1dacb9c8ec904de535407b8e8f01b200340c78193034a38b40ff8ef7143a1dc41578df11cb906962bc8577005e5b5a001c579000601660cd8ec8800703843a680591dee3cfc05380df007e004c784812504de535407b8e8f000600343ef872d005e1dac71681ff031d016601f80131e120494a5a8ec904de535407b8e8f01b21f7c02c95611e86043a070c17d01c105c67278ee501fb074c111896281c33cfc06f80131e1204949a480391dca004c78481971d9209bc44140df870e0e5c1c58e4b1e8101ce03780c1011d00c63b293470ec61dac7008125038e09bc07e80f705660ab4001800d01c2037c34286690e62063c0c987cb0bda20641ae4013ae6e1eac0d28e4f035238b4036801300e63b940be803900623cfc39c8123296a057c7649525037a1cc43b28745014a106c0b841a9866a15e49e68ec90026380478d82711bfe01d474780dd02b203dc09187aa834f037448e41a5928201cc77280130ed6069c7648e2d034a0cd478d41a783be15e40cc41a5840652e20becf3f014f032405e80c31c863bda039c0311e7e07544b18073019202f477b82231c9d01ce0398991051e39cc08d81d512c6082c475873126921e443aa8e1700923bda039c1d512c6082c2bc80730eaa1d1c0be8ef70446393c05383f507f24f3479e8ec92d9207247a3417d83aa15e40e281991d91004e3a8801300e734944c840139dca00e40098e7302363a1c018872d1e7e032406387ab1ded00c61c3857502fa3cfa009c0311e62004c1978ef6802700c47988013018a01ca009cee5037e004c3c7824080e70cc475440138262004c77280390aea082c0398ef7037e083c727810f004202ac03080b5019a3aa479f81230e5a05f61cb94ab1e821b04a6e407380620cbc798403180263b942ee865d060a00c41068ef700e60684186830b066a0b7c57a40738c9e174c38340319dca1e3c0188ef7037e3cfc024c0c9048100c63b1833b066a3aa478d812302c23cfc063877880273b9432785d3121e0a2c798870d05163cc413a87730aea004c0248123024e3aa47a09517299e3cf401080310fb23d1a018c1c30b0e393c0d480cd27d1004e1458f3104ea1dcc2bc89ab1d0e004c7a3803102fa49ec7644031a7ea069c0d28e4f0b0e082c058840b1e79004e4d5828b1e6204c401f827500721dcc0f180311d9205f49fa81a51c9e082c0558073002638b41c38e630e5900c60f18579006201a41c38f3f0e5a03249e68ef6935726ac743c1bd037e39e676494b51ded26ae05a8061007215d439689ab1e8e53743608f41072e3cfa487c2750ea2243a70bc1df0aea15e40db8d25851e09d4487d4bb1ce523ae01c80371dca0a3c73947ab86763aa23bcc16d290205d23b8c2751c123b942ba87ab296a068c764826f14391cbe70b8d25279e078432786470e5e019402c8051120e5b8a397c2a70ba6176c3978e6f007a010ca628f3f1c9e104c4878f3c8e5f0a9c73c94b51d9205f406a87ab041607041d083a71e7e3cf47a085530ee238b439780bd296e393a397c0390e5e549c47587791d0d1dc601c93e71cc61dc4a9388eb1d0f0db40d34e6f83c203542e586471cde5b8a73cc1e101aa193c2e58647070e5b8c36381371e7e0e2c79e80431cdf005c19c86ec9cc7030c79f4e439c5a250472747ab854e193c32394b50f5609f47398e43070e26ac7a393c30d8e5ccc79f838b1e79390ea5a87ab04ee3cc47218ea91cc63b241378125038200e49a487b11a4a0aca731c0b9017e393c716822500e602d40554e5d8b3a3d1a4d5c38713560e3c725d7331e79390ea5a87ab1c2f09dc1998f308f5704940e08ec902fa09bc0d287710f560ab2703cd25055d380e19c8f1a9a4b34946f8c6a927860e9c3598f409a4b1ac47a3494180e637fa48ec12301ed246e10193c48e1b3d1438686fd03411c5e2e985cb2e7e1c5cb8f86228d930ae44c8421795e6063455f41a1842e246c3648b7f060a06846f88af3164254bc4a08abf031a385c48e46c98af2197410b83050bba066c173891b034237c4327864715e6)) (q (ReplayFast.packedGroup 6 0x134454340a58e8e1f54052800b06dd3b06092826f05590c3e08095e5061d3afe14d938b053d215e332867110ad3af64e88b4909ce2db2754d24520ae0fe49254e918a262d5a083c1c104fa0ac4a7681069d1f084410791c09d174124822820d20ad3a1e2fb86ce9d03094c1548e329cff0094ae64e7b8242040a034c62500d24da40f086c49cf3055ca6a4e7784f252ea73aca5309aa35ea739c66f099a49c4ad24e6f999e580c6564e638bee39763048e4f8b4e1882725c3cf07224ad2395c1e705e257243958934978f19c41778bc69c8f178c1f647a58d1e1e92708d3fd031a38426d0c18d1b41390eb2e82c29c7b057c0a98f8e9c6f07b47834e338cea4e1a716d37b25f658a2713c1a3261105f60be905b20ba0fdc82c45c78daa171a712c5f50c16188a710c60d0a2e507270dc4cf2c9138661e891e09c2f09c41378fdc9c2b19e43764e078c125c2a702c30b2669380e12988409bf3133433785ef24e2163a206c249063210326f8c35f09c624ea6f2c5f50c4d36f6214819092774d7c49d928a9b7317cc9a64db3849216943144db18d2a16943614d9da5ce192c7324d7d9fee15ec8014d25a8e24a2a68ac37b0b6121062b7884099eb08048b94cbb9f66055c8634bc98bde49fa5acc55b0e092a0e2cd966c946b519c25149b5ac164322366c6cd22c526461b692fc92cb17c470a4913a8ca015a459c1eb1209228e339906690f3202c17589128f2b01a4312c8b310f203d4451459386be4a2a206c2b9068508b6020803d0bc6175c11c4227916e144c45842219162144445c41f589fe105a056d5070442164401581b480fb01f42fb8795015a42cc01c908900fa065c84081f51f120f3c471896503fe15ec846861f216d07d601a902b019617dc03e40ad869642b203ec035205600e484487951d0239fc03e80cf015a08ac11680a90bca534c31240ad806a40ac03e80cf00be00e4844879503ea06e42c980ac83eb07d401a902b00fa017c030803921121e547408e7f044e5c4c0da915100ff01fc05941f5806a40ac03e80cf00be00e484487950bb2060c0da80ad8b22189203ec035205600e484487951d0239fc056807d081a2562057c06706ea06d203ec0af004a008c03e807f22a257f41bf40ad806a40ac01c90890f2a3a0473f822b03ea089c0564953817a54822cacae914d5131e3478594887b17aca1f438589fa576427b417d82fa49741fc925a82fb10041fe9256808f172c32386eb2a71011654184c71b7100be0238045016a10f41c2817d00060d5c32d85dd0cba172c01780cb01de5a8419883372d8a0b7c0a6443d80060d5c2ed85cb07d24ee21c2c047008a4ee4023864f0ba615e43238385279a10f427885610aba1b1c38281a10672530c4a083330f81250665c870f19751f0632785d30e0a0684001835729361bf42208f62887b011c05a817b008e174c2e58065026e1d443104385808a4fc4044417d86760226a598e47017a3be2023c91d008a3ab405e93f11c8100be01785790aee05f2022c089008e011406080b7018624747568e771ca63be407e8eeb06763c34426827d1e1a3d4c32785cb0c8e0ce43c786c70dda068435996ef1a4d0226044839f008a030c0608ef9016e394c01e891d1d5a04dc2e985cb1cde1882044c045016e030c729803d123a3ab409b80c11df20cec04483a71cdd022602280c101863be405b8e5301fa26d402280c301823be405b8e5301fa3bac73b800306ae176c2e583ed0aea3c34426827d19ea022451a4047808a011c06080c3123a193c2e98ead1df2157c7ac870503421bf41998f32808f193c2e9865b0b96011c237846d0a365b243104047870a14d402280b70186247400183570ba6176c2e583ed1d5a39dc7a48e531ea6114421e855d1eb21044023443d9ea6000c7aa83d3087a358a023c047016a1f048d18e90870b011405b80c3000615d42bb9503070a39dc7298f531eba102c7ac844f08822642022c0451c6625045ac85d30b9615d42bb8e35019238944a9839f0702121c9e1862092a7000c1ab8e3b1c36193c32d85750aee38dc236844f2a0638f44a989908f83113c00180e30f822d6c1af8b2696b3247470f800306ae176c2e5947b0aba38dc1f88e391c6a0f2c21e8b249283011471989411c76247470f85750aee4cb41bf840b179125060228e33123a387c05a864f0cb613fc4a0955f08d92506327865d0caa15d4323932d06a5011670d80030c9e196c1b5834701b6011427f845308e625045ac8d251c32100468a4d2588a6000c1a380b523460fd468a4b5988a613fc00183470c9e196c32e86472c3234545ac850316ad250627f891d1c3e000c32785d30bb6196c4a085610e0a12dc71c81a108865a624a0c45300060d5c4a98b46808b000c1a38e1b123a387c02283571c76250470c8e350192389407e8e231afa349429a855d0abe38e44a98e37079611443e74d7d9c36000c1ab8135026e52d4713884d12a6388413794ae9a4b247470f80b502f52f2670c8941817a38d248ec91d294d1d663ac948e923b2f244a0891c9a2b01140238d1502051dde3bb81009a2b1d543ea836e979303140638ef8871f0e3c9a447518c9e191c3a8472d8e5a1ce40aa94f894a3258c3b2947c9357078c01949a782a63a4a4c8c64f0c8e36c43618db292c700ec01c8ee68ec71d8c7a6491d818e) (ReplayFast.packedGroup 6 0x29842fa86ed0cc650dc0d5813d09821c4c6028ca918fa04f46194ca988521414389868b19e206449998ecc98fb2984a1b871319de367463e4c33a86e4eb458e4c0594c250dc0d587130f7e0b1409f863694c306ac282886d0e262e7c3df85351952298424f84f70dd204fc1bd8de10c6d2986619850510da1c4c5cf88210a6a127c58d8a610dd213d44f38c23180930f629a84f6986706ac282886d0e262e7c29a8ca9093e13d427b96b70bee1efc369837b184618dc09f8c3d1aa234e45e58c3303ce15bc1d7967e8c6f27d450f93fd14850dee58d813f143a4ff44f941ab8a6a127c27b81ab093e141431b830106f532a629a849f264d0dee53086e910da1c4c654837a991303d46444ca9973e2c6c611c6950b4a25b419a8f1e980b32245e5859b1016354230ac6152875298629a84f310da2e7c58d87130e2239d46ab41ab8c6e1c4c29a849f180a1c440d59267035618dc389943706f7322407a8a4283571c4c6028cdf195650dc2608c7d0a6a127c27a81ab19b203d454941ab8a0a1c4ca1b8313284a07949d59383101e20841bd8d5303550deeb528c22835715bca1b81ab19822ed42f68ef919520dec78e41ab83560674a1b8a6101ea27d2530c56f0bda06344058ef922fe166c17b89e714c131f62828713085250dc2fa86ed0cc631f4678c86d0da61a2c37f85bb0c0a19041298c2298fb31f407a8a3699bf18dc3898c050e2210a426088210a6a127c66f81910d1633c418f8d9d09e6349c2d28e8699e31c44678943719de35449ec8bcb0b36202c6444cf19aae247c6784cdf8c6e1c4c60287110a6a127c66f8ecd24cf355c73a84f29d9b1414a1b8d391aa209247a78e6d1a61337e6ce8cab8a6a4e12602cc050a6a127ca1b84f6980b14144368b81173f17f4b7246378a0a1304214886d0f7e14d424f925b05d218dc2df86050bfa180c16882550e221c4c5cf8bbf286e337a5dfcc6509e659f46d44b9f8e2614d424f8b9f09e62efc2d289e719552efe2fb805718cd2e7e38985f5286e015c6114637898210a4282886d0f7e496c1748535093e1bfc31b86870cfe1a2c1688ecd03ca07ac60284f7286e2e7c5df824906324fba602c4f7286e301292dca35059a18dcb7642698ade09c413495b90b053b1618087248b7313341d78e732ba216e4ab841af89fe06bc97584ff035e1a7c2818ec5167d06be28281af17091ea62fa862082ff07440bf41af835e1ea24a2c6d90c1217d42f241af89fe140428281af16c516a695194ea835706ac2d49646877f416c31341af8d46184c3b7971d035e27dc4a283bf25dd27de35186130ede27da3d4c5030a0a2d1235bc6670f521ada7afc6d51ebd495e3499438a48b01d40a451e38bfa0db428987faa0270c348094df38d2e57ba412c30116351ee63dc83da80e703040df882500e50016a5c82710eda1d3400240df81be01646f946258c4a5d3a8f0c62524cd467e312951ea2ab189495051518c4a5662886c625288527de31289f68c57189431547ef8c4a1fba86ec6252629431e312958ca16f1894b3343798c4a0de20a2c625028942ce3129368929318944a449458c4a2512833c62522190216312808491bb189446e42bb8c4a0aea463c625118d241e3128906a0bb1894989505b8c4a4d9282cc62524f10eee31283baa093189498b44358c4a10d27e9c625259d00b6312802c9aa718146a94e199fa638648f383cf23c538661e98e189fa73f647ea83cb1fa5411632986c6a027068c809502b840207f47e14c2f985e0c341858cee9dbf19b476f5013a6124a7453d47e583724cec0eb86ca8a6f047c080441d87fa14dc20e87e529d540362ec9690a01704fc96045b38da216ca78ec3b31e39400e36a92e2978f09545e34f8f84765cba283c5350a0d34065748d009aa71a246a94f898daa58827b1c675269d3d3e261939c9e9719bcb0a4f098c1a3c223d2c3070f49254e01a895290f307ac43c4cdb85d6336a7a3c3352e81016626480588ee31bd43b84f45825e53421a8c5d706a13d0e2bc97068cd319a49b54f4189b259ea79fc5eb27193cf62f595f69e770c1c9bc4ed98bd656da002c11b0009037606e8ed8834f054c0d34f358d3a5bd203ec03700f93cc6339958e9e5f19ccafa4f1d8c1a5a9a78dd55725a93c362fb919e9e130eccb0e4f078bee577a77fc6d521b91a86350942c8dc71b4437149478da6251a3d0c6750f413be636a96029c9719ac9ff49938cd64e5207bc625074e07844c9400b8396516a002c0db01ed00061e780050e760244000800b1c95029608d80db08a60294a524ef785fa0be45114ef58b92173c209492780ae09242e889269dcf190c324846e9dcb010c01f842d0d2e11ba770c043007a456c81f83f922a93b762c7940d10753b6e4f383b30c1a15dc2ba80032a060d5c20993f1122d22f631289e71cda078430683b3114e1044aa780cf07424b3c323865b0c9e5b8c24688bd08d9103e20784090bc93b660ac94bc88cf054ca6a428988be4d12098c1312cf22dcc23b8b5e82632d2c5a3847b16a103a609880e90512043c08a846727e53b5e76b9013071a402a76bc38b072e4032715c0031c560f3c7994ec99d72103caa64e758bee37824b4c5a912d137f631292b88fab0fd43b896410a062dba018c125017e057c01892e48e8f0dbc54e8dfd09a6361a1b7ce7509d2))) (q (q (ReplayFast.packedGroup 6 0x5aa1bdcdcd06f64d6c437943705d215c42fe8b9f0a0a171c6b495491b89171e0f585f30b8d21b64ea80f515d5214e436857b10a521b613791fe90630cd43144825831a4a3a3d3d4371c4a1e761958ddc8f3333cc1298c8c8eef50dc18085f5060a377402b877716222b7407a94c88eef0c142fa80571bba1ddc3c4830b138203d4560478995e603d44ee4777860a37745aa85f500ae0c2c56547758eea1ddc07a94370602271a3bbd43706022b723bad43706022c423a9c9dd0e8b2d5407a8af28e832f0c1838ba08e3f0c2c1848b8e8def22f476d96aa8ddf1834a2e46b7a2fe09bc8f5468182f205dc34091e1091e18aa340c17902ee4784a20464183da0c2c1664077927201dc579462f999e1b546568e6f2c591856180820589ea59ba0fbc26f231101de18094370c2a24e403b8a8b01ea370a03bc07712722a5c0d7c0f51ba101de32085ed031a15bc03b86d50d2a185449c81af085207dc6e082052cf20aa434289931c961adc40687990b3658a474082f70d0213d2251c429075a0d7c501959f04ce208429d87e107ad081649c971683ef24e476295a7031a15bc72588190f32280c74082f714ad06be1808d9d00ee24e46ec86850c8217b433a856f04a61b5462a81e7035e392c41888191df2202cb438d92835f190449c8c5503ce01dc6ec856f085636dc0d7879d1d020bdc53a40778c82185449c830100ee18bc31d863f085610a46e8818d1a0e36dca128313275a096c18f86a503ca31540d7879d14ea4f4c17b810d272209ca0d7c5ed0baa3be44058d930b364e646ea4077927206bc6e881af0c8224e40c680771a0e19042f6818d0ade1a542608939060250949d6831f03ca04f40fb8c5514ea0bdc251880f197e3be410296451b25128e25384a3075e13fcacb8d9283ef1a5430a84f480ef24e41808ec51ae2341c53a942506260bdc04681f700ee066c7de41af927206bc07a8a3a84cf0d7c8208a02835f190434a8615275a04f437784f50c820c0449c8695275a509409e86ef16fe17b42b78dc103ca0c7c36a84c12e2e59e413381af0946203c2ea880b0b3603d44e08ef90d03279c53242678bda06342b786770d02167477186b71032099c3e546ef92723b1437780f5152d1bbe0c68ed901ea295a34ac3012cdd18de37786f10c964eba30ac3012cde18dc49c84ef0d2a35c453a8dd10c2a2fb234ac69512722dfa34ac6951272277234ac4ef12722ccc31b87230c8324e455f463792722bca30ac72316a91706738807b0471092e12580a91dea189a2dfc307178d16f612a8840869f0e9413fc34f06c906b613f8309061a304a057c12f035a1e5405780b08b7703049a441218242120449b8e7a8b2f10b429089f725291286a7d83cf0e811186264850508c24e0c65b4461827e2092051c123018a1c7a004c1bf0ea61d14051800700121dda141c6b129e106ae18593b0831f1a2c0c787270a0a1b4c2618429094216f42e086ff0eea219a0c7c7110c2a18dc0c78c7d1b662b5a0c7c2830c6e18540d5850510da2e7c29a849f0c0a1bfc345868908c2348c58d87830626382c0c78c07032e464c0c68ce088c3141437a8e070b4a38c423085971a8636646868db50626279c261819724a6464c1a58de90af649022cbc535093e23f467e8d3b1b220c4c261967088c3141437a86d30b2e0fd47038e310b4a14d424f82b912c255040cb85bb08c2130c4788b7c88c336d46a084610626515a2ddc45b0a51165e1d78d052c52347caf58bc0850718dc30a850510da2e7c3c486d3123e0a0c30281ed0dfe18cc34586891a4634344be88fd0bce165c67e42838b7e182431b85a5123e1854436850505061bfc3458c311a3e092468284a51e9e33e2141c6030b7618dc2df8e31033e169434a891f0c2a1e9c36986f7188e3014618842b04ae0a0c32082a70cc61b12623cdb30c6d16fe48f86150a0a21b45cf87bf1a461a2c37f85bf05a22a6248fc6370c2a06ac282886d173e311c1d78a7b0c06312c48f8e0b2afe301a48fc2751c0e1694718891f2cca314c15c84c312c2318caa0819708b623c2625c86d188e2a143198603075e18dc3c486d303da31f44be85e70e6d311e62386370c2a14144368b9f0f1236a430485a51c62247c0cf8c4b2d664c2c11d84a51b4e35847a78d90988f185443685051912311c30286ff0d122d82623c6370c2a141463285a5123e279c6238c631e9e314a632c6370c2a14144368b9f18ca0ae412483191cda0cf46c182e9098a0b2c54c4c898c6e1854282886d173e23f45c14c7d8c2a14144368b9f170518de38986150e222e1a168c257027e0b4230ac5f503561bc417495370a0a1c4c3df83010c6e13241658c891a7d0b2e09f82ca86f704fc98041ab8c2a06ac260850506f53166800820323290b2e43687bf05950dee4368b9f0f7e50dc174830118462c6c1bd82cb859618fc92d4c23a86e17d461141ab835630ce3898b5094c339b427a46158e2618540d5876f8e22375a30ac1ab093e298461986150d2a14d438886090b4a1dbc2798db51a0a398c25282b920b61234aa046158a0a21b45cf8535093e1a2453d86ff0c0a1c4430a4c338a0a21b45cf849f0d161bfc54286050e2214d430a4c05989623f462c4bbf9cda13e2530c711035614144368b9f1ba5185627985f7177e169430a89e7189506ae29a849f09ee) (ReplayFast.packedGroup 6 0xc48cb9167222645dc8c5918f1f7e46341ca81cf00720f3c1fb937c806315bc429816b1afa1b5c0af8031143a282c3d289fa82df0ae4a4a883082d7451c2bd913a80b717d4a1b860d00b60ae4a4a92d880b7016c99541418cea09542f5883b06be2064a0492b10b8a0b22081c07315bd016e0d794030b5e17d4a1b80730c1a596c02d83f52a6e1dd43bb86a91846130402b86270476093c19c832b0206449c89e9113227e3eac09281c704de030c15987ad0f6238043eb93491cf2107c441816b11ad040e35c94030b360ba435481030282463c8fb8ffb04de057c44089fb143a04cc71b8ebf141505062ac86e10e3a031c091887310561f5c3b4842102ea0d6c1c5815f1fee0d2c7fc41038282057c0814141941e59b44f241039f7e3f7c7fd826f0ab224944638c9680e71ddca1b83010bea1b641e3807307ea016cb7e8e6d13ce565cb3e833506720cac82d94030232040c0018f051d8e3a9cba287511e662474a3d8963038e0e443d741038c1a5554ad8891729b2028e012802b03f501f603e85570ab2492203ed1410aa644fa039cc23286e0dec03982b90dc21aa4a9b8777035e500ca4a833706520cd42fa954901460ba43ba84ef0b36015c6ee81030a5e49348a2919523be470c09580c50aae071401c871d10e221cc39894cb071a491a039c7770eea06bcaa4953709de0dec2cd807309fe55cc03e4103820605040b78bf30a162f720b7c5050a222f7a0a0c70d17c2140c5ff41038bda59b4081870d19ae140c656410382061414b21410383d61b5c60e8ccb194223f410d8c7680fb590403e966d15e604063b88505167101f6b208abf0ee214145ee407380fa01ca04ac60b1bc901f6a9b84ef2a9250dc03e879d0a5d01f6a9b84ef2a9217d4313860b0a5d01ce1bd94030b5a54dc27783c70eee1aa4a1b8c23060217d436c807d29b225841f183dd28fe00940158e7f00ae07ecba485e5020218740398095232a466c8ce8fc921a645ac196803b0716030c0e0872d222d02560e3809523be47947ed90e323d20cb401d838b01861cb48924095838e025480b901104de032401d838b092d02560e381ff0182090c3c893472a2901ce8be920524163f9c87591b123a200ec1c581ff02ae01ca03ec37b28060f1c3bb94370d521b84080807d22fa480c8fe832b065a474489781c5018a040c7f381ff0486506404a4103a7e2482c826855912a621cc38e407da86e1ddc33c807d0d2e1b1c080848d06f6500c2d685af0d52040c1968339232a477c0e3826f05661ec43c9814103fe40040a7ca4b003253f2081c37b0cf201f434b86c7286e1ddc080848d280616b42d786a90206453c4239117228a071c19582b3224a1ec43c9814103fe3edc9f8915b12a640fa0a0c8d9048602d43ca4103835e0deca01859b2a6e13bc3ba8777286e0c0435486e1020646541959173039603140a0966d04861e5c415871d0ab246720a0c2b30f5a38040d3814d21a5040e3ba87770d5250dc61182e9038e09bc15987ad0f6a38043b5882b08ce07bc16687bf26b61c9c43786e10e3a1c645cf8ccb08c22872080c12523fa0cb4091912e814716bc02b81b880fb308ca1b82e90eee1dd40d795492a6e13bc1bd859b2ae601f49c780a309820404b368abf154e2abc0c78ab48203270c579936f15c901f61bd85ad18460e0c0d794030b5e166ca9b84ef2a921dd43bb86a9286e1b6435c8495023204cc09b807d2d2e51d475f832b020614a40808ae72cda2aca080d53709de50dc180814d0eea1ddc35494372a6e13040804103836a0a4c0158027086e4fe2080c1012362480c8979205212e474487581bd0712031409f94e080fb5524a9b837b0b5a125409b8133023250dc61183832ae606bca0185af09de0f1c3ba87770d5213042fa805700f9028e2838bf92cda333a03ec2e9037214a403e85070e1901f603e856f05d204048d8920323fa44bc9029097037a15f419580db07124744a2d80a3291a03143a781eb031a4fdc0b792750206053c317410185d2071c0a08101238647248e3911d06560e2413791a70566031415187b08283071c03e90a9215e41e4856832b071209bc84682b3018a4bc2080c27d29de09f40838101085609640a08a348a5301f48ca917d2332445c8cd916b21020cac1c481c104fa5c8c8b9437baa6e13bcaa481af0eee50dc18085f50cf2178436787a706f6247c4188f1f0d961a5c2948d95102a06741938937a48649542bd9194923f1e9c2fa86cf0cf21784a9b84ef2a9206bc3ba8777286e0ba4611870d0a0e1a5c4188f1e8a0f141c48f8b9f117a367a48fc867252223f45f18baf01ea27b247ec1eb27fa4c0c63b48bd8c061bfc53d8b9f0d163422386c6d717f2316c6678dfb1a26368c0f585ed04364ff2283c70d0a0e37d21bdc7a72a6e13bcaa481af0ade1dd436b8777286e0f8c314824d066a0ce4195819d1e3e1a5c294837b0e5f1cbc11b437ba32a45148fe8031200106be3ba877718462adc1bd81af152e2a4450d965d25861e9c9fe8a33117a28120d7c37b11fa06bc66e48fda86e3774305832b1bc922f62cd899486f72adc3ba87772a6e308c4368a6d06f623f445e8d6909de36ea47ed53709da36ea45ecc230eee1dd455b886d14da0deca9b84c11b9a36ec65a85710bfa4ff43de935b2d0a21bc6c78b9f1b8a14242a28daf2ca6)) (q (ReplayFast.packedGroup 6 0x86e815821a892f1c8c5b34243a43640040b2824288cf598c5b24461a89a10de21b81fd04063f6a21bccf51f91090e90d919518b2090a20fc50f0a222962201c4031f560594898440382c25bc21eec5590aae49aa1ecce9116710e0e18689c086f7290469e435b9fea057c89c42cda44a110491b425986be203c3c581652749090e13889e0845f06b4636421ba30607fc7f7421983fe3fc20f7c2f10b8d06be0d78b6f0a022d8a0d7c5090a0a2d5a0c7c5d10b9228220c0cadb061a2b020b7cb91061a2ee20a0c71f0e81040e0818d4f1a320c1c6304103820630e41868cea82070c2c1848c2c814302849188545226502862a08559227101ce1848ad880b70c2c1838b0a8063308c0508073286e0ba43bb8775035e00c433c85f5271e016c081818f1555040e0a082e9174e326c6378c97193a55d4949810282831a4c6ee83290d8d040e5cf850b0a12323c64981ef2559028602d8031271e06bc3ba87772a6e50dc1748c230cf2040c050816f06521b2c363859b0cfa1a4c34b8181043231e463d8c750bfa14240a086fe843315bc17495750f7a4d6c2ea886f107608646698a19103a17f42e38cc68433086465b416f8eea02840f5810300b600c49c781af0eee54dca1b82e9184619e46ee816f0d961b1c34b81810436287463d95750f7a3cc465b421b8b360ba40a08b9f043631e42848c74843717f42cd81eb0bd615bc17495750f7a17547af883b0436166c174814104332e7c2848ae4830307ac6408a2304ae0b243de8f31197905be6ee80a1020606bc2f5805b00624e3c2b787750eee50dc17485f518460a9c19a8181043205bc36786230c1a08bc6408f3b184d08be0f5822f18e2142c41b422f83d61b5c79d9575182e589c3de421985d231e466b95750bfa07bc3de9685194506060f586d705d231ec67181ef2aea329c12c87bc82df166ca1b83371bba02840818031271e06bc3ba877705d22bcc0a08b9f0a8a14f48a0414190d6219c2ea9291107655d463940a18206016c018938f0eea1ddca1b82e90bea308c5d98ba317621a3c0a082a706520cd40f78f3b1bba2ea45c68bb70756106c285860f043208bc05084028283040c018938f1746308c5d9868f00b62ec40d787770cf21b2c363859b0d261a5c5db8bad0bfa142437f886b0baa20ec5d54103806206bc2b787750dae1ddca1b82e90bea19e412a8675031e040c0c0814106521b2c363859b0cfa20ec40c92b10f96015c4288427173105060c081af02060d7ca1b805b00e60ba43bb87750062063c2fa81410c1a593491f80f513de11dc4f54141830206bc081835f286e0ba43bb87750062063c02d80732a6e1304611816f0d96166c2d6940102820e0c91f8553247a2fec5f7836d17bd05be0d7810306be50dc17487770eea00c40c7805b00e654dc26083370486166ca00816f028244ec91f855511d9090e418943682df06bc15f819d286e0cd419b82c102060d7c17487770eea00c40c78073184654dc260859b280247840a0816f227648fc8ed918b016a0e5c09581c51e0106060d7810306be000ca9b943700b601cc27a82e90eee1dd4018818f184613042fa86790d2e57c436186c7253606042cd833706520cd40f7913b247e462c0a0816f23b604ac0c5949083df0cd44b84103a86e0ba43bb8775035e00c40c78aae80b700c49c781af0eea1ddca9b84c1286e0ba42fa8c2309da016c2f5810303de095412189e917d22f8c1d6813f293a015c5cb424384aa15bc36b80f513e627b443f89e30d1e10a434090031e5e20349c0858e83df2eac5d789e117662e8c33984292bce04fc12b868f2ba5040e36b81eb031e040c3de880f0592095c6398a0b2bce31da081ccbf04b2040c64f8a1326a225c2081c5d510763cc42cd93291421016ea9b84ed00624e3c03981af0eea1ddca1b82e91846016c081818f84aa59b49fe859b0f7a1eec36585d50f360a9c692405b8ade1b5c5d38bbb13ca2f545e88bd304aa19d4347842910661be2018c031035e166c611877700b61dd40c781ef0486040a12cc5ed0ade0eac4a395f32cee338c9618c20848707ac23a9537098250dc17482431422327c79888a30f7a5942121c4c10756090c65b8a1d1076501c6dc4243875617b40f5856f0dae17fcaf995ed250a1ef440788190fb6208c164883b12b618fc5098caf17360f64243821b903a331a0f7c0310b3617d40d7807300b615bc3ba8ba7175217ac5d5883b00ae2064b458b8c831f5a5c0c787bd18461ddc3ba81af00e6016c018859b2cda2aac2ea86d70bd620ec5ed8b9717d20eac0f695f2831f00c42cd81af0eee1dd4b36825500b601cca9b943705d217d442882c9031e13b402b8b93172a2e740d3cd4b172d063e0c7805713bd063e37c8ab282df59b401d803911ca23cc47185ff0b1a208c3f5883b11d105aea39850b0a122cda018d4372a6e1ddc0d7807302de016ca6f87a71e3e1a5c314824f049a0cac0ce803109da156c4638937044208da018c5f500e618a431085fb035e09340ce8c230d9e19e42f092c5286e56d4195833904761ddc0b794df0eea05ac1c38031232e459c8899177231e3efc0e7803902461564063815f1b5505ae2fa807300b618a431085fb035e09340ce8c230d9e19e42f092c5286e56d4195833904761ddc0b78f1f0d2e1e9ca6f87750706125408c8531126e) (q (ReplayFast.packedGroup 6 0x331e36a96a2998b0b541a14cb799460532656c457253e14ba655d10102ae403a217d4b112c210bc2394ca998420ff4644484f96e634046e045a9a07a41dc7da85a9109d132626484df09b63592653c5db0ba61052651c6df26fd31b60b38f6c985f09e413b90869257083c7e544bbabf224ac25d4bcf979e2cc42728b5294cb31b4936901d079e4982492c925221e071c88f4a5b985e296c6ac83071a51296e6178c68883f299420f8a5b0a2629da532ca81151614345324ca18aee15d42ed85d32ad1327e7f083d107a64802636cc6d20120f2c80b4c6d87a20f4c92e45c98b92174411846f9832e4b7414e434d869a1be25efcc9f18da05845ef4c9f98da44dc0a990f2993b04a408e90949937326c0b1815b2195326e884815322c1324e79b82e6991f558c5ca49b5a8d63aea432c9b510ca056c0b38f8a97732ee40af8163202932267bd8157206d311e0ad8c469907008c9654c7d9e6e0b8a200c40124c531ee5558af7158e2cb45868b3105e638da5f4cebd099e13545a94a5997d229648b14c7597a20d0a438caab05e22c3205bc871016d2fbe1d68e72979f13a42738b24880310048304b9382a62f3a47ec8fd17de431247ecbef17250d361e883cb1f590d2e1a5834d082506de0db832503690e260018dab11fa0e247a44c73895a4c72638d563068531be6c08b4a85af01d416b8148983b307489f4c6d82d2058c0ad90c098cb27644e689c50106271a520d35d064a2902631caf1154a0bcc56e498d9c7a263262cc2d327f1315627b93de98a71a3c2d9c66f0b6521c60628870989715640ba4c4782ce05a47c94c3982ae056c0ac8ff2983705947cf4c05a3ce306c05d90608f0330142748781180908961128eb89837306c8f3406981a601a224dc49b02720d0a618c4430796291a5f0c03109f926d643289b48b7f27044e389c513b616fc4e14bb397663a2c5f091dc984340540ab9102983b057c7fd443388664c4260dd0b12412472c8308bdd823e2f7260bc5d11c8d301eabc8be2980b2cc426a8b2897d3058c0af901e94bf297c0b18be897f7053442c4bf3ab460c0a5f7c15302be3e5a5f4c15f1fb12f8e2e585db07d12f8610a91a481bf12b427c405980b2037c27484d51af12f7e0ac90c897bb09f4004487f806e21fa5eac06717a92f6e030805d09312f56031849890a704cc4294bd182720b0a4a7c1651f61216642c894f02b258ba5e7c15f1f212f0603393e48fd71fac4e34997932e387c0af81531c3916360f0858c9777057c7c34a43953a290c1778a1e97733ec40b3915897673a3c7454baf842241823ced47b0f392ea60af8163201d297e52f912297434b740cb82a0972f54a404d4b9597422e5c5ca4ba182c2058cae34b9782d235dc7da4b959aee3ea25c9c1571f612a460af81631ef5297e0b38fa494b3059c7dc4a4b8776104a520c61903e128d684791eb050246a22bdd183246615ec90f4a2995520bbc55e4a0995de2c741758aba93e752d40ec92dd0cc105460118150923f066496e891e817f02fc4f9487f807621fa502c3812af502fe06280be93e702fc06480c11f61277e4ef91f7214609f48de49df93be424c13b908493bf09e414091ac932b09e414091ae82a3009c0a8497d8ba25b0249bc69f1d7d00e601b803891fb031c47e4925838a072c88848838192220a48fc5790cc123f61c88daa8b0f161c68d4039807200d481148f38082074c3ca48ed84da09bc83d43dd8a8a0f72474c1250246046c838458d807a1632472c12702363e1246bc7070a5902fe46b80bf018e3f5246bcfa50186448205bc8d7207202dc7d240b98172239406180bd1ed923967d880b7207502e605f80c701723dda471c3530825235e05f80b91ee117162e286fe90df048c4374883817640ea440c043073a1e5243fc035204d21c605d80c11ed921be093811b20e90e3e01d838e90a7039408948478db61b7429648338b96176c1f648318a9a150480e482f905e473c0e2917a905f071c0e59170905709b41389176903b071ca8a481583a606ca3d0cc83198a0c2c60d42ad823609e473b94ed05591b3e57b830d158d19e64ec808d1575128612a82eb10f234bc3d04009841e0022052c4010149041e33c86ce801f047c08340078fc61104003800f094100061c880008fd7270418389c48fb710ac94492d28f77147ca7247af86024a9a3d3c487105d1e96266960f25f248b23cec5db0ba6104a3cbc021015508d603d80810469102e06694cd081656823acc4510eb2559224ac13709291dde5088a5f13fe28a433b85028ea3109c3a847758cc206142f247718b36228a3b4d19304de47ea3a8c4e511451d3e2768c008e8319cc33b8a1a8e5b430c0af8f948e3f450c0a990fa82df15bc5bc4141828205ba38ec08d1f8e3f0c1e58fc08e33564c06b470d84aa1e8237cd14b07a63ec2367d0cb0ab2441233cc5410a8a4312317ce451641171e12a82571901171634586870d1234220b7c16f179d1636067879488cf14b429586172b0506be0d7846716ed15f62be912b0aa644a22bec5590aae481a2aac555203a056c7ce455582ae059c8844529807e010414d4185830a07ec01082648a133d7c40745078e462c62282c04103ae1e52281c253098d002e094800a859704fc176959505950afe0ce9403057e1b2a280c25505d63842080c5350201) (ReplayFast.packedGroup 6 0x1b126b1d0ed02ae3fa262fc30b18bd348eb6189f099833f740ab90e4995f0f9cb5f492b92563f422e7c6dd0b9e175c1db95bc83ab0754161423d80da08f2419c00306ae20ca5f3d12d04de445223ecbe708fa37aa5f3cbe71bad2ec65d88cae9973385c7de4caf9ac611f46ba447b88f611f423b8cc088f732bc23d8cb898c7348c56a43dd98c60f746be4c6387ba457c2a091569817302c60787151819302e3898711181501c6038817091c718342d288e2945328a46314d958b4a5d226c9c6990d8e192c1504d91874a141269ec0c101763dd226ec4dd1a79363e8ec9055041e46e26c1c2492ac1360635f86bb0cc135f62a9853d22b52ec623d84771ad914de13c8536945328a417582f9163d2a3e69c95be93df2a3c5d889ee956b0bcc55a421984325bfa66ac16b16ed2ec654782fb05fa2ec2630cc610e1e317a5fed4010d9527be50c82f913dd2a3e5fe8a8f05ee33526bcc6992a55018e03193a29a9b35e46a682f91bcd35e666a8c8705e62ec26a6cbfd05d6353210cc43f244107f60fe918504324752511ca23154119363268659053d35de85a8281239935c62fc96229acb27044ee830d138927e65508ef713f1358626c8bc69ab72b6402d8b2083fb07f47eb820322dd07f610081fd1f8906b60c081ad190133265a396d516bd32d6b988cc91bb519c6337866d0ce232d26acc2b90d95355e0f983152a69288e5118a7499f317c467c44dd89b213745924d51856e0ad43ca4d4f85fa2e926a5cd431a8e2b7417c8aa89a8f0bbc1798aa49a875a7458f4a07940e5ae461f4d419a3e2e1a2dec6d70b7934ee5888b1906be2c3269ccd3924d114e629c8d3a906f07ac41b4d3fa3c21b0a69dcd3b0a7a15148ae4d398a9a15442a491568a7314e469c4d3d9662135c5a94d3ba4de155c8b04d398a9215448af4ceb8b5a33aa699c71313b134be4ea89d90b3a275a692cb8916422c2c0418b549a472b2c56180831589347e58f80151611266e635899b1ab5346e87e8157200131563068c551cd934369f8809d00f2105264dc89b1346326a2efc5df07e6572a5ddcbbb20ed089611286269a13207c54882151a012a46548903c91771c4c45d4d019f9a057c88d4cfda1f6055c7ff48bb8e2a22ea677ccef1f6e055c865492b99fa24ac10682111edd24ae4958f7499fb055c67e820d042240ba67ed033041e435a677c15f02a63e72669c60919a354749c9476f8ede1c4c38a8dda8edf1dbc6ec4cad80060f4c1e58e3498b3174c2e587490c412f961c5839124b129361d183ea9177356c6748c6b1a56384c1548f3a885f17dc526400f8062003c45d848b085e123438bc5d30b960efa22fcf550ab23aca007c42f0ba6172c246848b001e2d945f2400f885e314c38b86a9088e3164ab9845f09ee01147788f11001e39f262cc42f0ba6172c246848b17cb06845f2862698a71b04ba64b658a4655ca217cb65085e12342458c5298ab087c2094c539176416a624c03d0086105a5f9c71111950b265fb82c903d62a8a5b2cb650d2e1d2c195842e96cb00c4217848d09162d945f2d05b0e2223225b2c42f091a122c127824d11952a262e785d70c4d16e612a85b8949b0fcc31349839dbe17a47c4885c885f1a5c1748475006210bc36d89a5149a182c730874b28725974b1b84ff08ae116c1828e07130618a4313859b27f2179c1288a8916222c945a489cd075a402a544cbe518a62ca45b38d4b16c9260e5a98cef05d2260c5444be59bf22c8c5958a8d8bd23d2a544cb7518a62db45988e2d16f9293621784598c163f8a217c629149a116421787530b361c445358d6717ca32cc6e296e1256d29363148459085e1d4c174859b0e22293407a8cd10892325a22cc4590c511dce108877288b300c45a9842f0b3600c427e84751a1a2a2407a8af0885f1d4c2178d0100622d4a217c62919ea00c4246869709161af42178459076e2fccaf844598d8216bc2fb81950062189c62a95b32e5203441a78c59068510be1748cf519a610bc52b885510c6216c3f884750d2e00c43a986bd0d8217dc27384590e2219bc73684f7085a0edcaf88ca31d420b4c25f8c49068613fcaaf933f06ae111407a863503021bfa52bc4e727423b7c55b442f99ea1af422c86c119a617dc73687530d2e0654018848d14ae4784a9f862719fa0d5c1a7842f194632b42608711143227bc49d8a8c99a7334c07a803115e12a267a08a55152a3424451929908522a22526ca4d08922a32686ca8f01ea3352684ca55152a352c5314d018e222d2a0d5d29303552a5e38888ba94af1c444474a2393f2288c52b8df1152d33f62eb95b3267e13dc1a182d32be133e62f48ab699eb00c41814cf380465a0a678c5e916fd116634b952b08b24f02280c5ed0a0133be6998d4699d70a448f04ce38bd22f1a1dac3b507dd314e59c8b43166a2be46298b3e876b0ed4af44ce180e60c345624cdfa1ee055c7fd45df8b9a177c1f64cd995d2359a1e1c3c3216d26ee4dd84f699a700c44ed450b95f2142c58547d593b227744e38015138904063ea964102022d12000c0c3000127de2728db88d4327dc350481d8daa587a3ccc1251039171e2e3879880e70c1c039424b8c1e092a653c5111d21220e0e38ec0815b078405642d781d60b5a3cec79d194d03160628882928b15d44a24ccf8c1a45b2665c4871be5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2584b18474787be14bc530955f1e061d1a7a4c7131e911d1e0a683031756330473786b31cda1d1c27c897894c314bc0a683df14c221927a4cb6f16422ccc3af8abe9d3b3a741a24bbf95522afc553801515750f7e5df8f4907be5974b5743df87be3d241948bbf1e3a027a7a4c3df177e3d241968f1d27713db609f8b6a9ebf37941814f4987be0c0c5df83430e0637921efcbbf029a0f7c7988f298db60d045ef831b0e065abc79b809f27da191c4288f7f17550f7e36d8345067a4ce49dc94fd06361c0c18e802303660f7c2fc8f7f1c6b191ca6d43dfa67253f4011819901a23cdc9dc955f27e22eac27b95391e520f7c71a4f339e6e1294b718db49e630344b504f2b829a13dc5ef4f1daaa257725dfc52f177e3c4673693b8977f14bc5df8e9d9e060c0a5dfc52f1e0614bc0a68bbf17bd3a2674e81531d113c1627b89a7808a269a08ac111022a009c073941e9d832ecc6314cc19d82330202cc4f900b22eac4bc4f0196662cbc586801515ed3be66318d25061a0c2c57a4ef788de1a941934e4b922e14ba716ce4b1c5936feaad82409af7057c8a24ccd86522e52400c39710021202633c21118c113d637386e91cfe13d2004c0b7103e002452f4c6198ce31845b94bbb91fa015c666499b9336040a004cbbb00120a04680499b94b61c4c38a899a9907320c0da4ccd8aa6040a5facccd1b7e35ec5fa4ebd9fbe055c8734e7ba1ce05648f54cbb8c1e419c31346f18de21bb4a898e7a983b18a431383a10c120dfa51acebd146a426413e91b297bb2f746774bcd979a32ea2d4cc1d0ab215048a244c989922a446d9855907f216a277ac6b114b13b8e34b954708dd3b364f78c0b05ee3392608c26f182134ae47e85530ab232ea694cd2b1a521c5468c4769a32647740ff8ffe8b0f161c45d8ce514b61da2484c5d1121131ae5d58c0b2c36475a634c60d06c2189a633cc6b18d2319a635c7130e2a31aa634c71118d13b1e018884e929b25348a4951a97bb151429e8cba8f4725345ee87a29d6b034c75a4ec182ca05647c84c1b82b2306a75eca3504f209dc8414eb5995e56f22c8c5912e913a9e0b38fe88b0f161c0818768932b265461790949d433f740b391ee8ee7072c3b94e91824604948964e8fa3de43a40ae8fe49c9708347254e8b84ee4222743c6a51d7d3a0636f96349cff20cc65185de976b084493a49858bb6173a218cbb5130903be218826301dd38d68f7971b1c6939ee321864908d925e67f9815721e5056ead6815b02ce3e42004cce7024e2eec54880091a011cce57489790e65382e0ad90c28803382c200416182c6058484f4c7798ee333273cd03d223641dc8968bdd2245382e1fb83fd20bd1ad635a9616979b057c0a98f98976b057c0a98f8c9757382c5e68ce88437086c8e94ba5974a2eac5da8083174508be0ac90f88283050417882f7045d39de246848b0f2939ce01b8035204939be87881571fe1335e09181272269161e5b98cd718f20054643457b8af6489c8da85872465392e10890429c8f25842374e45a1de055c7f74e3da36e486410a90529c7744bc0af8fe68e670e5c3994481872e120271ac2192c963062719c26f230938c691b8451214138b68d090469c3b43d40ab8ff4995f034c6574e179f9e055c86d4e1381ea5642658c6871ba92646346899098ef32c4642808318ed38462a4855102ce3eca673d15d02be40623afc2f103d602342f9875e99cb339c388871319c9353e67282fd176933a617a8d4e99cf33a438a8ce69827059491b4a07940e0bec17a8c12975b0bb474c463d975a18f2705cbcd2d76322a5e6c2f705da0bec5e646778cee37de77b82fb176d114e82d833c8897112c229909c9af737dc3918d7a9beb027cada965b00c2017c31486090b6137ce6f981632bc137ce85f815b22593436686912d02be3f92686c163272d16ae2d5872c950b219416a881e931718349f888a71a1918ee344898a8c6b1a447014633861a079c1d786d50c6618d431d9287150918ce1d786d51e1e064440786331d692eb617d82fd175937ae302830d04a64d64b494cc38be23ad21f7c5f707dd2fc6129885d10b62154413879b10c64c24719827714f5262e3458dea8cef33a417b8c0e8c7b330c17b8bf08c73079c31c84c68c5b07acae4877b10124ac44c541ef875a07bc17886128b870bb412a86770b85184e316863c8b571bf467743758c260dd42d596069bd719fc685463d8c7618cc31e85c3094d23e6b7489f68cd30d7c47c87f50cd137a6ad4885492d31e5482d89689b5f0bd42748dae925b135496981a31259379e9159229089e426a6eac2ed0355260e2b789829ba70bec17a8c84999f245c7528cce8fb71354286c42b0d0614341b68f0f0fb6203c41386af12b5373621585029b8b0ebc98392d2854b517c1524dc384aa19ac2e1c6d70b852e6e2158b9a9b771abc35891f89b47109c9eb4b939726368a6dcd5572ca936d604f92cb27da0f7c2fb807907d136ce5d4915298bf1c3c62f4daf9b363caa24dd51d093536a666986268e5f1cbc64d49a7934e3aca428d4a91d4506ae18581ab10a1369e75b815f1c7507de0fb91f08e5b1cb40ab81531f55368e7d38157217d367e80b815f22b50d6e1ad816502c23eda6cecfbd079e46025eec0bb17b931263068c492d525c343154d998ca61b126bec6490ca2) (ReplayFast.packedGroup 6 0x161c52d861d1de902de0048059095a0c0c67984b50dba0cac19a824d0492161c93286090c86192ca0f4009801207ec798800903f6016405b828b2d5e027c37586f31e52213c69287111a811bae1db8bb489f3019403382c2856f5834375428bacba002414580b7056e01621efcad715b21c3c56a42b786820c0c2fa8f030a6210b45448a6109790a36586830b158d0a2e0fd82b7056a02dc004805906520c6c146828b17be12ac25489090c520f7c030886f175655ac24dc93d2b7d0f7e04f97291fa639b4a8e846f0a6102de0048059095a12d401486292b2617dca6c83e8801307ec05b965d2d5e5a8402c852307be13e4b50965d0a4a148c2568cf32e02468c627935d28b256fc7088008816f02dc0fd849b265a5a841988337019a2a24484862912261e8c437c94529b91e8e5d58d631c2e319c669449b816e07ec02c86dd10ca265c4c68859095612a419483030e5a1ba437380e9017e23f4484862900ae3c0c4a2853109362eeca4a8bcc8937111c0f182b71e8655ac0da8bcd10de10c40df8bd08437126c27c40b783f601642568cf3016e0cdcb5080cd189e59bc489927b1d9a08fc2ab821b18d5155e5b9968918be2dda11fcea7243102de02c84ad03f6313c1a0830319e649ec40f802909fe17d465286291bca015ca6c87a32b7e49f405b8a5f1c22339c5488557006a084496b9715229a07140938393047d329602c81fb095a313c290849b2b7e38440988ce6989f0cc46664bb586062906277960d1f7524de097811490371abc35991fe83f72904996933900b207ec36e860b1036034479993b8903701640fd881b14824cb449b860b1212379462c8c9909f924de5da893706792ed6196966f1756313a520c1fb068a24de3058f5e903724dc02c81fb0a4600a4292881b265a0df499c8cf32cba3294ab39392926f01640fd85230a4a206ca9e82af267212b425a86dd065a29049ae893726720cb45208cf326ba06ec30585872a723b0240dc34519e6016425684b503f61b743058343063a0c0c2c3c5f5002636e2102c2051b6507ee0fd80591036161c06887df2abe2ed42e784a9277253f40128cde92eb1b744f889752aa9337e2fb833d1cda015c60e8ef70a61195e17d8ce88b9f25ec2e79543097a027c79b8656976b2a245da830309de4ee25dacf112a85161e0fd932d2672161c5da42059d7a23ac66f4171826208146b88db302e2072c0e2917882e305c4038806d1f3136ce87c81571ff935c681a81571ef12ed640d81fb060633045d58e45176a0334aaf8e6f11d71acc4754bb59756385c72280c91982072c6698d71006a0494737839724ea2ed41058d63064e09d435992f29ae32eac6238f1512f1334e7b981572061313ea9c8978981717dcb114bc1a9c6557a10dcc0b0a9a086a40dc81b00b212b45d4d66f0edf53d43b780f519c9206e0fd932d2672161c181437b9b662ea40b38fae83f73a740fd42998e2a2e2a0fdc059053212b40fd8d0d068a0ba427f83030bea37946b880570f4634e45b98dc11f420dec5748c4f0d5606aa3d1d35519a507ee14c8343068a0164922802710360b5c03a84ad096a1b7448483030bea004c4a280571346564c02f81fa85332f044c68b930396016443284ab132e0d0c1a28531085a111c36e8909017e23f431483030bea1b9c4a28057064e0a647a188e92e9210c45e88bcd29c602c43d185592b7d2f462a9873297830d1402c8531085a2a2425e83030bea29862778df4924b52c47234153924a072c0e2815321991dd65618af515b606ac585475f970e1c445c445878bea0f9e314950f0b610896181834483f707ec68a95550a6101660a6822500b20cec19a8859044a0164197833506760f9cac38f2a87cf08940698059066a0cec0a6852f25963cdc04f8023003200845ef83e71e561b647bf86470fdd08e60db823888af3db458e4059844a053412785870e8e115c19c87df2abe01642fb845d2b9e20cc3af852d108e4d74381475f9ede13da22ec52b2aa214ba22bc14d044a161c3a3824910b22e4c4cb872d06061b642fa84572cba4d74aa892c50a5610c4381827715ea2bdc57f8aa70ebe2c0222bc587029a08945c98859060629845e689970db209242fa8ec910ca1b9c3a3872d08b214bc296845d08b6115c3ba852925da3d0c1dd89f08eeb17d436c877514b63b1c1d98f4894c305343598b730aa623f23a3c333065621622c3c459044a093c0a692cb013e17dc3a38a6106721f7c2c386d91c6a39922c3c33904922eac2c386db0c9a266c78c4587849e4b2c01193cd013e17dc12494db09ee15d43c7884d2a72161a530c24f013e17dc9f892cb08b20cfc18186d929b6193c7a3874b0a5e3b1c3ce94788e8f093c79b845906660cac5ef87471b6a1b6427b47478c8e39947824703922e0ecc7528c5489f304c45e643df97822f42112c22507be053422c870310b2219419487471e3a379427c4747844a2984381d3392d4204d4721874688b3182c306852e844b11641ef8703060617d44b8852b0a5e55443058225065a035a381c45907be0d1419e80590e8e1c0c7f146798cf22cba68ac327036a1a9415047478c522a24066805f00c214bc2968d1513e1116622c874707be182c7af8058840b437c0ab8fd680b308140a6805888b311643a34f7185ee0bb45e54f6f8bf21bb4321864908de)) (q (ReplayFast.packedGroup 6 0x11dc2b5447d9dd606f476744778c9e191c23e847700060d5c32d85cb047e077c4cb84ad1cfe148e01884fa88fb000c1ab864f0ba6172c323847d0ab6148a23ec5870bba11f432e82e50c8e193c363832905cd161e2e985cb0953558c313447d8c8e11f4327855b0d8e12a423b93770aaf2144a5481591d051526aa4809e88fb11f423b800306ae193c2e985cb0c8e15b4291c491091e2f8c75584c980d2189a254c47d12a207ea23ec477132e11dc4a881de88ef157c323864f0f561b1a22ec5db0cb658cc2038e9302ae38e2218c2f10c59103e5b98ae9121d10260698caf013d08e65a0823915f104a60ef822302e1047608e8e9f023e397a08ec11d0252399a1ced1bf214a09f48fc407f8c1617dc1bc92f500fd0de6204860d043e189a187c61d2b890b6e6a08b8a854b211c16d4239961e00545a2421b848a08e2102c7c70c5107e669487110e26349a070d01902ae441a06fc0b301be19742ee800903f20b942e985cb2ac615d44d1805f00c203820fdc00306ae2f8cac941f980120c0406f864f0ba60024a1881c682e325ec4d340df840a05c406f80b3001218dc9d581f90c963dfc0fd41f9a7561b7c9a982e50bb207e479b8caf29fa5af2102c171060200220fdd3b9013e56d4b5e419985ee2bc20b8c0090dbe02cc0e3831701be4e7c0aa860b0bee56c43134155a772027cada96f281bf02ccac99563134617dc030805f07cd02ce059865d01be00242ee82e505ce0c5c0fd40ef81de09e413b8f8120d2055483740ef854a09f47e5911902aa435a03fc5e5081e01fa059c0ef01be002436f9439062e194c34e93a92642098417385d103f202cc102932d26720ce419b93dd033205c2102c00901de037c99083172872597434d826103764ea434e893908621cb410d8335172609dc5838b010e2a2c22059c0b31d9225c2077c39d0012037c102830f08ba002406f93eb26724eac996833308ee03bc0e38bc11cca3c0c3258ee70a5e0b9499783790b62372a23bc12f12124efc087439d840a037c004839d08bb0b843258e65038d0e76187853106663c0c298830f066639b410284fd17510c3e10280df10b10b6e29693250a610a968398f8302aa41aa145c28b0d0a1a2c5c4428b960e19fc585423fa90a387c0b28ea284230a9414f41b38e265c120a0d69b24c9037e0d981410cba177400482df0602084406f864f095a000c1ab94391c9508460ef932d26720ce4b7195391f1e3bea0efd47703bd06ce004814100060d5c0d98317095a14bc48b82108367002416a81410ba6172c5ca932d26720cccb718622828300240d98141047e4cb425693110dbe0844145852f06ca245a11fc1b3001212b411f8210828306cc0a08009095a55f4988879f0dbe116410885f72aae00b4131823f05be178c1a08d83051614bc48b89f1073a0d92145c5f726ba5544381845c847f1b7c18b82db2aaa14ba108c4ad0c2a037a0d9c2112672050400482c52cde08fca2a828b049e09246c1833b0fbe557c0bd8299023206cc5d495512a725c0c23b909f146a38f406d830e88ef27bc254847d1aee11da254c2fb0e2a353a23bcd0501ea31fa145c23f04220504145800887c70bec17e8aa485330a6ca2b81b485174ce419e8135058624249cd423f828259bc00483170edd08465ca814182820ce499c932d00120b54102935d2725081600481fb8602071ea7a875f0e260a620a0c00906020504022950b05aa0b6436f845d2aaa2ee40e383350492558468688eb19ce3da4249845b088e1324adf414180120b54180950b1772071c12495610282148c2498a8e838f0d0c31481c729ea34e409c956a838f18a40f1965d26ba13e49c941ad8f9210820a0c81f00120c046ab813118c208541088a5f066a53d4672854d0ab234040cb8be682632a440b18c6c816f016435991f280f3187430f955680b31ac435791ec8013016403c800901aa1f7c05b813127e20ce419d833326724cb412495b51e6e3d5c5d581410c161e3c64c4141a596008c0cc95b50bee0edc7ab8f370dba173c1f18c5912ea3ad429886090c3a3a1c0dc884f146a266c45d89551a3904c60048079067202dc06a955f066601640a095870a462eac0988e6e82830024124807906760ce405b8cc101aa557c3ef8333035a3994321864b053e071c0a08204838f39bc6b186b314b506b6004824900f20cec19c80b719820354aaf8333175639bc6b186b30ebe155a05bc0092ac6254403c800901aa1f7c19c8cf301aa557c19d8333267209246c1966f17560664750823f016e59749ae81bb2a7230bc8c38e3d182102de2ab8ce51c661524b8d4079835a01e402c8009016e2f7c36e95b509de17dc5d588511d6a182c3b741ad8012016403c9563016f21642568b9480f3002402c8303016e558c6ff95b500f2290205bc00900b202dc195872d066a2e4c12481ad0a464d74b2e8493258a2f3421886b304ee2dcc68184771a1506b60048249065602dc396833517260ba427f81c7035a296c35582a90ee9071e02c86dd00120c0c05b88650dd2265c1248ec9049a1b9c27784a906560cd45c988fd017223ac5e684932ade111c352845b11d23a1c43f89f32b7e18242ac964d129a071c49140b780b2002418186dd096a12b467980b70492182c2c340b78012016425683351a1a0cac40f8cf3096a0c0c36e80b70492) (ReplayFast.packedGroup 6 0x1c2ba864f0cba172c2bc82c3065e015c1084153895a13ea017c153005d06fe1af8b7a805f20cc2b584fb095a00ba0a9c5d30b9612a4017c5dd0cba07ecb9b4007800e000c1ab8be3037e00f40a9879d009e006401781df172e223c4448887083632b47aa419385e62592003c00702a615840df8051009e05ea0a9c1bf0326010c01f8007005e000c1ab888d06ba09ac2ae8be302a509ae0df8051009e05ec00341df890e077a0dfc26b000e193c32381bf2e6e03dc362426b8c9e191c36380070c9e191c36185ad0c49077e2e5946300060d5c5f18007005e174c2af9165194209aa0e1c5612abd06f62218002802f000c50d8a1306be283a003c1df296a070c00381bd005e1de2003c1df038606f4017837f296a001c001835717c6530c1ac845f0aa230c4756400786fe077c327864703861b140f0859b037a172c3768007005e000c1ab85db0bba19742ba94b507e2512c1f680171cee530c099884d1c12286c50e8a211426285450c8a0b0ce61b4421380572ac627ec1728a9b098e2834163838887e30dfc32381bd0b9655621c4cea30ab23c821bfc1df0c9e191c0e186c5000e0e9c248905a86b3000c659964f192d077e2e585d30c4606f4aae8006837b077c0038c07037909ae2ed865b096e101c20f8f66837b077c13585cb28c65cdc01781bd2b6a117c7a08cad148d09ae0039737091e0dfa0a9c1530005003e243800e83bf077c32786470d8a001c1d383592e6e000c1ab85db0b96558c1f683890062000c1ab85db0b96558c1354389800e0dfe01780030922054c82d4359ae6e00c42ee865d03f70c0c19582e683bf314c00341c3800e06fe36093ce800f001cb9a40fd838603f44b141a5838206fc77940d98e222882052c0a528dd02267b5854b1ec9001e003800306ae02245f18547005e06f2044c00703be00c4044950b0a7d0226018802f03f600bc44781bd2a1613dc4198089034a353406c41fb865229aca8587c081b303641ac41df800e1aa42ee865d2e6e00c419a82e528f235340ef41bd8006595c53541539122222c1af8886800f193c32380070d8d047674b81bd1d3501d600183570bb6172c1f68e291d86293c507818d13c9001e497853503f6172c03a8e150ada15ac003817102a6000c1ab85db07da048c01785750aee13ec28a84ad2a0629441c494890d52001c0b880030d9204740de8ed3293e3a120fdc1fb125d0d6601786a900061f8c79241fb83c65cdc16080d30b96174c494972883bf000c7518f25293e3a32003c171005e1aa40038002838700ec01a8e5082e3000c1c883931ea5048e09194be82a700bc3548003123a001e7578ead000e387a08ec02f0d52000c7118eef000e3baa052d483000500be052811d026e00bc768973682433d9c7aa85431d650476052802f0c9e196c2ba8577023a0484007848b047e155c111847306fe4fc43ce4121823a029401785d3194204846d3816b22ca0682090c11d014a00bc2e9916502a6068208ec0a5005e172c08e800f047e155c70a950b03f50476017864f0ba6047411f81df0242265a0a9c5750aee552c65093d102d6396475b8f590386156459d40cb81961e72090c4ad18e6235a08ec02f00060d5c2e985cb0c4e0474a318be32b2605c208ec64f0ba656d476d852b0a6212b4383832b0aad029632786470d8e029408e8061009e1894497411d805e193c32396a10d8d0296052811d03f6077a08ec11d005e000c1ab85db0b960fb45f0411d814a0474017864f0cb615d42bb822308da0484a81892e8243196c327822308da14fc00183570ba6176c6c6841106ba4f446f189891b5a365c1ac81a5038603647298e591ca238fc3ac8e54823b04740ef81fb005e00c40b8411d805e000c1ab864f0ba6196c2e58647014a12b4a8586ed095213d2052c55700eb191c32793770d8d00be017847700060d5c2ed865b0b9615d42bb8075096e0fc40ef811d090e552ca318ca1080e1174a9e8e391ece3d547a682af1cae030c052411d80ea11dc2b1407588ee00bc03a85611b4e193c2e98b590342121c6508227091e124438b40898bb615e42bb8147028901d62e7803100060d5c01785db0b960fb4323864f0d8e1b0c32d84fb2c6601d40c98ccb2552189203ac4770ba645940d0800306ae00bc2ed85cb07da191c32786c70d8617742ba8577055e540c208835d2a7a0cec364833105720cdc119863d1c521b3c78b402f805e01d423b856880eb176c32d8477005e12dc2ba857700ea121caa5848f0922000c1ab864f0b96191c068946317c62e5c75580cb080e00840348e571eaa3d9c7a695ab011202961c880a51cf900be03a848f092211dc32785d30cb6172c323802f023a1d843cf84c8823b564c017c5d30b96188403a864f0ba6191c24784910b9600bc01f84c8805f01d42b0864702421b0423b84870aea15dcaa5864f0ba62d640d0865d0cb6586429a8ca127a2148c00194a107220f1c2478491005e51f408e88b1217a01a4a4481531d11148e0e18ca71cb1048632e86470cb611dc32796190a4501d6090807500060d5c2a4862d01a22e5a316c54908ee159a2a4c64f0242177432e86470b9e53fc363833109d6053419b82de824311dc29a86a90c9e196c32386c30d8e078c2e780d1026a15247e9846905720cdc9db835d0c7a5ca47928e8d1cd60e1c07181208b9f))) (q (q (ReplayFast.packedGroup 6 0x1c3c11f4269970e2bbc55d8b2f16a237c45bd423197125c145c48b8715de2aec5af8b411bd24d7a05bc81b1b76493a02cc059016e48e208ec56b023a145427d411d823a08c42b584fb0a2e2d4c5c58b4316622df455e8b1f0756180c47c4231823a15ac27d8517095a09841358231025304a45c5411d898215ac27d84ad0a2e12ac13484ff17560c0c1b5859b06ae04740b7cadf01ea2c9208ec0030b4a166c33881950bde047416386e50c06217442a816f03ca0c3c1a08345060a0ae42e2436b8c5256d442c435d8b8a2e7c3028ad286b32abc5658afb0e562c421abcdf7024109a62b584fb0a2e12b4260826904c31e0c15c8313277a1b2c1308d9484d309ac1348357164a2bdc56f8b2316662cb45558b2b164e2fc452b435785fa0bec5d3426984d608c42b584ff07c60b1c2f786710dca09a442e8855197e218c45e818101ea0d5a0b7c3ab0bde1b4437195ed02dd0d5e5578acb104a2d32163cb35167a2ab43918ae084d716946d895410c52192c19a95b50e8e0b82118c24903e6183c18a86290462098464842698bde2d5455f8b7f168a295c046835f07561ee2133c2f51791096657780f516a108fe57880f516a5088e90a83fd209d07ee5798b8905522c2a0efc67f0d1229f20decb1d06122c1a0d2cab10a262ab20d0c67f0d122d7a0bac3c3097d05c66bd90008257192c822412996862d8456b8b0920262e0a090cb3302422d52091c35f02f904865bf84491715047643588670baa209c39080fd10762d6c5bc895b167903f65a68edf16a503a600186bf01d1029e06680a68113130c044408587a20212065c699174102be33a8268814f010405740898ce6128a042c0c3083901d66478bde808f13746374017818e312a009c5eb04b1001e33982668007005c0018013008d000e9e78013014e01d40448017010a38e47b0800308823dac00386af2b2102260098017010a38e400180fd002e3d840018441023a0224003864f0cb6359c5238bb101be2212009c01300eb005c001835717c5004e00b8013002e032c04480070c9e174c03a840712f65014a7f81a1037a32b43878d6e8197032c9e740fd879e3d52065c01700060d5c0ba8be30a6a005c0018f610726021471c8f55079e030c21187e90fce1f3439c8839010a005c71c8f610c8e4994044800308ba11040938165002e191c003857524ca14d42bb8d6b1ad235b46b786670bd21b9442e882701960daca81858918a20682065c0171ec202240018f4d068e1f3c22382af0ec5022600b800306ae2f8c04440a7800e4d540d2408981fa029c04480070aea103c09184df09ae05c40944089814e022407e800726aa069475d8f5d00060f2c2a78cd8814f005c044800306ae077c5f180fd000e15d400b9355034a3dac20781211eaa000c0fd812b014e0d7c20d83cf14ba032c71c41fb81fa001c2ba801726aa06947b5840f03f604ac09041fb800e000c529835f152504ae07e812a83bf02240ef80fd000e15d400b9355034a3dac2078171025604820efc017011203f40039355034a3dac00183570c9e196c32a86471b9e247c76a41a5800e5d1a0b8c57514dd04ae00380de8253001c53841238246136c053800714a5022600b80fd000e15d40448547081d0226094801701fa26d475d80890b2904a600b800306ae2f8c00b80fd0a8e04a40ef8c6e825303f400380170a8e33640b885750aee3acc7b08f55123a04ac0ef81292a060e849a184472786537477881a50e6504a600b800301fa2ba47598f6102563d341e78e390c9e196c0948dad08fe11bc3fe82230fa61d0c749952329ae0fd49e88e56825303f457480171d663d840958f4d123a15d46e3876306da04a4490842083bf005c00940fda79e03f40bac0070ba6172ca4986268247001c2ba949881fb005c2b64075a766361c54e84e51bad005e003801700aa316200bc0170b96191c37697370672048a00bc1232e6e01d400b80070c9e174c19d94b50e0a0ce4a618ce501f9048eb9b8075002e174c2e58621000e524c29f95be823b001cba140fda96a530c7d040a585ce0c0a03ad3cf2e6e005c00393c3265a5cdc00385cb0c8e01d43769493002e51e4a8585570b2901d6b9b80072926005c06f833928f2165200bc0170b96174c003973729261882017c70f1a85005e2e58647005e005c03a86ec802f00bc05284ed09e2005c2e586470dda0c040a640178b96191c37689972e6e0c041958017000e15d44df89c713aa34bc25040a589e20216ada9736805f174c017864f0aba1c140d0800700ea5cdca5a833306761f04a61894080eb0ce4b9b402f810a0294017856b1066001c2ee865d047e5cdc27d8519095a14540d082e5296a01d400b8a430492530c6a5870f279238ac52a4085814a20cc2b581530cba02942b588330c9e196c32a85cb0c8e0214b9b84fb0a2e015c75c40a5805e14d40ef82230aae048c0b880070aea15e4b9b93cd279e1d240f083a101fa05d4a6180a5002e288450f891d078e1c3c08e81b7034105d6003874900ca07843b280d30af24f342e985cb1fa603f49f8965b078e047448e8ead017a390208ec1fb023a05d43b387d7084611f20fdc04b1b561fb42118eac83bf161c01785dd0cba155c17285d30b9615e4b9b93cd03f61884003874900ca077a0fdc007109a530c5068a131416020c50f41df83c2) (ReplayFast.packedGroup 6 0x2a4a2c3c06309da13c42c385cf0ba603d464a45d389da4bfc57345cf80c6161c27885cf01ea2b7a2e7c077075a0c04732864b25ce16e407a85cb8be61b4c5758ac10ade27dc30281e7256516e607a8aa48b0f018c2788b2500c613b42788ae3155e023417b85868b1313fc2b54587955e2b8c1808b4d1cca56240c6864b03364d4c7de45798ae2180439b457780622d42225cde7089638c22bad4c71631155e58f8b872da62d4a2a8c0290781153e0e58999056108c63878230835306a45b7454b95f62d1c5a79013159515266628344881304fc58f400380061022187c003061d01e600180788a8f000c38142a580060a9203fc00300fd150e001962a8a7f000c7404523800636d2289c0031b0113d60018c5489bb000c2ef44db800659d226bc003196d13260018ca2898f000ca7444ab800656c210fc003043d12a600191548947000caf844a180061fba23fc0032c7911f6001954c88ef000c64c44738006555222ac00327a910e600193fa886b000c9fc44238006256204cc0030131107600192ec87a3000c78d43898006179214fc0030cc109ae3878b1c847f1c3c597411d88561c3c5a097050321043612d83131aa21a941a1829d053e042c4794063823a043403184eb13a1018e08689db04d615ac28e851f021a047427584c100c608fc4e789cb18ca5a7c211423f84d615ac28f84ff021a4b0cb2e89cd139626bc409935b138e270c4e087eb2669018e2b5851f09fe1b54275831700c64d746b99257047e27044e68429255e166c4df85f103ce1ddc4d78f4b101e0be440e8a1c84d704344ed810d05a209ac086811d098215ac1c4842913ba17dcb5b8de107a2146ca64841d03221a1c4eb441d947a27fc52e8ce314210f460ca84eb07850e262608a75147e5adc5368a010bd20c2c1c4426b821a276c086826b05a310744ee426b823a13ac2fb96b71bc209ac189843884d7043408e96b7138217dc6f089cd085215ac27f84c104d6146c4ee89c50c0a1a2c168426b8dbe13ac13542d18daa0e0c0c882d10dfd0f0e00185f70a660eccaaa860d1cda31546578961182d0b464348a111c062972135c0030bee14cc381860d195e39b2086c2d104d6043408e84eb16da0f0c1e8965d09d60ffeb688b6a87a30f0c2b5851d09d61304961965d15fe374c58a8b572a5a2b3a1e1c4eb16910b46135810d023a15ac28e851f09fe13ac18b935d16ae2d2459c8b69084e0db42ff925716d611e4957859b0ff509ae08684c10ad613fc28f851d04d62d0c5a98b611e26203c4068813104e1fe49ad82d12cba2c22168c3c317061a6c308935d12fe50c41828ad7163e07b416843c386da389c22a8ad725862e1a135c10d2cba000c086856b0a3a147c27f86db023a13ac26083d1029a0f0c66484350c165adc7f183ff0cae10247a585f104d62aea1ffcb0f05ea0ffa21ac42b0daa2cd45a88b1115f60ebc78786650d060bd409f82570c264a921e1d2c30cae0f0c1ff8cf91e950ffe59b8b0f15f254b456443c396222bec1e18aca87a315ac28e851f09fe13ac18b8d7326ba495c11f92af2872166c33e885707c60f442d983ff135e3d2c40785f1104e2a9c551804d15710ffe57c825315c10f4636a8b4715f62d3c5658dcd15c50c965728aed15b6389c56040639ae6096c190869f2e320c949cf935d12ce084403181b4847f0c5c99083d107fd043608e84eb021a2db40868435047e04742758903098215ac28d84731686203cb5b83af15ae2af4b3b8b7c88e72d4cb248b4288730ae43c18d732e921b2a086c10d086a08fc08e84eb09821c3c2b584ff0a362d445b58b410cde26bc393885f2df22aea086c11d047e10d42758903098215ac3d384ff021a17dcb5b8de108722b9c58a8acf19622da221cc657087211bc09f92bd0c822b242dc8ac088df2c3c5468b1888732cd45888b4d13062b2a086c0030ad613fc3d384eb09821b7c2fb96b71bc20afc21c82b91af20c4c13086cb0686043403c95ba887319c43f2846f15fe2d245738ab316ce2b3c5b4868b031a24ec0d18deb087245a2237c3e30ce211bc2148a5710aa20247898af915c22b2459f868b1bd511be59a8aaf15f62b2c30185f10c6510d65c5811d09d62dbc11f856b0a3613fc21a844909822d545a28f1308bf1c9c42f96f9157d1176706804d1a4110d608e823f09d615ac3d38b6f09fe2d545798b4505f633c47a5423f823a10d42b5845d047e13ac29984ff0352081e73696b704761c3c5a88abb15aa0bf49d085f103ce1e9442e8cbf02ae081a22ecb8b09d62dbc275856b0a6613fc5c48b6316aa39b4b5b823b157e19dc56c93a10be2079c3d2885d027a32fcb08826a889319943378dd8886b000c08e84eb0ad614cc2fb81951cda18346f08caf0e05108e4e889d90a1a275a20ec70f13b10de6001860d0ba2178c1bc440f8ba2176431043ff862e4d7430c81f30437086c1ff437f86fe2b220f7c13f03dd0ff617a82fd17950fc61868afc83330f8c0cc8abc8783009401583c108690de61bc841287a346ecb7991a28797039495d942b0221047608e856b0a3213ea1e1c257060e48321c9c1ed03ce2aa21bfcad515a62b3c2868acc823b04741bf89da8713284c5e38a0086ff27344e489d5138637c44df436b86060d02135c4791799047608e826a86af1c3c5978b5108922dea135c2690e8a)) (q (ReplayFast.packedGroup 6 0x11e4165428b94ce291c536957714d221242b78508821b00c4108810d05160c0403b8ec50da60ff45158a671426291c536842514d210ac2878e03101a59bc2608f38884b0c0496f43fd9d8a01dc180803107fa28dc5168a2714664b6c96f8a2e87fb1d0403b86d31d8a00c4108810d07fa29f450f8a531526109c129856f0f9620642e743fd8e8201dc3698ec5060200c4108810d07fa28545248a7904a64b7c2b780310422043453b84cb0852400c3e5880d10323ce441d9687083d0ff64e180771d8a094c34a84c1139211e421386d31e5e27521f0c5710d1a368c4ad436b834618e21abc3571466020c536435785a2020c505966d13c50b46509966d13d10a2e0188c64842324e428341df8916003c24684528343066c011809c821b077c5408683153d025e088809703de035e242848920b5025e0f78909022212142ad81a105a21a940d286e109820a2c06b84eb1fc6182404b86e106d60c142a5870f16d62d445a08ad5163a14442c740d7951213ec21684bf24fa0d5c544842d097e564c18180d71aa20d1204bc25b062604346b9931904224c4493e80e5012e00b21abc71902190a2e54484850ab639b4b4792ef09f60a2c46042d1a6ce09240d886290fb207ba145c5972b164e4c02f9296840f0ffc5a441a183de0444244848520b62a24315855b034a0a2c275842d097e068410394950a910686244848520b618ac2cd8359177e1f5417e81a085170a2c37084c109f65adc7368fe30c120b445b58b8916a22d04b828dbc85a3166c38786650da22c2c1688b5515b22e14214850315e5081e193820685a319946898a8b1bf6316c02688230e425be45fc4269921208ca088c11d02224f6c118c55b03dd06c61248057063206c42e441bf8c1a10520d0c6e106ae0482088c1a5022213ac16886e10e8a1c3c134411183de06945ea8bdb023a1b8427d96b70222068412d83131ae60a6409c85731346324a0d0c1a505a205340f7855b0dc213ec0d28bdb037e229c11b96b7098233bc1f08e630462195c0d0870f07be2dac74c8b1c87c31b8427d83e103de156c0d28bdb037e229c088811d0982354411b96b70bee2f6c32b8f372596008c1fe86091fc60e24326832b1e590ff65ea81b52b3a0c14118870f16d62c749b78b5e84632d145b18b89170a14345b7411197b604cc08895090ae506feb5b9597016104760f781a5037e04742128bd507fa156c23886df0dc2130427d86f7046110962ad84710dbe1092224c6292a020d12212c4490ab61b8426084fb13ba1bdc11b845f084915ce2b9849907e60e9c9a04359862a081ea4a8342823b06940f7855b037e04745ea8d250c164bac3858cd10656182c36d814d18ca000c42c411d834a04743878b50823b06941ac81bf0dea18ec37084c109f61f5466483ff023a143c1034359837e1b84b5b84fa837f07bc2ad835908e206fc5aa81bf03de156c1ac84710f1106fe38781a509d62d4459781a503de06fc4ec82fd157506fe33785ef09821b9442d87f108ea06fc5af43fd84920c5463a435989d607bc2ad81a5098215441fe8bd509d6156c37085b706b233ec9758cd1047631ea1acc55b0b6e170c5ea8d2525d6334411d835918c9170e260855b0b86195c63245c3999217bc33786e510b61fc442e88270b6e11d497b835f1a4a182c975870b2a9638842e18b1b187634dc7138cec8b870c14b008b028b6f42ec69243fd8e1e0ff45a885b719ee34c4b7b8d748b6f16dc66443fd87fa31922dbc47526da216c3f881bf837e4bda2c4c50f15c90e0e1c18a25061627f22a5c62f157e2d544218b20834b06942d281ef091e12443154425968a2dbc4d78b5487b3109c8f1435d933e135a11bc2370b6e0f620d2c1ef0ab655cc248848f090e11d40ca84c120b618ac544859b0d7a1b0435c8343068a0c1417485d30b860c541698cf90ce210d41a986e5084a5a3c42e8855104e202443181a509d63f8c2fd85890b6e17147878b44834b33e433886e510b61b440d2835d1a0e32f46e886351b6d0d762a58b34834b33e433886e510aa218c42d87f110ba1754370844502420d740d2886d06be202c56f45c383de1244247905b0c561b042e183448ba707bc247849120b618ac3608343068a0c4c2e1c6e1060516de11b8ca70a1e2cda2c7c70f06162bbc70285b7178d162659c8b5712b62da2192c32515c1161e926844124850b2e0c6800683df0b2c03181ef0b0e13b45a4965d00620ffa165c06303de161c16585078062597463242cb80c607bc2c3850709e22c34592965d00620b2a283c06303de161c2c4858f2bce203c3c580f50a0d163e09f8c51168e5974018842b17362b8c57d8b5105da1a446e14589962203d456e4497961a0b2e57b8083165d07be03184ed0b0e07bc4e880630b0e07bc27886d5006227744e689c9138e270c4ec85890852163c12a867f101a21044ea41ef83de13b42788b2915662d2424b8ae683df13c427684c10ba600c40f7842905962c3456f858910e22cbc09f93830cfe370a165c03103de10a4165813f2bce203c3c585070b8619fc12c4507875a2a944fb8aea85972aa42838adc83df2c445718b25155e16241d681ef0df60b2a2e9cb550c5e2ccc07a95c1101e1e2c1d68bb713ee33722c3c06309e213b42c3858913a227344e489c3137e163c40785d50b2627522e7c9f50b26) (q (ReplayFast.packedGroup 6 0xc94031805d08ea121c35e86c10a8e3c3426384eb034a156c65d823716a63afc1be8aa114fe298c1ec8a9886fb33bc98e835a86eb08940c285ad0bee5524ab9837500c615741da43758c16089434c8b591e190a1e15c8375044a0a1c2b08f0c86eb5bf4020801f007e089434c81850bee552415c828705423c34a6c84870d7a096c275855b09ba24447308375046e33ba1bad6fd008200fc34c81850b3639d4aa482a104a20d42112c22506360894b7e8041003e00fc34c81850b3639d4aa4819508ea121ca8094b10a520a84b63830504a2096c48888ad06a2232433882f506ea13042ad93891cc21fdc11b88b1118622d44c888b686eb17dcad984ab1fc50d4644a888d1126224444588890cda0f82112c1852a920a442d7832500c6121ca80805d032a1a6435e80d3098e35e4112406380c615b2192d54911ba231c031429185221a020bec17d0882418a148c2911fc6061400f831b0ac25364ad9431b85720a1a148c699030a16b42d78291120e0c6c2439501066614a218dc69928160a460c286bd0d7e1a04143c03f0082364a0c2c2870d025aa40c285f707d2015414842878c5206142b6848f2d520fbc2fb83e906ca00946ff4185830a17dc31086290922123c315824d050d0bce11b835a830b18a40c2954900c50a1e00f972b06ca0fca0c2c33b22e90476365833b0ad9028e340818506890006220800080ff2d040418b34808b011408e95bf06a2124c18b807f01460cbc1958333127a15f4504808305522b8a08ec507008a0d44199831b062e0cac1438557023a1422022c507066601140c2c42d0922123c82d404586a201fc051831d06360c5c182860b00621a4c12b823b14520b243de935b197e209c43082f3008a011cb1d8e7508ee0c940c281e506ea241455e84d9155d0dd65be84d916990bce07e837516fa0bcc55b43759dbe2af44598af086a301fc0518507065e0cac18e831b062e0ccc11d8305134a093c12694152cb2314427f8351006239dc5149541127a06121a8d5bf040e0d445a88aaf169a1604571435198c61b5c04184c308522d0455d8f0f075e203cb3b8b7a85f32e040418b4e85e719bc0c94185830a2ad45ba42ef8cae5aea0c2cad11c6e2dc20a8c715183d03fe17782f3171901fe18d82f900fe0d441c982f90146141c18d8333060a2c04628811d02a2143c27f8aff15f22a9c1d785f12016271203fc39305f2028c283831d06360ccc182807f049e093407f8cf9169631e46888c2d099a2f1a03fc69307260be437080a3065e0cac18e831b062e0ccc182853507fa39842958cf906fa3c8c179807f06ea16b496386cb13ce0e8c1cf84f30efe15ec2ac913680ff33e41be82f30a6a1a4c730852b0db624f426b89e708e60ecc03f86bd030a238a26bccf90dc213cc3bf80750b7d0ff629a82f90146141c195831d06360ccc182824f049a39dc67c83fc87270e4cab9839305f2141c18d833309ae5964287cb01022215a2284c07518c9135e1c984d706660f7226bc5352cb2124a1fecb0106fa0bcc49e4393863a146417c80a306360c1467c8b0115862b6c6b08afa86fb2e8c5c78d6117790d4638a8b0685f30cac18d833305f22c24143c60b050d0be618d832b06a20be418d8b0886a300c458440a386360c5c0518af485f33994321854b1cc10a1e732966f0c860ff20a8c51f0ad103fe46381ef11b9028e28380a31e460c5c199831b06560cbc0a892c7049a093c1a8824f0146141c19786cb23c21a4c363833311c2028c19786cb0b360c5c199831b063a0cac28381511636182c01886db060a03fc14381170b1e271a143cb6515ba094c1438c3f05f230da1a8c0311cee4d145548b1915ba28a46d04151aae60934127860b0b4a4a0c703954125d20e7c73b802b004639d41be809b0a4a054442c89c681470c5c2848b1b25d6143c36886e1065e0cac18e8333163a2b141c98715162e3144a07851916262c3c58a86070856028c0cf84d715ba28a43c282a91dfa264a051c69b0c161b6caea859906a2169c1be80a3061d143e19583170a1e190c7328b1e8b1f0cac1998bdf00061d1a2a5c0df0421143e19983170656142458d8b1f0c224bacb3783fd01be271a284c31d062e2b1418b8b1d0c02068c197832b062e0ccc58c958110521ca41c984d68a0f0c5c456832f06560c7418d83330a0e22a4b8785090a96143c2b9c915010624322a5c9ad01062602287c1ed0346180426b8785261a2314ac088be8a1300c44a588c88a0f0c7411d85090a0e2282284c31b1151141eb878e3711850be6ab984ff18522e44129868f05f216cc61a45038da2330a27ac55d0ab6018a26bc33f068a0c144bb42bd807e0af223cc4ad09ae1a4c34b852c88bf11cc2fb83b71bc21bdc27a900d0a423a92229c6d7250110b60f7856c884b0bd495e81eb0c620b3c39396cc87fb2d640f742d189e23f8c78695b30c521824a6c83a5004a16c402f92ca859728fc1688a6c851717d436a82110062271c43d89c3139a27644e489dd0cd60954214867f0516275c2b887cb1032483c4ea428b82f205dc3048e4f12d104364ea810d00ee3b149d6813d284a079418987af098213b4180831f13821814145856f059629244f58cc714ed0b2e1898301284a01dc18f89c10c0a1ebc27684c103ca4eb409e8ec500622724213856f0bd63bfc5438a1713da) (ReplayFast.packedGroup 6 0x45420fac019221907c600c862a83cb0064a8c41ab803243720c7c019218d051600c814482bf006485940ef80325442019c019006502ce00c894880d30064833405580322372029c019118d014600c905c809f006482d404380324162020c019077500fe00c9048805b0064016403d80321e5200ec0191bf9006e0b88e3b04f23a2a00cc043007a0064077801b003a157c2b0841707e622c200ec069063603bc29a801d00a2013c02980550166232a00cc03f0f3e00640208043007a18341de84188083006443d8043007a063c02088b11dc2367c0af901107f23df2020c041044e03bc0218ccb00d1063e077804f130a0064755805100aa13ac774801f0ac9006601f803d095a03bcac58515003601a400f801910f6013c04d80431c0e22c445b88c3115e0db4807808d1139006e034887b003613a427380ef003e257a077c041152e006a020c01d00a2013c0298055119500fe00e8051009e014c02a88cb007e0104059c01b0da2010c01e88a92b7e1c3c4628e07003e034c46188af116e17f42f780b30c1a38842098d23124e22e445f83a9113a166c450842b0cda0daa059c01b0bde15c445b86e110f600f44588227202622846ab8401113a22b41778305106d010600d801d00a2013c029805517e500fe0348041007e35e2020c31d003a01440278043007a014c02a804105d2232c46188ad00d21a1c452840d0636228400781ab03ea089a034c01d00360144027805300aa107c465404190f60144027805300aa5ca442c401d80d2010400e80df10f501a6b2e8041003621ec6ee830503e2495c45095bf115222b40f68257180622fa020c01d09fe006c43d8519008222b445c84d5027e109444e4041803a146428f851d2e1e006c116818f10f622a446188b71162228449688b8803b11c443d8043007a105c73483052ae6182c00d88b1118a22b40f885070cca22847f18daf115d006e43d804f0086006c00c801d007a014c02a80411aae232401883010d2a399496586430c92192c0348313257e16c405984ed02960b943a38dca81670144189887b0036013c021805502f602cc24e95bf2e220f72034c30100620144027805305c21edc3cf82c309da05ec19f404183ca2324034801b00320524020965d113a22b445088a5118a21ec1788051009e014c02a88cb01de088638995be81df010c01e867f035613fc20b874f04410106034887b0082234c11988df11b623dc46c970f05da0aa479d88f4808322a443d804f00324b2c45682f100a60144161801b0292010401e803f064628d40778339060e24ac2b94307860e2282077c87b008200fc0778b92864721ec02780192596014c00d814900aa1d1c193970f0b623892034c1f108020c641198069115908ce48088fb11b600c4191406988020c640f88069137a250c01889b90106261a034c06903cb00c4464406980d256fc38988c480d300f412480410c1e08cc2f185d100360064200814906323f8c4b88dcb0b3607941ec8479044201a223cc4ed056d0796124803d0082183c11985d112e207942008305006211e44b9441f8e1e23121c7c38f0ecd0f6649f8957002a26da191c8df002a23da0c7c323031d0c862f583d8845b1a7c190841e831f08b40c7847e88f3010c70389b10ae2007c069896b131e251c4358a7a885f183c134441f84b61eda200c041007a59a218ec04300821824ab641f1acba182cb87803d00a6092418e81f087fb144cb6e43f3880241921f0cb7f16f61c3c5be42079a4a08e4288820687b310a41d687f2843f0ef4ac5860d043e25c2118c55d04610f0e36c85f509410ed696180df21750e4e0ca852d08be14c21bec5ef17dd0dd6072930e800b080c002435d88f21b9ca85435192c25512151c0db054609bca09432583c63f4a179c55310010b5e24983dc857b05e40bb87948577138c9b6428784e2567a08ecd9d2305034e0698629050e121c06981ef02390a1e24380d30d960cec0698628844b0aec0858ee282472d140918b7e830b19c437240d381a61a04243842c81a7166c243801f057a3b9427f8069915e22d445c8edd117d007e148801f030a065403486970d72034c112856b0ada13ac29940d38bee18342558e6c80d301a4aa4806301a6007c0c28e75032a0344143855d0a360b5cad9897d0a450b5e6f78ceb069e04bc422428781a601a415e868081a701a406984eb052206541e1856b044b007c0c2817701a216b42d7972881a717dc73a80690ac623bc78485f7052201a42b185332d8a007c2b680d1030a05dc6754069803e06142fb8195090e124403483b72d8a13ac1a78ceb289212f421a80d305ae1122034c01f030a16bc2d68491044a1af424382911cea5524143950d00d23f8c736860f0a6615a40888128850f007c0c285af0b5a1244027972882fb1a4c022874a803f552414380630d020614786954909d60a1c14880630aba007cb7e82bd29b2305c217817d046e1e7c199833905c62eac70e417d857a010c01e841f111605f444442918d26182c3a580451fc50a1e0c28f0d09d639d423a84870d721af42b0855b1cc2333c14896b7050d0a46179823706ba33ba143c4eb2a92240c11281850b3639d44e08287034a0d4444688931112226431f91e2850f28e45508a7f14c6404c54c422586ea0a1c1128699030a16b42d7859b1cea17dcaa481950522))))) (q (q (q (ReplayFast.packedGroup 6 0x56c3b98cfc83d3049c29a808702ca25e4432815706720cdc196817902ee0f940ad8cfd03961acc35a82772c12442c86c8d910b1507360c18590835f33cc0cd418b97d204720a1c0d11e8903ce0f795be81e30e94a43802b06c900ce0f080328187119c25e85d7077a560c298409180624dcc25c81af0efe4942045c1cb0b750226220921080df06942b4405588de2c52025c05303de0152006d59704623c1a003c00d15e6050c5aa800712de2f6469a85ed031a0bac0f5806f01122414b4681cd01e6012a044c2eb04aa06342f684290b3619d43be8cbf0fa21e6c2de885d0b0609cc33e8443054e1ab49af8d891e3e362a025c1eb05d609540c685ed085219d4398873b009608243be877b0f3616f4958827327fa1ab413d887c809703d4025809080df10a42d0839b072a167c6c4835d1b0a13346118d8a80970bac03783b1050d001e0a18b55001a2bcc044853501861c8c0258897000d012e0e681cf19b62912003c59310421fd40788675059e17ac1d684cb06be1f841eb8429031a001c1cd8f3d01163b6403788192b3e1c8c2b793e700961d6c3f681e90841030e0a18b5509960d7c2f583ad001a2bcc33a88ff0316310460786e506fa03d4061418b801a062c0188c0c8317166c2ce8c090c121ea2044c675031617ac0c680891b81062e1258bed17fe0c842a08f4e8187217442d85d50f161fc450183db2aa60b3c0c5806f0732030c6ef4143893e1d140578a22801b2d540068b3280235b849af400d88522bcc33a856f0daa0eb41af84cb0bd63cfc76e883b114610f440c8821072e14ec40487f52b820b3c07a806f01e20bdc4d0801110061d74006844d2e42050a17bcaf3107620840788f3f10322024ae0806f06be132c21480f51dba228c1d68675087a14ec1cb847509fe17ac2b786d5093e225c00888732c261b8438d41e9901257041d686d505ed004606187d70e7a108404783fb07ee20b41a481e900210bde1fd814303d620b2167c42909960d7c0938444850f10a40f58255059e1ef43df85d50e4e4a2c22184a6815f02bc086cec52b7e047403b803118661c4c07a8aee815f185405786150d2a08c418095890336043403b80310bea399402b86430c92192c9a9837305ee2d245928aaf011a0a1c28882c6850f0a1c7fa8fc904e22bba17bc0f505ed0dce2fa80310db23c0c30693290d42093423e83730b610bde2fa805700ee2a945738adf075a172a143c35b08c215840bb8179067609342348fd31eb504361438077127206bc086969901ea162457342878602562401886d90d2a17d473286150462190c324864b021a4b9c9a9835b0ac205dc0d3838907662bbc5fa83d905ee2adc5eb828717d50f667098ff487670d6c1ec8e1d0d661abc8f883b324750f660ac81651f3a1acc3578fe720420ecea2f833112ce0ff21c4cc13203509a61d985f7071100260048a0c849713142658b4a815308cc054824b135209a21e0c4df09ca134cadf88171691077e0ef848b091a1b040f84145828e05121d4c6432a610dc638f81631c150d76339902d08890c867a7853d06410906324864306e211a20e9c52d0a5e11944f841a79cba18241d4416f951212da049c2b9062635e40e9825b04c20abc0ef9541087637243c18197060e04bc34c80310fbe4ce4996824f019a07c419e89132a72166c6ca889f01260d741e586ef2e25024e0668913151202d421d86a928922ff425b852108ca024c16381a72b7e04740b78e1908362eba0d3c9c1034e310c07a8c14834f20bc70c82410f224d1c1e08b9d034e2ada1e0c08d0e3a1e647f242c7823a0b1c59140939ffe492c754876920ae024c920426185ce0b8419c890883a735e43c182b90d320c4c19f834303a609841e08d59001e4d9c127919f1c0e04521e1ca651abd0f0615c831306860984152c24f0465098615c831306860cfc6bc80310266042c36580632cba098430f82d9054a0f74adf411d937e04744ed83c1139227344e18df113a9047611289dd015e56fc0188d32815f17d4112803113b20f0c4e684ed13a213c44e480af2652369478589d4815f08944ee803113b219fc1e189cd09da274421489bf09e227242f989c30da6166c1ec81ef05164ee418089d5280650040c6835f015e04721ecc3c3139a13b44e8842909e227242608475114627521e1c031137e270c11289d90bea275434a89c72ce6015ca6443c1844a2774387871113b2007cadf42258422276c4e683c1139e3144adf822518a256fc4d289cb0c1658dc4e896290e4e0ebc72684ff2aa21a7410889db0da227542f48f4f139217dc7d19439008a25b44e089c713ae07b42bc43c1878256fc4e684270422276c337965d138a1a441e189d918ca50e418b84710d361eec27f851913ae272c94689d0878759744e2860b0422276c3688ecb289e4b0c14889cb138e27044ea891913920eac303825703da50421e0c60b139a08444ed84d92cba0f04a2792c313aa17a42df43c18422276c112c71513b1006600c82248147006405142bd80320af21dfc0190785025e00c809683bf00640ef40d78032035a1ddc0190aa1069600c81a4875300641df4111803204420bac01902e90dae00c83c086470064525431d803239da18dc0191a7d0c1e00c868085df00644d542ed8032543207bc01901ed08ce00c91e0845b006425442278032) (ReplayFast.packedGroup 6 0x8dc1f988f1078501665148ef92436413c90a8fe9010a4862028c0e304920ce419d83330ac2014402c8f231cd23be405980e50e4a16d45778155029a31dc04d828a8167038c124833906760ccc51481148137358c40d822e80b30164199833901aa09249a5945500a203841318041037d01660c1833306721584071805101c2098c987824928aa205499180d5067602cca2884eb013605fc02c40b382ce01440718339066602cc2b080e104c64c3c2369323046e158419d80511eb62bbc0c18333067251549e6817f03ed016602c8a35021e5c5cb82815b1a05038619c833301c1059e329816682ff066408e416786660ce402880e1881e0b7a059c6490cbe1944059816680a3158407181770672035419981e11fa6014432f86511dda03840b3c2e1095e267a070c24903c2014432480e10666194438480d502ee3f4c019856101c60ce477c8a290111038619c8e6480a3078415e85a701aa07840bb8fd300661584071824906720ccc0bf8051276e0dd477692e10c860b8477c80891cca28a2044c089243501460bf824901c64b1406a81e102ee3f4c019856106720cec199846b00a228d42258d0f19fe30ac1f880e10b0d0146071817f0ac203540f081771fa611ac35381e101aa05dc7e980e304920ce4199861f0c3a3c8c0288ef914521b6439285b52b6a150c1218417040d014606a817700660ce4199945502ce01440c1d709015d014636f861f0cf60a7c0c184fb00a20fb20c1c6df035600fc16e830e82ff0ccc73441679b9231f20abc0e515dd04661708263261d045608c80e523d648743588aee820b2eac9dc815c81c7038c08e40e590561ada071c15702ee0c1c07282490672035419d833301c6013c1268dc929fa4ee479b802300420ee43928e63175606d414d8e49286a0a7406b941b0cb20c3c02c8aef08ae433c13790e481cb0ce49cd85d10666096c1709455049205dc19d824d034e059cb30829c81c7055c0bb82490672035419d8333009e0934b2e80e5046215840bf8cc101c6063c5148e650c860ce419982492cba08c42b0833b1982063c5148e650c9619241268177009e3afc08a824106e60a740da8023030604120c7ce1d1ac639bc37e86b31711041619c833b198228a408286d90e4a13b41e2830f0d62306a071ce5d1cc6169c2fa8bab01c505fe118814d19e616d42758bab02fe06d42d380e282ff053414d83cb1fa6038a072c24d02ee013c0ab824906720cec199966f1756057467980e502cf4aec351959a81cb05346058cf301ca06d430485a706ee4b3407140e585360a7415780e50cbe14540c740e380b2038a0aecc4712f1055e19d833303b2055c37c415ba3d63fa407a816715de5c0c3598561242d055e124833b06661a94351817f053650d401393cc825b0fbc5e7411994b6356c3878d40821f28d402c8a36800f4b446aa80071a9104167b88aee81c72bbc33c8cb881c31bf404440c196422dfc55f887915e5022690b9215242648440938089068e4cc202acadd0cde1b443708aa91452015458984270182597458c8af50ade0634a1988e681832c8438895bf003e2c346f88b1880ab1b8451480d3162e0304ab989a516ca13fc02a40c18e222c8201dc6450dbe1b6c36e8e95032a00ea053d3f1001d022e2b695be810f47044ca90a704fa47ea033d3c7155100ee01d862e80cb40640ae923480930e9c282403b88ae1c3c01d9265081100ee9328b6c806f10245b6400f90ca03340078c3906720cdc19683e502b633f40328037025e05ec024827504ee043c9db803b0042039ca108f350156597c115851b05ce155437e862e8093219400780cd18720ce41f2833702b60cb467e8065006e04bc0bd85350396019c07086b3025a0ac43d887b50fae1e4c4038c2111a2012424083f50416111c41e406790ca003c0668c3906720f9419b815b065a33f40328037025e05ec2af855509761bf4033862f1616096c13040678f7642ec79a883c80cb072c61c886501c6047c13c85370eae1ecc41a87c505621acc070955f0a6a157c2aa86fd0e360c4437096b48077055c7e6403782ae3e1a007c0651f3605944bc800f10ca033419c8337065a0f940ad8cfd010e00dc88583a7074a03842c583eb184211041e78b24806f21940668f9b001e01940b2897906720f9419b815b065a33f4043838700ce00dc836812501821ac44ce8f270416083401d90d9014e32aa043c1250396030401e808721a2220c0ff8998810f07440ee90d922160834358899c806f21947cd816512f20cdc0ad812506720f940e58065001e033401b80db010e09bc86882832976442c3aa81dd0b760e1c01e408790ca3e6c0b28979066e056c19c83e503960cb41568cfc80cb3e6c0b28979001e219408c812f026a41b40ad803701b601940828755010e0ce404583e4810f219409b80e1072e440a032c865026e0384097906d00ca111c22784512212102c655400f810e05944bc886502ae092c67e800f20da09e419b815a801f021c0ab816512f207ac00780e1049633f443280cd04ea04bc087817b276e008419c84471e6a597c1f2851b018215540f486fd1199003e1258cfd10ca09d4104906d05124edc2aa8337285e003c37e81fb02b508261258cfd041209e40ad424b865a2192104c33710c907ae0438c89010e05944bc808710ca0ce419b832d07ca)) (q (ReplayFast.packedGroup 6 0x18741248423065604ac0698031000a0b942f1837903a6550c2c780f30afa24f44fc826d01b1008e126824f063a1b2c119800508ca04ea00cc195049a092412782b90d32009c0118051063a192432586cb046616b400c88ab021602b40e6846d080a0c3a011c24f004e0cac15c8699012606541268249006200140198a290096008c150864b0cbe097c12e85e10c3a187c2d6842309b656fc050853101220c8a011c249049e009c195809300620014126804b004606d430480b3029a08a423b84fd010502ce124824f004e0cac12680050126008c0da8609032a163c08e4091806214b41c989b309fa12f2011c02319e64b2c42c811c810701d408e4077945201da019c24f004e0cac0498195049a092401880051452012c01981330872467cad596a90f2e27c42988077814256fa019c005049e093415c80270656012c04980311452065454786cb09ee13f430e893d0726117c04289d319aa0d6a013c2b9000a0cfc0498cf4800b0ccc19d80d50492093401380f90166001434c9363025e0a9436581df126d001619980271bba00c4002803301aa0cec03b955f0d96166cadf8b090e2213846908c8100222f0a03bca3b14621c4451c4027800a00cc19980270106597473480df146228e438a8a36804f02dc12480330672035419d83331cca01dcadf87130fbe009c1d49704810702dc126800500660ce419d83330122020c9d5825b025e0abc95d829d009e0ddcb3040b7806656fc19c80b71e46399419995870492001401980d50676037438980f701ca036c64040f79cca561c0bd8d5b025e0ea206ec339016e39941999587049200cc06a833b004e296c06dc7df075101ce1858072816f00cc199809b838e038c734409183f2345ca798d188107515418f829880a30c7441f402195ba0c2c56040099afa030c048400586720ccc004945504ea0144004833906660cec0198021021e001404d82e328aa020c9e680e481070ccc19c827501ba0cec51a8083212246ac01980d515de036caaf80b681b72bbc06d811b06720ccca2a8033067603dc8fc967901f61d343b693cd1b9245dc48d8fde810709b457786b10d66020c13e90a501ee42aa04dc6530c9617442ec86ed0e0e071a002c10f06660ce413a800901ba515419d802105c20b7c6e4821d279a28d40728aef01363f7c848917723560594002409b946a1ac4041827d013642aa087c33b01f20084004833b021e0ce4199945505be4f34170803104ea03740198275043a28d46e493d313de277c2a68541010e12b4121410f80620ccc19c827501ba00cc06a833b04c60b7c10e955f146a27bc4ef8553073903761ba81188013092400440279e46055a004c02104ea00cc06a802702f64cb4aaf812f2b7e00c419c803306760cccb378f2301ca2bbc05b8ba50bea1b642cd861d0006002437896eb08f6485c101919080132bbc06f8357001102ceaa08e07026e467a013c027004209d4019833906760ccc11d8a290166095c5fb87bd0f0e043c06e819f10964c2c072860515e5037606a80dc821f09d406a935d258a03763ef8a34816709d4059935d258a4c7c58d40b384ea035406e80e503b2212c05940dd990e322c3888c8c816709d451a91b3025e4edc0d1803d06ee2c6a04dc1c104da049407b90a50d660acc3d68e010ed603748358f2320fa246c6e48f8281071ac435991c501ee46fa013cac50166009c04d826d01062b1204dc02104ea00cc19c833b0666026c07f80e503b2212c51a943d261d03fe6128c1f15de1c446ee8c2681370aa40a88c24804f0084019833901aa0cec199802702f6557c0979217146a1acc04d4027806209b401340b380420ce419d833323d602cc07f89c1029a05947ab94ff1fbd03fe010833b06660ce48f58a07138102ce010833b06660ce473d89c0810703fc612402795de020c60c402184ea092419d80b306660ce401380332b7e043c0bf8020821f00c40d98076804f0ccc19d833901660924010802706720cccac38a28815700c456b4073963a00c458f402784ea009a010c073004228d2039c275102a4b14a2a935d004f33846ad402184ea03541ba93b7261e009c01080e7102a02ac17091a920960854562955100e503e6095864b0ca603dc36240b3849202ca071c0df0239038656e830915e502ce13c827506720cec19980e104da02cc476884b1469038613a8033066603840c080772b7e2bcc57887151bba2bba070d5d715b902ce09780331da1026e018819702ad0146124881480670ce406a833b066605dc12480e300a208c42af809b28aa4d2c3d7881501660dd4019811d02d20474199833b01aa0ce40bb824901c601442af809b269608c43d79455102a02cc1ba8033010e038463f82fd1745038617d80f51a09021e4ca8086806708c451a805901c228ac10c80330d96043a070cb0909ce2bea059c7af18fa04740cc815c8137014411883392cde28a4028855f0462038c124853506720cec199809b242a48648f59217072e049421f86b3090620143ff87b31c021e6407c917f21da212c1ba8a3529ce46ca04dc0510462038c124833901aa04741838ef90db61464305814d02ba021679b852280b338f45614051860e0144071824902ee0ce4199804f2cde39a41c38563090a03dc1d1839f050a3124b54840f02aa3ae402c945505c64f342198145080e) (ReplayFast.packedGroup 6 0x569dc82c500624054052803f0abe4064a9980151f360d9c61c808508820cdc5a886b31fc90056162803127724054052803f0a2a145c40b95330abe40641cb853519e654f4157819b1ef63e1c4728fc706ce00d405e8085000a11047ec8b55038a254c9ba8755002a52ea01fc2c500624ee480a80a5203a158ca6f8085000a0e447ec80c9007e205c60085b5035e0cb419b8fc71ffe3f9441786fd024a09bc49880e108c500fe162901d029a029c01f8c69058d029606f88312b7d006e1e395370bea37d47da8005078e59bc00d8085060234ea049c06100be03541f340919f6a068488a4085a29a4ee4803401ba80218a2000c0010036021cadf40018002011e018830700c5000600d80870012024c15c803106060d140208001008e0c1c1828ac5183e021462e8a831739006e04982b900620c6400d4087812600c404383030001021e0558711002e2b62025c0b10c1a108a000c2b9008200241a28307012600c4000812b0526557c0668a29009654e4b25404b80120ae41a28041060e0004095955f019a0a4c049803126724b7404280ef1452015414a8039151202d432594230cbe1a6499682750d52125427e8e6d0bee4cfc4928def00520474a298cc11c2e071409292f30a9e0e2c0ff8fec80030ae40048345060e010499c932d0126005c01886a90416011c36595412a8e000427e84f71cda17dc1db804b070a0e4c22380871b263454b898ee2810f01041a2820b09fa39b49da84f7076e17dc1e382971e8a050c05a933f01e228a402a8087198239bc09282f2810f274c2a991ed03fa38cc4f04055a36a474c107905080971b2c99c802919e653640da933f0fbe364a000c2b900120d1418380312a72550499c809304160004a238cf3036a28a4b254001857200241a28307006254e4aa086cb00824ce418280931512012c02e812f1b26032c0da8c83105e00ac51494d9246a48bc7f9815d0002488a025c59b02f65124a0081051452086416540478d320ae40048345032a0c1c0209339265a024c13a80310d52557c17680b5019a18a42d284350872500c51482a11ce606d4679811d28a633047228e17038a0494979854f07220d3c0ff8fea8067002401884fd006254e45d9401d8aa615049264019a36e542c86a401780660a443498e6109fe3774182965d24ae4b0c0188023002e2c245618af715ea2bec3688d9b03da17bc15d8df910aa2bfcb35852515f1005e01892c324ae3774182829100661a4c73080232cba006412b82c926b6218407e801d0cc619bc00b401d8046007407a82248067495c0188a288047101c28c80468033495c0188019163d007656d8add154a2bc412b81928033015458840178d262df45788b1f0a022af2004c17d049200c400c801700120c9c00dc3030081002612682490032008c00e8e75000a093c025819507261bdc004832b006256fc09480a107c60472004c031049e001400c824d002e012c0118009003a0e4c0ca86f7049239d40dc84f7044e045cab1811d2b7e04a400d816b0e89006e00d8032810b192c6cc4001824e0002041c6dd043d01f608f82a280f32a145ca40778cbe05d2020c33d000a0cfa01fc0a71951009e36a8dc4803b0014127824d00962f84004c009000a020a004c01d00460064018832b0012214c09982a50226103c07380a4801301043068017000a23a4013803f0656093c126801d0032012c12480310d52002403b884b258a16142d294df01720474686813114b22ee401a95bf008e073c2ac86cd0b450026013803f0656093c12680050032005c0258023032a092494b847d10ca187c6b2800880ef011c028c087023a34245614041807e0cac127824d003a001400c80170096008c12480310a62010421988cf1c0e4b140284027807e0cac127824d003a001400c80170096008c1248e75004e4b1409995cf1cea00c41c98051823a56fc094881f113613844ca850a8083219408e403f86560014127824d002e012c011819518e23cdcada808508e618746be929f01861cbc08e40338e222c2a013c5f7009e0e8cad98928803b001469c824f049a012cadf4017849a093c002804b049e00742d6840f2d520b0419783350062001400b945505be0b8c32586530cbe03ac18d8355005a051c27b8082802f093c00e8335004600c40028017013e16b4207819508e614c403b4017849e00742d6832f066a00641248031000a005c5478075149a0e8c51489d31e46288c1c1871112aa2a5200bc24f003a16b4b5482c1065e0cd400c824d049200c400284fd0bee0fb479183a3110228a449e8103242a44c48bf921d0806484c66b8017018e07241c740238d2e093c126831d00460b0418d864b003a16b4197833501a600c4002840f05be28a424d4023849a093c18e8019032a092400286cb2a821874119861f0046009c03c833f0d965a0409582bf00660b6429f8187027600fc084814a806733d419f402780460934127831d0d9618740698019032a092404280052b7e34ac6b2807c8047093c126831d0d9608cc00c954104925a042d6861f0c3a04ac34b82bf01a6065401880050656008c1ee954506a231145a583270846009c2f181f5082a04044f782cc804f0c3c0c380411265008e126824f063a1b2c30f82330c3a0654011887707a20064127824d063a1b2c119954700462114b56861f032a))) (q (q (ReplayFast.packedGroup 6 0x6e3148a89121259bc2fa8e651e0625142d88da90c86192499683a12c66157423482371c39001e028833727560ae415a8331000a0184b2e8a292cde17d4732819d012636a43218649151218a4781817b064a1c94b19855d08d2001c11b84371a36006c010827121a50186002891280a30cdc9d5800500a201840558a2880c3014419b93ab000a4ed47818a2880a30cdc15a80cd007a05ec15c8331000a5474b2e862912122a24192819d00a21574b4793b50c1e4cdc6f2828f08d6112ca2983e1156206345724051866e0572027c0050662013cb5080cd1225013e0028331060e24240ea933680970534a9e807b0fba03b40a440458aa656fa01bd29724fa0184502402bab660792013c2f91635009608e800380960014004803701be003401280450172035c29a8027066a0cac0018249049a04c4432881f17723da447480510a3212d4015804f24ca1a541d48ef8809f04b4027402b9a1a00ac467837b07f225745a082ab15c1013e02782990605014643285332afa59740a0935d036e2fa4028404b808a00340028009006e037c0128027066a0cac0018249049a145cae7804b026621940a6957d015e0a64203804f902a0142025c045001a0934127804f233e0e9c6914045800a00940018d8310c900de01b8045004a009c19a832b0006093c00480050476207c6868c9b0dfa2e240e386b10d2a030201bc003000a15a2012c24f2b6a4b2c1dc85f70006003401294b107d1009e001800500e900360018009000a00342b680de801b000c00285670a7256fa001c003009630f4adf80030096001400480ad008a09240f780d7022213ec56b8abd171651145b0800d03ce18140358b7d0bda009a001c249000655840258009015a01140e3800503de025cac580711685000e001804b000a002405688590e8e089c18140038096001400480ad2ac656d400184eb13760b5cadf4003800a0024056898b049e3cdcab1804b008a092401b86df2632000c0e3860903de025c06b8128806f001400480ad009601142608249038e07bc04b80d715ae2e2c5b6803716c2350c6a9404b800a0024056804501420cac19a8301016256fc0258c712b6a041c27784570e2618ba025c0b101420c0436c8005001202b4022804b09de1bdc0a6810119dd012e05895bf01421b9c18083350656001400480ad008a092411d80b3077601dc25784b107ba16a4004804504923be42fa8cf306ce56fc36c824f00961b8412684930d4a08b420e8081077e25147439461014a1c4c0398ad480ef023c39684931df21a9403b84a28167053405940b181420c041958005001202b4022823b24e613b405895b5016716ac05940a1800a002405680a103061c9427695b517f502860028009015a56fc05a956306b615142a0894f014102d6adf8005001202b40508159020d02ce5b78b21166610c455f4045808a39a2058c3012e5902b611880de811f037c5ee406d80120d0a021c08f00da010c84f811d02ca558c7c3406d80da0472047d09f27e202b2036c0432116427c03682011f0e37240b0907680db427c814908b058a010c0a3806d20ee058408e406d817653f47c3816500da08f404790870e7e1f0c17f8271032e41fa056cf8702ca0472032c065220d02ae2fa933c814b2d540918b32813b1304a9b801f01232f3c08e402d806200b42b081a5098211d400f80d3012100b62b081a50ab655cc2478491003e034c27d809d005a02944858b8a814b01a437783bd0b1a033cab0815f1afa12fa04ec01f09f6034c2b081a50ab655cc24784750c52166ca8085a5013a00b40d280d3121638841c0836b0a920eea04ecd8b1bb637b43a88e0e805b156c00f8561034a55cc260847501a602440168b8a812329cc53f8a55084e00243148771152900b6248855b003e13ec2b081a5091e11d4069802d2b6a18a45b08b7d16622d4c2cd8750805b06541ad8cef095e02440b881f10d7a1ae411984c908aa33cc6a183bb005a091c307823481230b54181408b822215a2041c70f15dd009e5b6818b004d01c608e82490012093c06b8abd15ae2e1c5b081e70c0e020c03884c11e1a2f3a041d563013e56bc27596c7050a09fa038d62516fa2d4c59894df0cd20d7c0468e2e80d72cd4570806781ea047201ad623029900561e38035002a05b41e3807114b2020c68681db02c6019c03594df010b34e404540838d6201f603e80f50aed01f60188aee80e30f1ca01940102c6019c035c5b9011a03d4803835f15d5019e5578ae32db22d3201fcb952b262f7a01ad5370bea37d200ac031002a134c27283c70bea1a546fa8b492a660d9c1a685f5002a139426f9265169605dc0d38031012659bc1968337000a1a541e38df50c920f042698b4901062d54a998367006a198c36c856300ae2a246f286291c32307464f84ff0a2a012ca9d85fb0b36500c1d48ef91a7a171443585d5007e0f5404683d30afe2ada01fced7277601f47df403589a613945a484df16960d34002855f02dd006e0578066802b005404685b9155d00561e3801b002a3ed4758809127e2564c04f809d27960624062903d17be43248ac8061004a01ac0e2803505d20d8c042878d00e20f241e683910426114c8a183291d222f9c231912c802b0b1401893b9202a029401f855f203200540a68f9b027e019c22b8b6715ce0bc435986af0e19) (ReplayFast.packedGroup 6 0x5e4af19297014d004e337860b1fc6597401585ef18a2332408e83ab004e1a6c975935d2b8613fc18283ff20164f8c7a880131631009e00a83f50c163f8cb2e802b18a23324048811d008a009c1b680330a3213d40a683ff2202143422b40338cde0474b2e90bb1cd2318c1828daf163a15d457a4027804e2c12018cabb0e1e2afa014c01505b5007618a81f300064cdc64886288037147428d851500360014069801509fe0f7c0d482590e1e2d1426a8abf15e600361d7935f10ba2154b7d8502800b005400e855f0036147428d84f50a2a034c307800d005200146ab814c800b005427a851b003a145428e801b0abe034c307800d0052111c01d853502ee00140bc8d57122618a42178099065a0cc49a18d9100ca3a3c01886b308ad00a6a9e80a6801b1354006401d802a006c28e851b09ea145427f80d32d6e00a400e82391e020eac2f781a900662e243178b210cca099a019c70f037a402c58e401d8006355c18a93d106865abc8d188648037005401a801b005200cc00e80d30a3613d46a08d5727a201e2019c0150a3a2e2a00ec305003900a600a93670066018a00ec015006a5adc00180d30a3a146c27a8515003600740148b8b0f020d0c68f96af1aae468c0534035802a034c28e803500522c241ef830d171500d600a851516da005428e851b09fe2d0c00e8b8b0c0619fc37f88672636386c5a940338912121422d806924ee1f64314400d89d200347f1836f0e1e35fa018d107206e440488190ff071a02f41fc8030805f08fc599401d802a00745c34029802a006c28e8b8b003a14545b6851b16860ebc301890309ea13fc578801500062e1c33f802f005218240d88fe316fa2b5c5989585157900be00a800306864d9c1898ad71baa2c7a014c2b519a2021200ec015090e018c00dc015157a005400286290b36147406983e10a2a2db428d8b43075e2e2c48184ff16a6013c70d96b7101e59dc1ef40098012007438a8b07023a13846a380090e2a24d49ad886100350086b1d85250d3600ba004c0170e220b143708c41004200a41628711003a171c02d8bf726b621843de882700121c4429a86290dc2166ca9c8edf08b900a61628711003a171c02d8bf726b621843708609004200242d2896d094a179c65a8184804314d437081c6803b597429a820b0dc2021c0e34015802a00ca00ccb0f00fe2be200ac021023a00a400e867f002a127c05785f500ae000c31489710b3600d40358019006e10a42678edd051a064201bcae316222eb456540358a2201aa018c347006d005601a811d006202bc00a8d45015e2f1400182d1169232143918d2c802b00d45b38029006a00541858acf2d6e014200ac035023a015400a80af029a21942788050802b00d4018801d00aa02bc0a6811d007e01c402c9673002a0dc40308bd2807f1c9402c803e80e300d4057814d006201645ef801506e23254030c32b05a1016601884f103de027cada805f0bea36a202ac035000a00c4168805196922b9c982811c806b00d402a8b2500ce014202ac4ed00a9014601a805080ab005408e405189da047400a8ade806b043427685f9076e0adca0d91f5006a268c6e48bdb0859013e1f08b311dba2d4a016c02d03dd01169f08628808749f4053403d83e2075c2174037835a53da019c01d044200a2017d0bb134a185c1de90e1077600dca2e402980521d4a015c497164900a6108800301290086018802505a1007603e811c80373b7c5bd401995d603d45a64007826a001c6e480051212006c1989361000e204419b862903c60074014802b0062000435f86bb01d211540178199000216940dc85ad1bba0c1c0188811003211642978269069600cc0a98020803304f4256953900325c0c02c8281008500be408814d19e612cc13283fc80570014314801d0052078c544890900360cc49b083370586037cb2e941702f208c4177966f07de28a410c8b2516aa4aac0178b5080531b042af80de803b001431481e300560ae400e83a7007a0af4a71401d800a242419b83310056505c15c8007029a013c5148029003631a4734862926c2011460e83252a0e17dc102817918c2363c716805504464aac00e8d5c808b001c0a6804f19e6006c00283311cd218a40f1890926c20cdc1e5846b0896071c02282bd0b4e517a027c3370bea16d404996a0808b0cdc00d8005066239a4314890926c2071c0bc82ef011238b43d080f5189900ae00d800518d20cc431481e30b3624249b08007066e0a9c1618375292a1aa401883070b4a16b435d8199037258fc9f0844b0056013c16f825100a238b4022405181fe2e647b18c56809f00a41b2404588d6112c8279213284e486a015c46b089602247168acc80430864565401b800e0cdc0029447019a54f4027817b0c360ad418f814d009612c428b84111fa618a2003c0050c52001c7988307000a24240688337066231f40f180ef05de0c94161814f151259742d3802b00422eac544801a8043001c0108f308057034401593b8803713d4b47808927a24d846418e2d07bd001e19b8331000a001c00d890905c628a43148e4503c652541618e6f060e0112010c33700361c949dc401b800e00c427c82c303c607c2003c0052cba0cdc00382b9056a0cc400d809b000a0cdc15a82b9000e597400d8331033a05746b1945309ea38741f086fd042d)) (q (ReplayFast.packedGroup 5 0x9454489090b364c6400d811d000a372400a8011098213a41f7802e800b0074000800d004a047418980970ada15a41a183a702720062000c02500020654069809d003e0c1c01685ad0b4a008c051806d000a0c5416996810a9204740538535085a4d1435c86bd06d2301401c8e7906a637cc46a8be500150016183802300da000400b8327000a10b2011c6c1008d006e0418af28033006c24c400f84d62c82002c027001e092431483590052025c2b4951d0046017408e80050931003e124951d0c525adc02b817702f24ee415e81c30032047401e803b0b92003c18a804a804f183c248848f00d218a406980a900d61694360859b003e027400e83070892009c1ac806d05d213fc182803f117a219c948872100663b7c58c4023849210b431494952dce008c2d7805280470924314842d292a0d6429a80570bee17341058029177e3c0404b85690512047404c84e9011a02fc7da8fd91fca32740b981cb1b7d001e02080070681007600e806700450036006943880673b7c58196df156d009e183806e801b0c5c7348035044a003432987bb0086009c34f869b0e0214641188d730376000c7f18037176500360218693006a1eec006869b00662b4c5648ad50fb657fc2384043806a1eec34d86530c3207cc9d38e5b0a32010c03d91a31ce2017c6b981b6808700d472d85191ae607cc30c869b043500d618b8e690d26038a006c00d0d3a2ac2013c04324fa0b9a006c69b0ca60c5c006861903e64e9c01390bb0f761464abe8035036e170201ac05f048a57ea013c00d004e1a4c02290ba801b009cadf86510d3a00345939497062e1eec34d8049006a2b345ae8b3716ae1b442f881e70ae218041d78735261a50a4026400d804e56fc013869d08e213fc293851915ca00d45668b5709a20032024c69f0d3a2bf2022c0df0b29009e349853508e2037c013869d0e2a29f2013c5350d261a7423880df004d001e003811c808707cc97a402b961600ac3878b06802b00541f0403f802a048201dc015179d00de00a8780806b00545b04033802a2b5a015c0151611009e00a8a7e804700545a94021802a0c0a00ec01515e1006609b80488027004c00a860b1fc631445c38b5316c2007400c8b43062e11c49ae851900462e0c2868b6c803b0054b2e85568033005443a8b090c163f8c598851f281e396c8024013802a182c7f18c512cba04740488013062e11c49ae87bb0a3213d46b9801d008606ec5d9837e802700543058fe301220474b2e8c51199200ac2f780210032004c5a88afb1622199417a925f0dca2d2442a8519256242ec49a8c628043005462889712172147c04583610042) (q (ReplayFast.packedGroup 2 0x140018752800b005c00695bf003a1c5458e800915aa0ed408e4003ab7e1c4400e4001823a000400186288003001401280010025001600e8001003600140078031004a166c0108007060a59b400a4005800200742cd800d000a00ac08e8015003600c412980111ec6139c1548b50800b0074000800d0062) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31841 : (runProg 6 (evenMask 217) (s31841,get4 s31841 0) p31841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h10 h15 h64 h78 h79 h86 h90 h96 h104 h106 h114 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s31841 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,Z6853,(R u1 Z8 1)⟩,⟨Z1090,(R (R Z4774 u78 78) u106 106),(R Z7706 u104 104),Z1090⟩,⟨Z1995,(R (R Z5181 u86 86) u114 114),Z1995,Z1995⟩,⟨(R u53 Z2819 53),(R Z5838 u114 114),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3986 u78 78) u90 90),Z7212,(R u65 Z218 65)⟩,⟨Z1358,(R Z4875 u78 78),Z1358,Z1358⟩,⟨Z2267,(R Z5326 u90 90),Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z6224,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4188 u86 86),Z7379,(R Z514 u15 15)⟩,⟨(R u96 Z1530 96),(R (R Z4959 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,(R Z5466 u106 106),Z2402,Z2402⟩,⟨Z3254,Z6496,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z845 65),(R Z4572 u106 106),Z7523,(R u65 Z845 65)⟩,⟨Z1815,(R (R Z5048 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2582,Z5691,Z2582,Z2582⟩,⟨Z3534,Z6751,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z6881,(R u65 Z28 65)⟩,⟨Z1160,(R (R Z4797 u78 78) u90 90),Z7743,Z1160⟩,⟨(R Z2055 u56 56),(R Z5203 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z5974,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z281,(R (R Z4056 u15 15) u79 79),Z7254,Z281⟩,⟨Z1391,(R Z4903 u78 78),Z1391,Z1391⟩,⟨Z2316,(R Z5365 u90 90),Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z6308,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4260 u90 90),(R Z7428 u104 104),(R u4 Z555 4)⟩,⟨Z1592,(R (R Z4978 u15 15) u79 79),Z1592,Z1592⟩,⟨Z2438,(R Z5498 u114 114),Z2438,Z2438⟩,⟨Z3331,(R Z6546 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z926,Z4671,Z7568,Z926⟩,⟨(R u68 Z1854 68),(R Z5072 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z5730,Z2680,Z2680⟩,⟨Z3574,Z6779,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,Z6950,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4819 u78 78),Z7772,(R (R Z1207 u32 32) u56 56)⟩,⟨(R u10 Z2151 10),Z5234,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u57 Z2929 57),Z6042,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4102 u15 15) u79 79),Z7297,(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,(R Z5387 u90 90),Z2348,Z2348⟩,⟨Z3098,Z6358,Z3098,Z3098⟩⟩,⟨⟨Z618,Z4366,Z7456,Z618⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5009 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2462 64),(R Z5549 u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3380,Z6610,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4734 u15 15) u78 78) u79 79),Z7601,(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z5100 u86 86),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),(R Z5766 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,Z6798,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R Z7023 u104 104),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),(R Z4856 u78 78),Z7812,(R u121 Z1279 121)⟩,⟨Z2224,Z5297,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6176,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R Z4142 u86 86),Z7339,(R u10 (R u1 Z396 1) 10)⟩,⟨Z1496,(R (R (R Z4941 u15 15) u79 79) u90 90),Z1496,Z1496⟩,⟨Z2364,(R Z5410 u90 90),Z2364,Z2364⟩,⟨Z3158,Z6414,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z664 10),Z4482,Z7483,(R u10 Z664 10)⟩,⟨(R Z1734 u2 2),(R (R Z5027 u15 15) u79 79),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2493,Z5661,Z2493,Z2493⟩,⟨Z3456,Z6674,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4752 u78 78) u86 86) u90 90),(R Z7661 u104 104),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5147 u86 86),Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z5795,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3677,Z6831,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z6860,(R u1 Z13 1)⟩,⟨Z1101,(R Z4783 u78 78),(R Z7719 u104 104),Z1101⟩,⟨Z2018,(R Z5186 u86 86),Z2018,Z2018⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5852,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z243,(R Z4008 u78 78),Z7224,Z243⟩,⟨Z1370,(R Z4881 u78 78),Z1370,Z1370⟩,⟨Z2275,(R Z5337 u90 90),Z2275,Z2275⟩,⟨(R u57 Z3011 57),Z6246,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,Z4206,Z7392,Z523⟩,⟨Z1566,(R (R Z4964 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2407,Z5476,Z2407,Z2407⟩,⟨(R Z3260 u128 128),Z6502,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z864,Z4596,Z7528,Z864⟩,⟨(R u4 Z1822 4),(R (R Z5055 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z5706,Z2634,Z2634⟩,⟨Z3542,Z6761,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z6913,(R u65 Z32 65)⟩,⟨Z1166,(R Z4802 u78 78),Z7749,Z1166⟩,⟨(R u57 Z2089 57),Z5208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z5990,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z317,(R (R Z4064 u15 15) u79 79),Z7262,Z317⟩,⟨Z1398,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1398,Z1398⟩,⟨Z2322,(R Z5370 u90 90),Z2322,Z2322⟩,⟨Z3052,Z6318,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4292 u90 90) u114 114),(R Z7438 u104 104),(R u4 Z563 4)⟩,⟨(R u96 Z1633 96),(R (R Z4994 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2448,Z5507,Z2448,Z2448⟩,⟨Z3339,Z6554,Z3339,Z3339⟩⟩,⟨⟨Z942,(R Z4690 u114 114),Z7578,Z942⟩,⟨Z1871,(R (R Z5077 u86 86) u90 90),Z1871,Z1871⟩,⟨(R u120 Z2699 120),Z5745,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3579,Z6783,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,Z6978,(R u4 Z155 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4840 u78 78),(R Z7782 u104 104),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2193,Z5261,Z2193,Z2193⟩,⟨(R u121 Z2933 121),Z6060,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4116 u15 15) u79 79),Z7303,(R u4 Z353 4)⟩,⟨Z1469,(R (R Z4926 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2352,(R (R Z5391 u90 90) u114 114),Z2352,Z2352⟩,⟨Z3102,Z6370,Z3102,Z3102⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4382 u106 106),Z7461,(R (R Z646 u78 78) u79 79)⟩,⟨Z1680,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1680,Z1680⟩,⟨(R u64 Z2466 64),Z5565,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3412,(R Z6630 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4739 u15 15) u78 78) u79 79),Z7615,(R u4 Z986 4)⟩,⟨Z1925,(R (R Z5109 u86 86) u114 114),Z1925,Z1925⟩,⟨(R u117 Z2737 117),(R Z5772 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3620,Z6803,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,Z7175,(R u68 Z174 68)⟩,⟨(R u10 Z1294 10),(R (R Z4860 u78 78) u106 106),(R Z7833 u104 104),(R u10 Z1294 10)⟩,⟨Z2236,Z5311,Z2236,Z2236⟩,⟨(R u57 Z2949 57),Z6192,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4151 u86 86) u106 106),Z7349,(R u65 Z428 65)⟩,⟨Z1500,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1500,Z1500⟩,⟨Z2368,(R Z5417 u90 90),Z2368,Z2368⟩,⟨Z3204,Z6424,Z3204,Z3204⟩⟩,⟨⟨(R u10 Z671 10),Z4506,Z7496,(R u10 Z671 10)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5031 u15 15) u79 79),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z5666 u106 106) u114 114),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3475,Z6692,Z3475,Z3475⟩⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z4758 u78 78) u86 86) u106 106),(R Z7675 u104 104),(R u53 Z1030 53)⟩,⟨(R Z1971 u104 104),(R (R Z5152 u86 86) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2758 53),(R Z5805 u114 114),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3691,Z6839,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3739,Z6866,(R (R u1 Z18 1) u2 2)⟩,⟨Z1137,(R (R Z4788 u78 78) u90 90),Z7733,Z1137⟩,⟨(R Z2024 u104 104),(R Z5193 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2843 117),Z5867,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u2 2),(R (R Z4028 u78 78) u114 114),Z7239,(R Z250 u2 2)⟩,⟨Z1377,(R (R Z4889 u78 78) u114 114),Z1377,Z1377⟩,⟨Z2287,(R (R Z5353 u90 90) u106 106),Z2287,Z2287⟩,⟨(R u57 Z3015 57),(R Z6270 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4230 u114 114),Z7400,(R Z541 u79 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2415,Z5481,Z2415,Z2415⟩,⟨(R u64 Z3267 64),Z6518,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z887 u2 2),Z4620,Z7534,(R Z887 u2 2)⟩,⟨(R u4 Z1831 4),(R Z5059 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R Z5715 u106 106),Z2649,Z2649⟩,⟨Z3547,Z6768,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3805,Z6922,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,(R Z4806 u78 78),(R Z7756 u104 104),Z1177⟩,⟨(R u121 Z2125 121),Z5220,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z6000,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4080 u15 15) u79 79),(R Z7279 u104 104),(R Z332 u79 79)⟩,⟨(R Z1419 u32 32),(R (R (R Z4912 u15 15) u79 79) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2330,(R (R Z5374 u90 90) u106 106),Z2330,Z2330⟩,⟨(R u64 Z3070 64),Z6333,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4311 u90 90),Z7444,(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2452 u79 79),Z5529,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3353,Z6570,Z3353,Z3353⟩⟩,⟨⟨Z961,Z4704,Z7585,Z961⟩,⟨(R u53 Z1891 53),(R (R Z5081 u86 86) u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2716 u114 114),(R Z5756 u106 106),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3585,(R Z6787 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R Z6995 u104 104),(R u68 Z161 68)⟩,⟨Z1235,(R Z4844 u78 78),Z7791,Z1235⟩,⟨Z2198,(R (R Z5271 u106 106) u114 114),Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z6074,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4122 u86 86),Z7316,(R u68 Z371 68)⟩,⟨Z1473,(R (R Z4930 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2356,(R (R Z5397 u90 90) u114 114),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6380 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4402,(R Z7468 u104 104),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),(R Z5574 u114 114),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3424,Z6644,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4743 u15 15) u78 78) u79 79),Z7640,(R u68 Z999 68)⟩,⟨Z1939,(R (R Z5128 u86 86) u106 106),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R (R Z5778 u106 106) u114 114),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,Z6820,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3889,Z7191,(R u1 Z186 1)⟩,⟨(R u10 Z1305 10),(R (R Z4865 u78 78) u106 106),Z7846,(R u10 Z1305 10)⟩,⟨Z2240,(R Z5316 u90 90),Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z6200,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z450 10),(R Z4170 u86 86),Z7357,(R u10 Z450 10)⟩,⟨Z1508,(R (R (R Z4950 u15 15) u79 79) u90 90),Z1508,Z1508⟩,⟨Z2388,Z5429,Z2388,Z2388⟩,⟨(R Z3208 u128 128),Z6434,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4546,Z7508,(R Z780 u15 15)⟩,⟨Z1793,(R (R Z5037 u15 15) u79 79),Z1793,Z1793⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5671 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z6719,Z3498,Z3498⟩⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z4762 u78 78) u86 86) u114 114),Z7694,(R u117 Z1062 117)⟩,⟨Z1975,(R Z5163 u86 86),Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z5818,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3710,Z6843,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z6874,(R u65 Z24 65)⟩,⟨Z1153,(R (R Z4792 u78 78) u90 90),Z7737,Z1153⟩,⟨Z2029,(R (R Z5198 u90 90) u106 106),Z2029,Z2029⟩,⟨(R u117 Z2847 117),Z5954,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4048 u78 78),Z7248,(R (R Z275 u78 78) u86 86)⟩,⟨Z1386,(R Z4896 u78 78),Z1386,Z1386⟩,⟨(R Z2292 u106 106),(R (R Z5357 u90 90) u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3029 121),Z6296,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z546,Z4248,Z7414,Z546⟩,⟨(R u96 Z1584 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2430,Z5493,Z2430,Z2430⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6536,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4644,Z7543,(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),(R Z5064 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z5723,Z2665,Z2665⟩,⟨Z3563,Z6774,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,Z6934,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z4811 u78 78),Z7761,Z1181⟩,⟨Z2138,Z5228,Z2138,Z2138⟩,⟨(R u57 Z2925 57),Z6014,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4092 u15 15) u79 79),Z7293,(R u4 Z339 4)⟩,⟨(R u96 Z1427 96),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2344,(R (R Z5379 u90 90) u106 106),Z2344,Z2344⟩,⟨Z3086,Z6340,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z592 68),Z4340,Z7450,(R u68 Z592 68)⟩,⟨(R u96 Z1646 96),(R (R Z5004 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2457 64),Z5539,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨Z968,Z4728,Z7594,Z968⟩,⟨(R u117 Z1907 117),(R Z5088 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),(R Z5761 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,Z6791,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,Z7009,(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),(R Z4850 u78 78),Z7799,(R u57 Z1254 57)⟩,⟨Z2219,Z5283,Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z6090,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4128 u86 86) u90 90),Z7328,Z387⟩,⟨Z1481,(R (R Z4936 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2360,(R (R Z5405 u90 90) u114 114),Z2360,Z2360⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6402,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u10 Z658 10),Z4418,(R Z7475 u104 104),(R u10 Z658 10)⟩,⟨Z1720,(R (R Z5022 u15 15) u79 79),Z1720,Z1720⟩,⟨(R u64 Z2474 64),Z5585,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3430,(R Z6662 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4748 u15 15) u78 78) u79 79),Z7649,(R u68 Z1008 68)⟩,⟨Z1948,(R Z5137 u86 86),Z1948,Z1948⟩,⟨(R u117 Z2745 117),(R Z5787 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3651,Z6825,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z3974 u15 15) u78 78) u79 79),Z7199,(R u65 Z208 65)⟩,⟨Z1347,(R (R Z4870 u78 78) u114 114),Z1347,Z1347⟩,⟨Z2245,(R Z5320 u90 90),Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R Z6212 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),(R Z4182 u86 86),Z7365,(R u10 (R Z462 u2 2) 10)⟩,⟨Z1518,(R (R Z4955 u15 15) u79 79),Z1518,Z1518⟩,⟨(R Z2398 u78 78),Z5452,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3219 64),(R Z6470 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4563 u106 106),Z7517,(R u96 Z804 96)⟩,⟨Z1805,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5680,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z6726,Z3505,Z3505⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4767 u78 78) u86 86),Z7700,(R u117 Z1069 117)⟩,⟨Z1984,(R Z5171 u86 86),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z5830,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3719,Z6849,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z6854,(R u1 Z9 1)⟩,⟨Z1093,(R Z4775 u78 78),Z7709,Z1093⟩,⟨Z2001,(R (R Z5182 u86 86) u114 114),Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R Z5842 u114 114),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3987 u78 78) u90 90),Z7217,(R u65 Z219 65)⟩,⟨Z1363,(R Z4876 u78 78),Z1363,Z1363⟩,⟨Z2268,(R Z5331 u90 90),Z2268,Z2268⟩,⟨(R u57 Z3002 57),Z6234,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4190 u90 90),(R Z7384 u104 104),(R Z515 u15 15)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z4960 u15 15) u79 79) u114 114),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2403,(R Z5470 u106 106),Z2403,Z2403⟩,⟨Z3257,Z6497,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z849 65),(R Z4584 u106 106),(R Z7525 u104 104),(R u65 Z849 65)⟩,⟨Z1816,(R (R Z5049 u15 15) u79 79),Z1816,Z1816⟩,⟨Z2585,Z5700,Z2585,Z2585⟩,⟨Z3538,Z6755,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z6904,(R u65 Z29 65)⟩,⟨Z1161,(R (R Z4798 u78 78) u90 90),Z7744,Z1161⟩,⟨(R Z2056 u56 56),(R Z5205 u90 90),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 Z2907 120) u128 128),Z5978,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4058 u15 15) u79 79) u90 90),(R Z7259 u104 104),(R Z302 u15 15)⟩,⟨Z1392,(R (R (R Z4904 u15 15) u79 79) u86 86),Z1392,Z1392⟩,⟨Z2318,(R Z5366 u90 90),Z2318,Z2318⟩,⟨(R u121 Z3040 121),Z6310,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R Z4266 u90 90),Z7430,(R u10 (R u4 Z557 4) 10)⟩,⟨Z1594,(R (R Z4991 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2439,Z5501,Z2439,Z2439⟩,⟨Z3333,(R Z6548 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z935,(R Z4674 u114 114),Z7569,Z935⟩,⟨(R u68 Z1859 68),(R (R Z5073 u86 86) u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z5731,Z2690,Z2690⟩,⟨Z3575,Z6780,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,Z6961,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4823 u78 78),Z7773,(R (R Z1208 u32 32) u56 56)⟩,⟨(R u10 Z2154 10),(R Z5248 u106 106),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u121 Z2930 121),Z6046,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4104 u15 15) u79 79),Z7298,(R u4 Z347 4)⟩,⟨(R Z1444 u90 90),(R (R Z4922 u15 15) u79 79),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2349,(R Z5388 u90 90),Z2349,Z2349⟩,⟨(R Z3099 u128 128),Z6362,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4368,Z7457,(R Z620 u15 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5010 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2463,Z5557,Z2463,Z2463⟩,⟨Z3382,Z6614,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z4735 u15 15) u78 78) u79 79) u90 90),Z7602,(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z5101 u86 86),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),(R Z5767 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,(R Z6800 u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,Z7028,(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),(R Z4857 u78 78),(R Z7819 u104 104),(R u121 Z1280 121)⟩,⟨Z2228,(R Z5301 u114 114),Z2228,Z2228⟩,⟨Z2946,Z6178,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R Z4143 u86 86),Z7340,(R u1 Z398 1)⟩,⟨Z1497,(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),Z1497,Z1497⟩,⟨Z2365,(R Z5411 u90 90),Z2365,Z2365⟩,⟨(R u64 Z3174 64),Z6416,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u10 Z665 10),(R Z4490 u114 114),Z7484,(R u10 Z665 10)⟩,⟨(R Z1760 u106 106),(R (R Z5028 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5663 u106 106),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3470,Z6678,Z3470,Z3470⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4753 u78 78) u86 86),Z7663,(R u68 Z1016 68)⟩,⟨Z1968,(R (R Z5149 u86 86) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z5796 u114 114),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3686,(R Z6833 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R Z6863 u104 104),(R u1 Z14 1)⟩,⟨Z1129,(R (R Z4784 u78 78) u90 90),(R Z7720 u104 104),Z1129⟩,⟨Z2021,(R Z5190 u86 86),Z2021,Z2021⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z5855 u114 114),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z244,(R (R Z4012 u78 78) u106 106),Z7234,Z244⟩,⟨Z1373,(R Z4882 u78 78),Z1373,Z1373⟩,⟨Z2276,(R Z5338 u90 90),Z2276,Z2276⟩,⟨(R u57 Z3012 57),Z6250,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z529,(R Z4214 u106 106),Z7393,Z529⟩,⟨Z1568,(R (R Z4965 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2409,Z5478,Z2409,Z2409⟩,⟨(R Z3261 u128 128),Z6508,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z879,(R Z4598 u114 114),Z7531,Z879⟩,⟨(R u4 Z1825 4),(R (R Z5056 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z5707,Z2635,Z2635⟩,⟨Z3543,Z6764,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z6914,(R u65 Z33 65)⟩,⟨Z1167,(R (R Z4803 u78 78) u106 106),Z7751,Z1167⟩,⟨(R u57 Z2095 57),Z5213,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z5994,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4066 u15 15) u79 79),Z7263,(R Z328 u79 79)⟩,⟨Z1409,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1409,Z1409⟩,⟨Z2323,(R Z5371 u90 90),Z2323,Z2323⟩,⟨(R u64 Z3059 64),Z6322,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4294 u90 90),Z7439,(R u4 Z564 4)⟩,⟨(R u96 Z1634 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2449 u79 79),Z5508,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3341,Z6556,Z3341,Z3341⟩⟩,⟨⟨Z952,(R Z4692 u114 114),Z7579,Z952⟩,⟨(R u53 Z1874 53),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z5752,Z2700,Z2700⟩,⟨Z3581,Z6784,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3859,Z6982,(R u4 (R Z158 u2 2) 4)⟩,⟨(R u120 Z1218 120),(R Z4841 u78 78),(R Z7783 u104 104),(R u120 Z1218 120)⟩,⟨Z2194,Z5266,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z6062,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4118 u15 15) u79 79),Z7304,(R u68 Z361 68)⟩,⟨Z1470,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1470,Z1470⟩,⟨Z2353,(R Z5392 u90 90),Z2353,Z2353⟩,⟨(R Z3103 u128 128),Z6372,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4388,(R Z7462 u104 104),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,(R Z5566 u114 114),Z2467,Z2467⟩,⟨Z3413,Z6634,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R Z7619 u104 104),(R u4 Z987 4)⟩,⟨Z1935,(R Z5112 u86 86),Z1935,Z1935⟩,⟨(R u117 Z2738 117),(R Z5773 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3629,Z6809,Z3629,Z3629⟩⟩⟩,⟨⟨⟨Z175,Z3884,Z7179,Z175⟩,⟨Z1299,(R (R Z4861 u78 78) u106 106),(R Z7834 u104 104),Z1299⟩,⟨Z2237,Z5312,Z2237,Z2237⟩,⟨(R u57 Z2950 57),Z6194,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4163 u86 86),Z7350,(R u65 Z430 65)⟩,⟨Z1505,(R (R (R (R Z4946 u15 15) u79 79) u90 90) u114 114),Z1505,Z1505⟩,⟨Z2376,Z5424,Z2376,Z2376⟩,⟨(R Z3205 u128 128),(R Z6426 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z676,Z4508,Z7498,Z676⟩,⟨Z1765,(R (R Z5033 u15 15) u79 79),Z1765,Z1765⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5667 u106 106),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3489,Z6694,Z3489,Z3489⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4759 u78 78) u86 86),Z7688,(R u53 Z1032 53)⟩,⟨(R Z1972 u104 104),(R (R Z5154 u86 86) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2759 53),Z5814,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3692,Z6840,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z6869 u104 104),(R u65 Z20 65)⟩,⟨Z1139,(R (R (R Z4789 u78 78) u90 90) u106 106),Z7734,Z1139⟩,⟨(R Z2026 u104 104),(R Z5194 u90 90),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2844 117),Z5868,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z251 u2 2),(R Z4032 u78 78),(R Z7242 u104 104),(R Z251 u2 2)⟩,⟨Z1378,(R (R Z4891 u78 78) u114 114),Z1378,Z1378⟩,⟨(R Z2289 u106 106),(R Z5354 u90 90),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3026 121),Z6278,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z543,(R Z4232 u114 114),Z7402,Z543⟩,⟨(R u96 Z1580 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2418,Z5487,Z2418,Z2418⟩,⟨(R u64 Z3270 64),Z6520,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z888 u2 2),(R Z4626 u114 114),Z7535,(R Z888 u2 2)⟩,⟨(R u4 Z1833 4),(R Z5061 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z5716 u106 106),Z2658,Z2658⟩,⟨Z3548,Z6769,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,Z6923,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1178,(R (R Z4807 u78 78) u114 114),(R Z7757 u104 104),Z1178⟩,⟨(R u121 Z2126 121),Z5224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z6002,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7280 u104 104),(R Z333 u79 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z4913 u15 15) u79 79) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2334,(R (R Z5375 u90 90) u106 106),Z2334,Z2334⟩,⟨(R u64 Z3071 64),Z6334,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4316,(R Z7447 u104 104),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2453 u79 79),Z5530,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3355,(R Z6578 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z964,Z4706,Z7588,Z964⟩,⟨(R u117 Z1900 117),(R (R Z5083 u86 86) u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),(R Z5758 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,Z6788,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z6997,(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),(R Z4846 u78 78),Z7792,(R u57 Z1239 57)⟩,⟨Z2207,(R Z5275 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R Z6078 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4124 u86 86),Z7317,(R u68 Z372 68)⟩,⟨Z1474,(R (R Z4932 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2357,(R Z5398 u90 90),Z2357,Z2357⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6382,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u10 Z653 10),Z4404,Z7470,(R u10 Z653 10)⟩,⟨(R u65 Z1700 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),(R Z5575 u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3425,(R Z6654 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R Z7646 u104 104),(R u68 Z1002 68)⟩,⟨Z1942,(R Z5130 u86 86),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z5781 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,Z6821,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3890,Z7193,(R u65 Z202 65)⟩,⟨Z1310,(R (R Z4866 u78 78) u106 106),Z7849,Z1310⟩,⟨Z2241,(R (R Z5317 u90 90) u106 106),Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z6202,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z456 10),(R Z4171 u86 86),Z7358,(R u10 Z456 10)⟩,⟨Z1509,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1509,Z1509⟩,⟨(R Z2395 u106 106),Z5430,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3209,Z6450,Z3209,Z3209⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4548,Z7509,(R (R Z783 u15 15) u32 32)⟩,⟨Z1796,(R (R Z5039 u15 15) u79 79),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5675,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3500,Z6721,Z3500,Z3500⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z4763 u78 78) u86 86),Z7695,(R u117 Z1064 117)⟩,⟨(R Z1976 u104 104),(R Z5165 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2763 53),Z5821,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3712,Z6844,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z6875,(R u65 Z25 65)⟩,⟨Z1155,(R (R (R Z4793 u78 78) u90 90) u114 114),Z7738,Z1155⟩,⟨Z2032,(R Z5199 u90 90),Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z5962,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4050 u15 15) u79 79) u86 86),Z7250,(R Z277 u86 86)⟩,⟨Z1388,(R Z4897 u78 78),Z1388,Z1388⟩,⟨Z2293,(R Z5358 u90 90),Z2293,Z2293⟩,⟨(R u121 Z3036 121),Z6298,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z4250,Z7419,(R u10 (R u4 Z548 4) 10)⟩,⟨(R u96 Z1586 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2432,(R Z5494 u114 114),Z2432,Z2432⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6538,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4650 u114 114),Z7549,(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u4 Z1838 4),(R Z5065 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z5724,Z2666,Z2666⟩,⟨Z3566,Z6775,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R Z6940 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z4812 u78 78),Z7766,Z1182⟩,⟨Z2141,(R Z5229 u114 114),Z2141,Z2141⟩,⟨(R u57 Z2926 57),Z6018,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4096 u15 15) u79 79),Z7294,(R u4 Z340 4)⟩,⟨Z1429,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1429,Z1429⟩,⟨Z2345,(R (R Z5380 u90 90) u106 106),Z2345,Z2345⟩,⟨Z3087,Z6342,Z3087,Z3087⟩⟩,⟨⟨(R Z595 u74 74),Z4344,Z7453,(R Z595 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,Z5540,Z2459,Z2459⟩,⟨Z3375,Z6594,Z3375,Z3375⟩⟩,⟨⟨Z969,Z4730,Z7597,Z969⟩,⟨(R u117 Z1909 117),(R Z5090 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),(R (R Z5762 u106 106) u114 114),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,Z6793,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R Z7010 u104 104),(R u68 Z166 68)⟩,⟨(R u121 Z1274 121),(R Z4851 u78 78),Z7800,(R u121 Z1274 121)⟩,⟨Z2220,Z5291,Z2220,Z2220⟩,⟨(R u121 Z2942 121),Z6092,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4132 u86 86),Z7333,(R u10 (R u1 Z389 1) 10)⟩,⟨Z1487,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1487,Z1487⟩,⟨Z2361,(R (R Z5406 u90 90) u114 114),Z2361,Z2361⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6406,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u10 Z659 10),Z4420,(R Z7476 u104 104),(R u10 Z659 10)⟩,⟨Z1724,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1724,Z1724⟩,⟨Z2481,Z5586,Z2481,Z2481⟩,⟨Z3441,(R Z6664 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4749 u15 15) u78 78) u79 79),Z7652,(R u68 Z1010 68)⟩,⟨Z1949,(R (R Z5138 u86 86) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2747 117),(R Z5788 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3671,Z6826,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7205,(R u65 Z212 65)⟩,⟨Z1348,(R Z4871 u78 78),Z1348,Z1348⟩,⟨Z2248,(R Z5322 u90 90),Z2248,Z2248⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6214,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),(R Z4184 u86 86),Z7366,(R u10 (R Z464 u2 2) 10)⟩,⟨Z1519,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1519,Z1519⟩,⟨(R (R Z2399 u78 78) u106 106),Z5453,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3220 64),Z6478,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4566 u106 106) u114 114),Z7518,(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1808,Z1808⟩,⟨Z2576,Z5684,Z2576,Z2576⟩,⟨Z3527,Z6727,Z3527,Z3527⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z4768 u78 78) u90 90),Z7701,(R Z1070 u86 86)⟩,⟨Z1985,(R Z5173 u86 86),Z1985,Z1985⟩,⟨Z2806,Z5831,Z2806,Z2806⟩,⟨Z3721,(R Z6850 u104 104),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3730,Z6858,(R u1 Z11 1)⟩,⟨Z1098,(R (R Z4778 u78 78) u114 114),Z7715,Z1098⟩,⟨Z2014,(R Z5184 u86 86),Z2014,Z2014⟩,⟨(R u53 Z2821 53),Z5845,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R (R Z3988 u78 78) u90 90),(R Z7221 u104 104),Z225⟩,⟨Z1364,(R (R Z4877 u78 78) u114 114),Z1364,Z1364⟩,⟨Z2273,(R Z5332 u90 90),Z2273,Z2273⟩,⟨(R u57 Z3003 57),Z6238,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4198,(R Z7385 u104 104),Z517⟩,⟨Z1553,(R (R Z4961 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2404,(R Z5471 u106 106),Z2404,Z2404⟩,⟨(R Z3258 u128 128),Z6498,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4586 u106 106),Z7526,(R u65 Z854 65)⟩,⟨Z1817,(R (R Z5050 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2613,Z5701,Z2613,Z2613⟩,⟨Z3539,Z6759,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z6907,(R u65 Z30 65)⟩,⟨Z1163,(R Z4799 u78 78),Z7745,Z1163⟩,⟨Z2083,(R Z5206 u90 90),Z2083,Z2083⟩,⟨(R u120 (R Z2908 u104 104) 120),Z5982,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4060 u15 15) u79 79) u90 90),Z7260,(R Z303 u15 15)⟩,⟨Z1393,(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),Z1393,Z1393⟩,⟨Z2319,(R (R Z5367 u90 90) u114 114),Z2319,Z2319⟩,⟨(R u121 Z3041 121),Z6312,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R Z4268 u90 90),Z7431,(R u10 (R u4 Z560 4) 10)⟩,⟨Z1597,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1597,Z1597⟩,⟨Z2441,Z5502,Z2441,Z2441⟩,⟨Z3335,Z6550,Z3335,Z3335⟩⟩,⟨⟨Z938,(R Z4686 u114 114),Z7574,Z938⟩,⟨(R u68 Z1860 68),(R (R Z5074 u86 86) u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2697 120),Z5737,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3577,Z6781,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,Z6967,(R u4 Z152 4)⟩,⟨(R u96 Z1213 96),(R Z4825 u78 78),Z7778,(R u96 Z1213 96)⟩,⟨Z2157,Z5249,Z2157,Z2157⟩,⟨(R u121 Z2931 121),Z6052,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4112 u15 15) u79 79),(R Z7301 u104 104),(R u4 Z351 4)⟩,⟨Z1447,(R (R Z4923 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2350,(R Z5389 u90 90),Z2350,Z2350⟩,⟨(R Z3100 u128 128),Z6364,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z644,Z4374,Z7458,Z644⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5011 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z5560 u114 114),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3385,Z6618,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4736 u15 15) u78 78) u79 79),Z7603,(R u4 Z982 4)⟩,⟨Z1919,(R Z5107 u86 86),Z1919,Z1919⟩,⟨(R u53 Z2735 53),(R (R Z5768 u106 106) u114 114),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3611,Z6801,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,Z7031,(R u68 Z172 68)⟩,⟨(R Z1282 u90 90),(R Z4858 u78 78),Z7824,(R Z1282 u90 90)⟩,⟨Z2233,Z5305,Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6184,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4147 u86 86),Z7343,(R u65 Z424 65)⟩,⟨Z1498,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1498,Z1498⟩,⟨Z2366,(R Z5415 u90 90),Z2366,Z2366⟩,⟨Z3183,Z6418,Z3183,Z3183⟩⟩,⟨⟨(R u10 Z669 10),(R Z4491 u114 114),Z7491,(R u10 Z669 10)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5029 u15 15) u79 79),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2502 u104 104),(R Z5664 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3471,Z6682,Z3471,Z3471⟩⟩,⟨⟨Z1023,(R (R Z4756 u78 78) u86 86),Z7670,Z1023⟩,⟨Z1969,(R (R Z5150 u86 86) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z5800,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3689,Z6835,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z6864,(R u1 Z15 1)⟩,⟨Z1134,(R (R Z4785 u78 78) u90 90),Z7724,Z1134⟩,⟨Z2022,(R Z5191 u86 86),Z2022,Z2022⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z5856 u114 114),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z248,(R Z4016 u78 78),Z7235,Z248⟩,⟨Z1374,(R (R Z4883 u78 78) u114 114),Z1374,Z1374⟩,⟨Z2278,(R Z5339 u90 90),Z2278,Z2278⟩,⟨(R u57 Z3013 57),Z6254,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z535,(R Z4216 u106 106),Z7398,Z535⟩,⟨Z1571,(R (R Z4967 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2412,Z5479,Z2412,Z2412⟩,⟨Z3263,(R Z6510 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z882,(R Z4600 u114 114),Z7532,Z882⟩,⟨(R u4 Z1827 4),(R (R Z5057 u86 86) u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2636,(R Z5708 u106 106),Z2636,Z2636⟩,⟨Z3545,Z6766,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,Z6917,(R u65 Z34 65)⟩,⟨Z1174,(R Z4804 u78 78),(R Z7754 u104 104),Z1174⟩,⟨(R u121 Z2121 121),Z5215,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),Z5998,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4068 u15 15) u79 79),Z7269,(R Z329 u79 79)⟩,⟨(R Z1415 u32 32),(R (R (R Z4910 u15 15) u79 79) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2325,(R Z5372 u90 90),Z2325,Z2325⟩,⟨Z3061,(R Z6326 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z566 4),(R Z4296 u90 90),Z7440,(R u4 Z566 4)⟩,⟨(R u96 Z1635 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2450 u79 79),Z5524,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,Z6560,Z3351,Z3351⟩⟩,⟨⟨Z954,Z4700,(R Z7582 u104 104),Z954⟩,⟨(R u53 Z1879 53),(R (R Z5079 u86 86) u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2709 120),(R Z5754 u106 106),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3582,Z6785,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3860,Z6989,(R u68 Z159 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4842 u78 78),Z7788,(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2195,(R Z5268 u106 106),Z2195,Z2195⟩,⟨(R u121 Z2935 121),Z6064,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4119 u15 15) u79 79),Z7309,(R u68 Z365 68)⟩,⟨Z1471,(R (R Z4928 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2354,(R Z5394 u90 90),Z2354,Z2354⟩,⟨(R Z3104 u128 128),Z6376,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4398 u114 114),Z7464,(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),Z5570,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3417,Z6638,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z7623,(R u4 Z989 4)⟩,⟨Z1936,(R Z5113 u86 86),Z1936,Z1936⟩,⟨(R u117 Z2739 117),(R (R Z5774 u106 106) u114 114),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,Z6814,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,Z7184,(R u1 Z176 1)⟩,⟨(R u10 Z1300 10),(R (R (R Z4862 u78 78) u106 106) u114 114),(R Z7837 u104 104),(R u10 Z1300 10)⟩,⟨Z2238,(R Z5313 u90 90),Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z6196,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4164 u86 86),Z7353,(R u65 Z431 65)⟩,⟨Z1506,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1506,Z1506⟩,⟨Z2377,(R Z5425 u114 114),Z2377,Z2377⟩,⟨(R Z3206 u128 128),(R Z6428 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z758,Z4510,Z7503,Z758⟩,⟨Z1782,(R (R Z5034 u15 15) u79 79),Z1782,Z1782⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5669 u106 106),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3493,Z6716,Z3493,Z3493⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4760 u78 78) u86 86),Z7692,(R u53 Z1038 53)⟩,⟨(R Z1973 u104 104),(R (R Z5156 u86 86) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2760 53),Z5816,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3696,Z6841,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z6870 u104 104),(R u65 Z21 65)⟩,⟨Z1146,(R (R Z4790 u78 78) u90 90),(R Z7735 u104 104),Z1146⟩,⟨(R Z2027 u104 104),(R Z5196 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2845 117),Z5872,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u2 2),(R Z4044 u78 78),Z7244,(R Z254 u2 2)⟩,⟨Z1379,(R (R Z4892 u78 78) u114 114),Z1379,Z1379⟩,⟨(R Z2290 u106 106),(R Z5355 u90 90),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),Z6280,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4244,Z7407,(R Z544 u79 79)⟩,⟨(R u96 Z1581 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2428,(R Z5488 u114 114),Z2428,Z2428⟩,⟨(R u64 Z3276 64),Z6533,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4628 u114 114),Z7536,(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1834 4),(R Z5062 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z5717,Z2660,Z2660⟩,⟨Z3550,Z6770,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3808,Z6927,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R Z4808 u78 78),Z7759,Z1179⟩,⟨(R u121 Z2128 121),(R Z5225 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),(R Z6006 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R (R (R Z4084 u15 15) u79 79) u106 106),Z7283,Z334⟩,⟨(R u96 Z1425 96),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2336,(R (R (R Z5376 u90 90) u106 106) u114 114),Z2336,Z2336⟩,⟨Z3072,Z6336,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z589 68),Z4328,Z7448,(R u68 Z589 68)⟩,⟨(R u96 Z1643 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z5531,Z2454,Z2454⟩,⟨Z3357,Z6582,Z3357,Z3357⟩⟩,⟨⟨Z966,Z4708,(R Z7591 u104 104),Z966⟩,⟨(R u117 Z1903 117),(R (R Z5085 u86 86) u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),(R Z5759 u106 106),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3587,Z6789,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,Z6998,(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),(R Z4847 u78 78),Z7794,(R u57 Z1242 57)⟩,⟨Z2210,(R Z5276 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6082,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4126 u86 86) u90 90),Z7322,(R u68 Z377 68)⟩,⟨Z1476,(R (R Z4934 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2358,(R Z5401 u90 90),Z2358,Z2358⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6386,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,Z4414,Z7471,Z654⟩,⟨Z1706,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1706,Z1706⟩,⟨Z2472,(R Z5576 u114 114),Z2472,Z2472⟩,⟨Z3427,(R Z6658 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z7647,(R u68 Z1004 68)⟩,⟨Z1944,(R Z5133 u86 86),Z1944,Z1944⟩,⟨(R u117 Z2743 117),(R Z5782 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3645,(R Z6823 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3891,Z7197,(R u65 Z206 65)⟩,⟨Z1341,(R (R Z4867 u78 78) u106 106),Z1341,Z1341⟩,⟨Z2242,(R Z5318 u90 90),Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z6206,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z459 10),(R Z4172 u86 86),Z7359,(R u10 Z459 10)⟩,⟨Z1510,(R (R Z4952 u15 15) u79 79),Z1510,Z1510⟩,⟨(R (R Z2396 u78 78) u106 106),Z5449,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3211,Z6454,Z3211,Z3211⟩⟩,⟨⟨(R Z784 u32 32),Z4552,Z7512,(R Z784 u32 32)⟩,⟨Z1797,(R (R Z5040 u15 15) u79 79),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5677,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z6722,Z3501,Z3501⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4765 u78 78) u86 86),Z7697,(R u117 Z1065 117)⟩,⟨Z1977,(R Z5169 u86 86),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5822,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3713,Z6845,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z6878,(R u65 Z26 65)⟩,⟨Z1156,(R (R Z4794 u78 78) u90 90),Z7739,Z1156⟩,⟨Z2052,(R Z5200 u90 90),Z2052,Z2052⟩,⟨(R u120 Z2892 120),Z5966,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7252,(R (R Z279 u78 78) u86 86)⟩,⟨Z1389,(R Z4901 u78 78),Z1389,Z1389⟩,⟨(R Z2294 u106 106),(R Z5362 u90 90),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),Z6302,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4252,Z7420,(R u4 Z551 4)⟩,⟨(R u96 Z1588 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2433,(R Z5496 u114 114),Z2433,Z2433⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6542,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4652 u114 114),(R Z7554 u104 104),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u68 Z1848 68),(R Z5066 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z5725,Z2668,Z2668⟩,⟨Z3568,Z6776,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,Z6942,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1203 u32 32),(R Z4815 u78 78),Z7769,(R Z1203 u32 32)⟩,⟨Z2147,Z5232,Z2147,Z2147⟩,⟨(R u57 Z2927 57),Z6022,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7295,(R u4 Z341 4)⟩,⟨Z1430,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1430,Z1430⟩,⟨Z2346,(R (R Z5381 u90 90) u106 106),Z2346,Z2346⟩,⟨Z3092,Z6350,Z3092,Z3092⟩⟩,⟨⟨Z599,Z4352,Z7454,Z599⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5006 u15 15) u79 79) u114 114),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 Z2460 64),(R Z5544 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3376,Z6602,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z973 4),Z4732,(R Z7599 u104 104),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R (R Z5092 u86 86) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),(R Z5763 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z6796,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,Z7013,(R u68 Z168 68)⟩,⟨(R u121 Z1276 121),(R (R Z4853 u78 78) u114 114),(R Z7805 u104 104),(R u121 Z1276 121)⟩,⟨Z2221,(R Z5292 u114 114),Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z6170,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4134 u86 86),Z7334,(R u10 (R u1 Z392 1) 10)⟩,⟨Z1490,(R (R (R Z4938 u15 15) u79 79) u90 90),Z1490,Z1490⟩,⟨Z2362,(R (R Z5407 u90 90) u114 114),Z2362,Z2362⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6410,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z660,(R Z4474 u106 106),Z7479,Z660⟩,⟨Z1726,(R (R Z5024 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2484,Z5656,Z2484,Z2484⟩,⟨Z3446,(R Z6666 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4750 u15 15) u78 78) u79 79),Z7656,(R u68 Z1012 68)⟩,⟨Z1955,(R Z5140 u86 86),Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z5789,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3674,Z6829,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z3978 u78 78) u86 86),Z7206,(R u65 Z213 65)⟩,⟨Z1349,(R Z4873 u78 78),Z1349,Z1349⟩,⟨Z2254,(R Z5324 u90 90),Z2254,Z2254⟩,⟨Z2999,Z6218,Z2999,Z2999⟩⟩,⟨⟨(R u10 (R Z466 u2 2) 10),(R Z4186 u86 86),Z7367,(R u10 (R Z466 u2 2) 10)⟩,⟨Z1520,(R (R Z4957 u15 15) u79 79),Z1520,Z1520⟩,⟨(R (R Z2400 u78 78) u106 106),Z5462,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3221 64),Z6493,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4568 u106 106) u114 114),Z7519,(R u1 Z814 1)⟩,⟨Z1813,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1813,Z1813⟩,⟨Z2579,Z5685,Z2579,Z2579⟩,⟨Z3530,Z6728,Z3530,Z3530⟩⟩,⟨⟨Z1087,(R Z4769 u78 78),Z7702,Z1087⟩,⟨Z1986,(R Z5176 u86 86),Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z5835,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3725,Z6851,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z6859,(R u1 Z12 1)⟩,⟨Z1100,(R Z4782 u78 78),(R Z7718 u104 104),Z1100⟩,⟨Z2016,(R Z5185 u86 86),Z2016,Z2016⟩,⟨(R u53 Z2822 53),Z5846,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4004 u78 78),Z7223,Z228⟩,⟨Z1367,(R Z4880 u78 78),Z1367,Z1367⟩,⟨Z2274,(R Z5333 u90 90),Z2274,Z2274⟩,⟨(R u57 Z3010 57),Z6242,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4200,Z7388,(R Z518 u15 15)⟩,⟨Z1564,(R (R Z4963 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2406,(R Z5472 u106 106),Z2406,Z2406⟩,⟨(R Z3259 u128 128),Z6500,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z859,(R Z4588 u106 106),Z7527,Z859⟩,⟨Z1818,(R (R Z5054 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2623,Z5705,Z2623,Z2623⟩,⟨Z3540,Z6760,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6910,(R u65 Z31 65)⟩,⟨Z1165,(R Z4801 u78 78),(R Z7748 u104 104),Z1165⟩,⟨(R u57 Z2086 57),(R Z5207 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z5986,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4062 u15 15) u79 79),Z7261,(R Z306 u15 15)⟩,⟨Z1394,(R (R (R Z4906 u15 15) u79 79) u86 86),Z1394,Z1394⟩,⟨Z2320,(R Z5368 u90 90),Z2320,Z2320⟩,⟨Z3050,Z6314,Z3050,Z3050⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R (R Z4290 u90 90) u114 114),Z7435,(R u10 (R u4 Z561 4) 10)⟩,⟨(R Z1605 u79 79),(R (R Z4993 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2444,Z5506,Z2444,Z2444⟩,⟨Z3337,Z6552,Z3337,Z3337⟩⟩,⟨⟨Z941,(R Z4688 u114 114),Z7575,Z941⟩,⟨(R u68 Z1864 68),(R (R Z5076 u86 86) u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2698 120),(R Z5741 u114 114),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3578,Z6782,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,Z6972,(R u4 Z154 4)⟩,⟨(R u96 Z1216 96),(R (R Z4839 u78 78) u106 106),Z7779,(R u96 Z1216 96)⟩,⟨Z2189,Z5256,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z6054,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4114 u15 15) u79 79),Z7302,(R u4 Z352 4)⟩,⟨Z1453,(R (R Z4925 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2351,(R Z5390 u90 90),Z2351,Z2351⟩,⟨(R Z3101 u128 128),Z6366,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z645,Z4380,Z7459,Z645⟩,⟨(R u1 Z1663 1),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,Z5564,Z2465,Z2465⟩,⟨Z3386,Z6622,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4737 u15 15) u78 78) u79 79),Z7609,(R u4 Z984 4)⟩,⟨Z1924,(R Z5108 u86 86),Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z5769 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3613,Z6802,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,Z7173,(R u68 Z173 68)⟩,⟨(R u10 Z1291 10),(R (R Z4859 u78 78) u106 106),Z7827,(R u10 Z1291 10)⟩,⟨Z2234,Z5310,Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z6190,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4150 u86 86) u106 106),Z7344,(R u65 Z427 65)⟩,⟨Z1499,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1499,Z1499⟩,⟨Z2367,(R Z5416 u90 90),Z2367,Z2367⟩,⟨Z3203,Z6422,Z3203,Z3203⟩⟩,⟨⟨(R u10 Z670 10),Z4494,Z7492,(R u10 Z670 10)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5030 u15 15) u79 79) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2503 u128 128),(R Z5665 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3472,Z6690,Z3472,Z3472⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4757 u78 78) u86 86),(R Z7674 u104 104),(R u53 Z1027 53)⟩,⟨Z1970,(R (R (R Z5151 u86 86) u106 106) u114 114),Z1970,Z1970⟩,⟨Z2753,Z5801,Z2753,Z2753⟩,⟨Z3690,Z6836,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z6865,(R u1 Z16 1)⟩,⟨Z1135,(R (R Z4787 u78 78) u90 90),Z7730,Z1135⟩,⟨Z2023,(R Z5192 u86 86),Z2023,Z2023⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z5862 u114 114),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z249 u2 2),(R Z4024 u78 78),Z7238,(R Z249 u2 2)⟩,⟨Z1375,(R Z4887 u78 78),Z1375,Z1375⟩,⟨Z2285,(R Z5352 u90 90),Z2285,Z2285⟩,⟨(R u57 Z3014 57),Z6262,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4220,Z7399,(R Z540 u79 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z4968 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2413,Z5480,Z2413,Z2413⟩,⟨(R u64 Z3265 64),(R Z6512 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z885 u2 2),Z4616,(R Z7533 u104 104),(R Z885 u2 2)⟩,⟨(R u4 Z1828 4),(R Z5058 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R (R Z5711 u106 106) u114 114),Z2639,Z2639⟩,⟨Z3546,Z6767,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,Z6919,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,(R Z4805 u78 78),(R Z7755 u104 104),Z1176⟩,⟨(R u121 Z2123 121),Z5219,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z5999,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,(R (R Z4076 u15 15) u79 79),Z7275,Z330⟩,⟨Z1418,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1418,Z1418⟩,⟨Z2328,(R (R Z5373 u90 90) u106 106),Z2328,Z2328⟩,⟨(R u64 Z3069 64),Z6330,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4310 u90 90),Z7441,(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2451 u79 79),Z5525,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3352,Z6562,Z3352,Z3352⟩⟩,⟨⟨Z958,Z4702,Z7584,Z958⟩,⟨(R u53 Z1885 53),(R (R Z5080 u86 86) u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2710 120),(R (R Z5755 u106 106) u114 114),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3583,Z6786,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,Z6992,(R u68 Z160 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4843 u78 78) u114 114),Z7789,(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2196,(R Z5270 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6070,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4120 u15 15) u79 79),Z7310,(R u68 Z366 68)⟩,⟨Z1472,(R (R Z4929 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2355,(R Z5396 u90 90),Z2355,Z2355⟩,⟨Z3105,(R Z6378 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4400 u114 114),Z7465,(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z5571,Z2469,Z2469⟩,⟨Z3422,Z6642,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4742 u15 15) u78 78) u79 79),Z7639,(R u4 Z990 4)⟩,⟨Z1937,(R Z5114 u86 86),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z5776 u106 106) u114 114),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3637,Z6819,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3886,Z7189,(R u1 Z180 1)⟩,⟨(R u10 Z1302 10),(R (R Z4863 u78 78) u106 106),Z7843,(R u10 Z1302 10)⟩,⟨Z2239,(R Z5315 u90 90),Z2239,Z2239⟩,⟨(R u57 Z2952 57),Z6198,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4166 u86 86) u114 114),(R Z7356 u104 104),(R Z436 u74 74)⟩,⟨Z1507,(R (R (R Z4949 u15 15) u79 79) u90 90),Z1507,Z1507⟩,⟨Z2382,Z5428,Z2382,Z2382⟩,⟨(R Z3207 u128 128),Z6430,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4511,Z7507,(R (R Z779 u15 15) u32 32)⟩,⟨Z1787,(R (R Z5035 u15 15) u79 79),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5670 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,Z6718,Z3495,Z3495⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z4761 u78 78) u86 86),Z7693,(R u53 Z1041 53)⟩,⟨(R Z1974 u104 104),(R Z5158 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2761 53),(R Z5817 u114 114),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3707,(R Z6842 u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z6871 u104 104),(R u65 Z22 65)⟩,⟨Z1151,(R (R Z4791 u78 78) u90 90),Z7736,Z1151⟩,⟨(R Z2028 u104 104),(R Z5197 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2846 117),Z5927,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z258,(R Z4047 u78 78),Z7245,Z258⟩,⟨Z1384,(R (R Z4893 u78 78) u114 114),Z1384,Z1384⟩,⟨(R Z2291 u106 106),(R Z5356 u90 90),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),Z6294,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4246,Z7408,(R Z545 u79 79)⟩,⟨(R u96 Z1583 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2429,Z5492,Z2429,Z2429⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6534,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4642,Z7537,(R (R Z913 u86 86) u114 114)⟩,⟨(R u4 Z1836 4),(R (R Z5063 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z5718,Z2661,Z2661⟩,⟨Z3551,(R Z6773 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3809,Z6928,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,(R Z4810 u78 78),Z7760,Z1180⟩,⟨(R Z2131 u106 106),Z5227,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z6010,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4088 u15 15) u79 79),Z7290,(R u4 Z335 4)⟩,⟨(R u96 Z1426 96),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2342,(R (R Z5377 u90 90) u106 106),Z2342,Z2342⟩,⟨Z3076,Z6338,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z590 68),Z4336,Z7449,(R u68 Z590 68)⟩,⟨(R u96 Z1644 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2456,(R Z5536 u114 114),Z2456,Z2456⟩,⟨Z3359,Z6588,Z3359,Z3359⟩⟩,⟨⟨Z967,Z4724,Z7593,Z967⟩,⟨(R u117 Z1905 117),(R (R Z5087 u86 86) u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),(R Z5760 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,Z6790,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,Z7005,(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),(R Z4848 u78 78),(R Z7797 u104 104),(R u57 Z1248 57)⟩,⟨Z2216,(R Z5279 u114 114),Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z6086,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4127 u86 86) u90 90),Z7323,(R Z384 u104 104)⟩,⟨Z1479,(R (R Z4935 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2359,(R Z5402 u90 90),Z2359,Z2359⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6394,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u10 Z657 10),Z4416,(R Z7474 u104 104),(R u10 Z657 10)⟩,⟨Z1712,(R (R Z5021 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u64 Z2473 64),Z5584,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3428,(R Z6660 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4746 u15 15) u78 78) u79 79),Z7648,(R u68 Z1006 68)⟩,⟨Z1945,(R Z5135 u86 86),Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R Z5786 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3647,Z6824,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3892,Z7198,(R u65 Z207 65)⟩,⟨Z1346,(R Z4868 u78 78),Z1346,Z1346⟩,⟨Z2243,(R Z5319 u90 90),Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z6210 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),(R Z4180 u86 86),(R Z7364 u104 104),(R u10 (R Z461 u2 2) 10)⟩,⟨Z1517,(R (R Z4954 u15 15) u79 79),Z1517,Z1517⟩,⟨(R (R Z2397 u78 78) u106 106),Z5451,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3216 64),Z6462,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4558 u106 106),Z7513,(R u96 Z803 96)⟩,⟨Z1799,(R (R Z5041 u15 15) u79 79),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5678,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z6725 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z4766 u78 78) u86 86),(R Z7699 u104 104),(R u117 Z1067 117)⟩,⟨Z1982,(R Z5170 u86 86),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z5825 u114 114),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3718,Z6848,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,Z6879,(R u65 Z27 65)⟩,⟨Z1158,(R (R Z4796 u78 78) u90 90),(R Z7742 u104 104),Z1158⟩,⟨(R Z2053 u56 56),(R Z5201 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2898 120),Z5970,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4054 u15 15) u79 79),Z7253,(R (R Z280 u78 78) u86 86)⟩,⟨Z1390,(R Z4902 u78 78),Z1390,Z1390⟩,⟨Z2295,(R (R Z5363 u90 90) u106 106),Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z6306,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4258 u90 90),Z7423,(R u4 Z554 4)⟩,⟨Z1590,(R (R Z4977 u15 15) u79 79),Z1590,Z1590⟩,⟨Z2435,(R Z5497 u114 114),Z2435,Z2435⟩,⟨Z3323,Z6544,Z3323,Z3323⟩⟩,⟨⟨Z917,Z4668,Z7561,Z917⟩,⟨(R u68 Z1853 68),(R Z5070 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z5727,Z2669,Z2669⟩,⟨Z3570,Z6777,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,Z6943,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1205 u56 56),(R (R Z4816 u78 78) u106 106),Z7771,(R Z1205 u56 56)⟩,⟨(R u10 Z2149 10),Z5233,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨(R u57 Z2928 57),Z6034,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7296,(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,(R Z5383 u90 90),Z2347,Z2347⟩,⟨Z3093,Z6354,Z3093,Z3093⟩⟩,⟨⟨Z609,Z4364,(R Z7455 u104 104),Z609⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5007 u15 15) u79 79),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2461,(R Z5548 u106 106),Z2461,Z2461⟩,⟨Z3378,(R Z6606 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),Z7600,(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z5099 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),(R Z5765 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,Z6797,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,Z7018,(R u68 Z169 68)⟩,⟨(R u121 Z1277 121),(R Z4854 u78 78),Z7808,(R u121 Z1277 121)⟩,⟨Z2222,Z5296,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6174,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 (R u1 Z395 1) 10),(R Z4136 u86 86),Z7338,(R u10 (R u1 Z395 1) 10)⟩,⟨Z1495,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1495,Z1495⟩,⟨Z2363,(R Z5409 u90 90),Z2363,Z2363⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u10 Z663 10),(R Z4476 u106 106),Z7480,(R u10 Z663 10)⟩,⟨Z1729,(R (R Z5026 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2487,(R Z5657 u114 114),Z2487,Z2487⟩,⟨Z3451,Z6673,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4751 u78 78) u86 86),Z7657,(R u68 Z1013 68)⟩,⟨Z1957,(R Z5141 u86 86),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z5794,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3675,Z6830,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z3980 u78 78) u86 86),Z7211,(R u65 Z214 65)⟩,⟨Z1355,(R Z4874 u78 78),Z1355,Z1355⟩,⟨Z2264,(R Z5325 u90 90),Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z6222,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R Z4187 u86 86),Z7373,Z493⟩,⟨(R Z1521 u32 32),(R (R Z4958 u15 15) u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2401,(R Z5464 u106 106),Z2401,Z2401⟩,⟨Z3237,Z6494,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z840 65),(R Z4570 u106 106),Z7522,(R u65 Z840 65)⟩,⟨Z1814,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1814,Z1814⟩,⟨Z2581,Z5686,Z2581,Z2581⟩,⟨Z3531,Z6749,Z3531,Z3531⟩⟩,⟨⟨Z1088,(R Z4773 u78 78),Z7703,Z1088⟩,⟨Z1990,(R Z5177 u86 86),Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z5837,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3726,Z6852,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31841 ok31841)
