import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 8560226089090658467876) (lf 90117)) (node (lf 100617059360931) (lf 119853479051292) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 124807858061382) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 8926298140) (lf 8191327260602071187536) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 12214796342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 1035951066443448416) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 6789194529629104635916) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 963872583899070522) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 810742498443296812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1022408384810631188) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204511772910) (lf 8560009907512451268628) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10404369013426366930954) (lf 783720896249823260) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576148527) (lf 963869283820683316) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 1022420480512458788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 8560009910810986151962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3277151) (lf 7231970450385677025328) (lf 1204359)) (node (lf 7046832169) (lf 126451891093532) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1144026463994675276) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42333143965709) (lf 12214919222) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953480082866318) (lf 13691027532) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569923) (lf 139646433427556) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 891789698207891468) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 113258623959118) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1008900882047959084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 1022413882503069718) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 8560117993903508357140) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 95665028186140) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8486421108292781178934) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022435873809694758) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 846761396502233114) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3457387) (lf 846777891189915704) (lf 1613957)) (node (lf 3959808043) (lf 126455380754476) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300559) (lf 981897975176052814) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 5903633720499123699724) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 17046757502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1022407284762116108) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 8559982882616152113166) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 126452897726564) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 9297996778346138517550) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 1022418280818081818) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 1044916484390486036) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455658008) (lf 1135007169977434140) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 118211393167559) (lf 1144014369366868022) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 124806918291512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 738678305993293856) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3416479) (lf 891816086486958140) (lf 598057)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 117655798054998) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 720652910354235404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 1144009971924451374) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 16912449636) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1022405085873045518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056379) (lf 6789095454835348815892) (lf 2056379) (lf 2056379))) (node (node (lf 5973155865) (lf 139647037456504) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 9372080992216517935150) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 1022418281220735008) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 846759197478977558) (lf 3293463) (lf 3293463))) (node (node (lf 88253503491431971867082756) (lf 981897974504865820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1044959920737026108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227975) (lf 7969930276531855818784) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 7674674288259443916838) (lf 155655)) (node (lf 8486322021408760414342) (lf 1144034160575987740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 981896876469731404) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 124808529150032) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 126452897726492) (lf 1044957166320730204) (lf 1812062219)) (node (lf 34637904994319) (lf 113262180548666) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322190992) (lf 1035951067114553440) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 8560081960708442816524) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 9371765739143089799212) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1022424877485293588) (lf 1794139) (lf 1794139)) (node (lf 8523849849) (lf 747678906165018644) (lf 8523849849) (lf 8523849849))) (node (node (lf 119859250946186) (lf 918828887084204060) (lf 119859250946186) (lf 119859250946186)) (node (lf 1432179320012849198) (lf 1035926877187637300) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332555800657) (lf 1022435873675477028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326247) (lf 747682206713167898) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3391845) (lf 846773493143404592) (lf 1597579)) (node (lf 12416524455) (lf 138546787581980) (lf 12416524455) (lf 12416524455)) (node (lf 936861435992506508) (lf 1144026463994773580) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 639588119074684940) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 14362402902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 139651667968076) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1144040757645934694) (lf 14161584277) (lf 14161584277)) (node (lf 2007221) (lf 972854491500707852) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931263069331460) (lf 1035945571099918422) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136309) (lf 1144008871808729132) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1022425977131155478) (lf 53332555816989) (lf 53332555816989)) (node (lf 3383707) (lf 846758099980615700) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521677) (lf 98962757812252) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530505183301) (lf 963870383869182006) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062240) (lf 1022418282294476848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3473717) (lf 8560136011600552755226) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3482023) (lf 101161244278840) (lf 319495)) (node (lf 12550774955) (lf 139649520484396) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945487) (lf 9298140911126400680014) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449927759) (lf 6493947545257412608012) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 981879285692973100) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 14630649946) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022420478901846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032793) (lf 747675609643401230) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026202252887867526) (lf 139646903238756) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124557991190806554) (lf 927837188266770478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1022424877887946778) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 6789122477532624715798) (lf 3293455) (lf 3293455))) (node (node (lf 15100813465) (lf 1135009369000722460) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 7600977394952135344186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 1022435875017654328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162431) (lf 7674638256163890004000) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1384583) (lf 1105925) (lf 8560289152679581302844) (lf 1384583)) (node (lf 103915460059277) (lf 123157382692916) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 1135024762164019286) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 720652912367501324) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436088337) (lf 98964972798004) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 1022418280012775438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389369917) (lf 7969687075554907602964) (lf 8389369917) (lf 8389369917))) (node (node (lf 14563877015) (lf 12214255644) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 7600896326860307644468) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579599) (lf 1022424878290599968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522845) (lf 8191246163922941165590) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 113257214492700) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 1144016568390123578) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 124809065988158) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375437) (lf 972865486616985632) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 846767995585265702) (lf 548875)) (node (lf 2751782949) (lf 123153356161052) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1008918473428697164) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 124809066020952) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 8926461980) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 126456320278586) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 1144037459111051360) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 846753699920838668) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1035940073541779532) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9297996777246626889772) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 124804502618132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817057) (lf 7674638249566820237332) (lf 8523817057) (lf 8523817057))) (node (node (lf 33537319477275) (lf 1035922479140667420) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685025441) (lf 1035926878395613236) (lf 12685025441) (lf 12685025441)) (node (lf 53332555735073) (lf 1044959919126413348) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522861) (lf 7674638252865355120666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 8560181059691454447664) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 100067101294636) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 8265105228598277226574) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693613) (lf 6789068428839538032652) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 1089648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526761) (lf 13825343566) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443285653) (lf 139646433427568) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 6124985643284297842702) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 119855693824090) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 6862999539014284247086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057741) (lf 137998776369174) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260681) (lf 882786896999645204) (lf 3260681) (lf 3260681))) (node (node (lf 51131384569877) (lf 1135006070465789980) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758963909) (lf 9298167919530025418806) (lf 13758963909) (lf 13758963909)) (node (lf 843875) (lf 1022425978875985968) (lf 843875) (lf 843875)) (node (lf 3178809) (lf 891797394789285914) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3424627) (lf 8191291218610912624696) (lf 1368199)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 1144027563506401358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 7674539165976971395084) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 1144008872278605868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388643) (lf 15033204832) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 1022431474018287628) (lf 135804653084887) (lf 135804653084887)) (node (lf 113643491687329514818043960) (lf 8560136005003482988558) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797335) (lf 1144040758250029158) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486385306) (lf 1008901981559586862) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825364418639) (lf 124804905271322) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 6936723451720333836310) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 1008918473160097820) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 9371864826031473524794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1044959920468590648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 8560118000500578123808) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384581) (lf 9060614149) (lf 1044953867785797694) (lf 1384581)) (node (lf 130304007577741) (lf 139650057355316) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 9371954915616207143002) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 6936714439023520940044) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 98964972961844) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 17046683760) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139105000128700) (lf 6493974571253223391252) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12416458905) (lf 14630469660) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 7600977391653600460852) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479630) (lf 124805307924512) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277089) (lf 6493974574551758274586) (lf 3277089) (lf 3277089))) (node (node (lf 810742502000967812) (lf 981902372551442460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 7896134317226884448332) (lf 14027399365) (lf 14027399365)) (node (lf 128108541313192) (lf 127558583386174) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440975) (lf 6936723459416915230756) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 6936804530807277813808) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 7517011996) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 9371954907919625748556) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 124809468690524) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 139646903238684) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 139650460008506) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1144040757645852772) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 76971988467724) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 963864885774172204) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1022401787874983958) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389533793) (lf 828743699457835028) (lf 8389533793) (lf 8389533793))) (node (node (lf 51129237069845) (lf 1144008871808172060) (lf 51129237069845) (lf 51129237069845)) (node (lf 12617908384) (lf 837769594302578742) (lf 12617908384) (lf 12617908384)) (node (lf 6510288929) (lf 124805710331942) (lf 6510288929) (lf 6510288929)) (node (lf 3522863) (lf 828746997992718362) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3309929) (lf 8560289146082511536176) (lf 565253)) (node (lf 8560118009301034123428) (lf 117659287601196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 963883578008715342) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484269) (lf 7969660049559096819724) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 16912523388) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 119861129461846) (lf 11879686313) (lf 11879686313)) (node (lf 1098997070428668052) (lf 1022398488668962828) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986667575) (lf 8191029986742780477454) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1035951068658057312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 819750797746552878) (lf 12416639129) (lf 12416639129)) (node (lf 12839366271999406604316) (lf 1130491477735243802) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3195149) (lf 8560226080294565445652) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 927841584031383580) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 1135007169977810998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 138000521199664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 972862188082102298) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3449251) (lf 1044936275599786040) (lf 335889)) (node (lf 33538393350181) (lf 11677859886) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125265038) (lf 981902374564741206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 8559982881516640485388) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 1035923580867362862) (lf 1140973581) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 139653010145376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 1044959917515800588) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 139647037456496) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 9298194936729743179822) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195727) (lf 1044959918455324698) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 6936804516513626652694) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 112158239719452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 9298122885732774887482) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022435875286089788) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 7674728328156437577760) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646737) (lf 95666571690012) (lf 8560226107782356140102) (lf 1646737)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858316945) (lf 1135026961187111002) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023669) (lf 8191093036038052151308) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1035927978779656246) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 8264925065921484406828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 1022399588717477908) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523604031) (lf 7674566191972782178324) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 917532) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 8265069185507607035956) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051153) (lf 1044959918857977888) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227941) (lf 7674566195271317061658) (lf 3227941) (lf 3227941))) (node (node (lf 88858040197222780681601030) (lf 117655797940252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 927853680941187148) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022439174357893188) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 846766894060372004) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 6936768496512700645414) (lf 155653)) (node (lf 127005875364007) (lf 119854284357660) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 963882477960216652) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 1022439174492110918) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 6711115783) (lf 1044949469739319376) (lf 1138699)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 123152819322976) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023651) (lf 6936768482219049484300) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 981886982274367546) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 1022413882368851988) (lf 15101272265) (lf 15101272265)) (node (lf 140204511772894) (lf 6936714443421567451156) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 102264984453258) (lf 810742494416699420) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 981883682330198068) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 124805576114212) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 6936714446720102334490) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7305757426680649449520) (lf 1597575)) (node (lf 7046897705) (lf 8053981212) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1035940071998275660) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 13691125836) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 1144052852273938532) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 936825694481678348) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 981902375571374166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685179542) (lf 9371954890327439704108) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956382669815962) (lf 1022418280549646358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 846758097967349780) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 1135002771930857500) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 918834387595395126) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 124805710577702) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7674692296060883664922) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3539307) (lf 8560136028093227171896) (lf 1105927)) (node (lf 3959775243) (lf 11543642156) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945543) (lf 8486484171881704013902) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523751535) (lf 6936651388628737638412) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863934074886) (lf 783720902088310828) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1022408384273760268) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 7674566188674247294990) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 8926396516) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 918829989012013102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 1022420479841370138) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 5903651740395191353366) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455658000) (lf 102261292744732) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 127007486189767) (lf 1135007169977974838) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1022424879901212728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 6789149504627947126816) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 8560226102284798001212) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 102266661453876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 1135024762163855446) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 7231844329804901122060) (lf 7584161873) (lf 7584161873))) (node (node (lf 3288473613) (lf 819754097153851444) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 17046683748) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1022407284896333838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 6936669407425293664276) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 6863008549512073887796) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099727) (lf 1022420480244023328) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 936831191234363414) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414891845003001860) (lf 1008919572671741980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 1035930175722520634) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243881) (lf 124807723647038) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 936836689597956128) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 828753597075750950) (lf 548871)) (node (lf 8486322024707362447494) (lf 123152013983772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893197963) (lf 981896877006602316) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 138002668683344) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 8926396444) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 119859250413626) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322158224) (lf 9371981940512506298464) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056403) (lf 6936804511016068513804) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 981896877879017548) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7527109346167288709164) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 1022425976996937748) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523849841) (lf 747678908178284564) (lf 8523849841) (lf 8523849841))) (node (node (lf 981886983751221386) (lf 927836086473162780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964701238) (lf 98963563511860) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6510321753) (lf 124805576359972) (lf 6510321753) (lf 6510321753)) (node (lf 3375405) (lf 8560036932408750424090) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3424613) (lf 8191201142220318539824) (lf 1335443)) (node (lf 15637749927) (lf 139646433427484) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 1135019264605880396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 5682263784414951669772) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017453136196747268) (lf 14630838362) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11215841098488869093392) (lf 117661569302606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449541) (lf 1135033558257041510) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 8560262104693537964044) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 117656670568534) (lf 10268876947) (lf 10268876947)) (node (lf 11511025036863824265240) (lf 1135001672419835948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 1022431474689376278) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 8560136008302017871892) (lf 3178761) (lf 3178761))) (node (node (lf 51131384602653) (lf 1035926877187244060) (lf 51131384602653) (lf 51131384602653)) (node (lf 11953832472922519257092) (lf 9298140897932261146678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709957996704) (lf 1022420481317765168) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424567) (lf 84668569862170) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3506545) (lf 1044936275599540280) (lf 581639)) (node (lf 11611234443) (lf 100067235512366) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 1008919572940324942) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 6789095450437302304780) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198697611) (lf 94566926286892) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 14630715482) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 124803965501452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032761) (lf 6936768483318561112078) (lf 8121032761) (lf 8121032761))) (node (node (lf 963870386017198214) (lf 139647037456484) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399648923) (lf 9298086850338686091310) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 1022425977399590938) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 720658409925640214) (lf 3326223) (lf 3326223))) (node (node (lf 15100813457) (lf 1144016568389681180) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 124806918537272) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 792721501521838112) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646727) (lf 113258757996549) (lf 108857825738814) (lf 1646727)) (node (lf 103915728511141) (lf 12080513076) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298487368) (lf 1008926170010091610) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 111225344864161882050265136) (lf 8191075021639542636556) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436219409) (lf 1035926879268028468) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 139653412798566) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1022424877082640398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 693635712649740308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780629) (lf 13690830876) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 837768494254080052) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 1022425977802244128) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178785) (lf 8191291199919214952470) (lf 3178785) (lf 3178785))) (node (node (lf 6641602578041397330052) (lf 113257751363612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 1135009369001230394) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 15234465854) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490125) (lf 999887084515459104) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 936839987327385638) (lf 286739)) (node (lf 3288670247) (lf 1135030259721961500) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 8486511192379956658252) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 138003205554264) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 8053293063) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 12483166266) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 9372081019704308629600) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 7674692288364302270476) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 112159112429644) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9371783753541599313964) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 137998642151444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523751521) (lf 792714904452071444) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129505521691) (lf 94565516541980) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416589985) (lf 98964100481076) (lf 12416589985) (lf 12416589985)) (node (lf 6510321697) (lf 1022413883576811558) (lf 6510321697) (lf 6510321697)) (node (lf 3408175) (lf 792718202986954778) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3457383) (lf 936845485690978352) (lf 106501)) (node (lf 12416589993) (lf 102266124582956) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 963883576666538062) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 6936642381429482881036) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 1106032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 13825409102) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823812) (lf 1144052852273938544) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523800663) (lf 666610814337318926) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 119855693889626) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 810743597954924590) (lf 12416639157) (lf 12416639157)) (node (lf 53332555702301) (lf 1022439171270885398) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293449) (lf 891794096254402580) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 1144013269854748700) (lf 51131384569869) (lf 51131384569869)) (node (lf 918844288368394372) (lf 9371954895824997842998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022431476434206768) (lf 1892579) (lf 1892579)) (node (lf 3211577) (lf 8560181047596826542106) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1630343) (lf 3473779) (lf 8560226100085774745656) (lf 1630343)) (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 8191291231262545068174) (lf 1135020364117508174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 7969687071156861091852) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190414786694) (lf 918829990421299246) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12282388627) (lf 15033303136) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1022435872064864268) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 78071500095502) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 138547391594608) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 9371954891426951331886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756520526) (lf 137999044804634) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277077) (lf 7674593214670058078230) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 112156897542172) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8265069188806141919290) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022424880169648188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 846764697050382368) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 229383) (lf 127550328897598) (lf 1646725)) (node (lf 103915460010125) (lf 102266795671606) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1035947767908565082) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 16912449656) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900407449987498008) (lf 124804099964942) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139105000063164) (lf 6789122476433113088020) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14563942553) (lf 15033171996) (lf 14563942553) (lf 14563942553)) (node (lf 103916399665325) (lf 8265060178308352278580) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915530088654) (lf 137999447457824) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326241) (lf 6789122479731647971354) (lf 3326241) (lf 3326241))) (node (node (lf 810742502202318980) (lf 1008923970718318620) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270277) (lf 8043708269816829296716) (lf 14564270277) (lf 14564270277)) (node (lf 128108541313192) (lf 1022425980218163268) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457359) (lf 6936768495413189017636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 828759094633889840) (lf 1138821)) (node (lf 3825541157) (lf 8053882908) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 1035940071327170636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 138003608223836) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 139647037456412) (lf 13624369291) (lf 13624369291)) (node (lf 792729753094504590) (lf 113263388508236) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 138546787516516) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1044912086343729164) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 963883579015348302) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 9371909854331165917228) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126021967331868874) (lf 1022405086409916438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121098337) (lf 7674674278363839266836) (lf 8121098337) (lf 8121098337))) (node (node (lf 33537051025421) (lf 927837185984806940) (lf 33537051025421) (lf 33537051025421)) (node (lf 12349472928) (lf 9297996782744185028662) (lf 12349472928) (lf 12349472928)) (node (lf 6510223393) (lf 1022424878693253158) (lf 6510223393) (lf 6510223393)) (node (lf 3178801) (lf 7969822186842263846938) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3359083) (lf 846777889176649784) (lf 1155205)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 9298122896727891165262) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 666609716838957068) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863553039) (lf 16912539772) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 14362116182) (lf 11879686289) (lf 11879686289)) (node (lf 134154513055892) (lf 1022399588180606988) (lf 134154513055892) (lf 134154513055892)) (node (lf 17114783975) (lf 6125012664882062114830) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238889312262) (lf 123154228707424) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 9297978763947629002798) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441746460) (lf 1022407285701640218) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3244301) (lf 972858889547218964) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 963870381587218460) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 1144014369366769718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 1022439173015715888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326265) (lf 8560262112390119358490) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598033) (lf 3187075) (lf 936852081955291196) (lf 598033)) (node (lf 26941055082509) (lf 11677925422) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 9298140915524447191126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718383) (lf 6493974566855176880140) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 95666438012974) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 15435874404) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1022398488803180558) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 675621314140225556) (lf 2072827) (lf 2072827))) (node (node (lf 5972893717) (lf 138547391594616) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 1144009971320356910) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 1022407286104293408) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 7674674279463350894614) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1135019264605519900) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 981886980865081402) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 124807186972732) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 882793494069411872) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384601) (lf 98964972404764) (lf 972886377337913414) (lf 1384601)) (node (lf 8707655931444491223180) (lf 12214632502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 1144034160576168026) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 6936723446222775697420) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 783720900679024684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 1022401787740766228) (lf 15101272279) (lf 15101272279)) (node (lf 115457101795695841518534718) (lf 7969714097152671875092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738707979) (lf 983068) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 8486430114392524308532) (lf 16980091053) (lf 16980091053)) (node (lf 6510338141) (lf 1022408385884373028) (lf 6510338141) (lf 6510338141)) (node (lf 3260709) (lf 7969714100451206758426) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 1135024762163740700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 927853681478058060) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 1044959921273897028) (lf 1007725) (lf 1007725)) (node (lf 3260753) (lf 7674692301558441803812) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 792724800056721446) (lf 548869)) (node (lf 6715398561535624495238) (lf 119854821228572) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698520779) (lf 8265123241897275113548) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1044959921408114758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 9060515868) (lf 8560289163674697580624) (lf 1006739467)) (node (lf 34637904994343) (lf 139650191573046) (lf 34637904994343) (lf 34637904994343)) (node (lf 8265082710607389065360) (lf 123153356193888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 7674638245168773726220) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 102263507779642) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1022418280415428628) (lf 15101272217) (lf 15101272217)) (node (lf 140204511707358) (lf 738671706910261268) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 119857170497674) (lf 819749693805658140) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705583) (lf 1008905280094470196) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 1022425978070679588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 738675007458410522) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7674692308155511570480) (lf 1204363)) (node (lf 11342766245) (lf 138546787516444) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1035940072535146572) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 639588117061419020) (lf 7584194661) (lf 7584194661))) (node (node (lf 80999653353768227677749252) (lf 13691314252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 13691191372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352197) (lf 126451891175526) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 8191291194421656813580) (lf 2072821) (lf 2072821))) (node (node (lf 10182728842672787832836) (lf 1008923973335646294) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986125593821334) (lf 9371981911925203976236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 1022420479572934678) (lf 53332555817037) (lf 53332555817037)) (node (lf 3514795) (lf 7674692292762348781588) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521685) (lf 837768490630152220) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161600707) (lf 9298077847537477845046) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 1022439172344627238) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375413) (lf 7969840201240773361690) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3285391) (lf 936849882932035640) (lf 122887)) (node (lf 11745468587) (lf 11543707692) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 981897975981359182) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 675616916093714444) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863866925062) (lf 837764097616855084) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1022413881831981068) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 720654011879129102) (lf 16577650871) (lf 16577650871))) (node (node (lf 819738705199775878) (lf 8053882885) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665754) (lf 8043708253324154880046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 1130506870898262042) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 693636812161368086) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455625232) (lf 102262098051100) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393151171) (lf 1144014369366933558) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506491) (lf 747685505248051232) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187975) (lf 3408255) (lf 8560262131081817030716) (lf 1187975)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1035945570093285462) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161841) (lf 7674566187574735667212) (lf 7584161841) (lf 7584161841))) (node (node (lf 5435957261) (lf 927840488345157684) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 15435956326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389501021) (lf 693635710636474388) (lf 8389501021) (lf 8389501021))) (node (node (lf 10805780631) (lf 1144052852877934716) (lf 10805780631) (lf 10805780631)) (node (lf 33538661785629) (lf 819754096281436212) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 1130506871300915232) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 82469546606614) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414894044227608580) (lf 113256409186332) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 102262098395194) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 124807857881150) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 8191291205416773091360) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8560118003799113007142) (lf 155659)) (node (lf 8486322024707295297670) (lf 1035951066443415580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 9298140910026889052236) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 1022439175163199568) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 7516422151) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 123157785346106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 123153356292192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056371) (lf 828739301411323916) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 112159112331340) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 837764096207568940) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 1022431474555158548) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523849825) (lf 6789194534027151147028) (lf 8523849825) (lf 8523849825))) (node (node (lf 18143888236565) (lf 963864884028997660) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090993) (lf 98964100382772) (lf 12685090993) (lf 12685090993)) (node (lf 53332555800609) (lf 137999715893284) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440941) (lf 6789194537325686030362) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457381) (lf 8560136023695180660784) (lf 1597587)) (node (lf 11879653541) (lf 1144052852273938460) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 1144026463994839116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389501029) (lf 5903624713299868942348) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017453136398098436) (lf 15033491552) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 119860592590926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 1144040757646000230) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 999876089399181324) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 117656804851798) (lf 12147925139) (lf 12147925139)) (node (lf 94300641405253634983526424) (lf 1144008871808794668) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133398229021) (lf 1022435872735952918) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 81370034978836) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 98963563118620) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 1008906378800791606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709555343520) (lf 1130506872374657072) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473719) (lf 1044919782925123610) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3539313) (lf 891813887463702584) (lf 1171591)) (node (lf 11745452195) (lf 102266258800686) (lf 11745452195) (lf 11745452195)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 6936669403027247153164) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 94566926385196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1022424876948422668) (lf 122610110882003) (lf 122610110882003)) (node (lf 8120901689) (lf 792711605917188110) (lf 8120901689) (lf 8120901689))) (node (node (lf 1253401) (lf 126451891093509) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450858) (lf 963865985285799982) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825364451415) (lf 1022431474957811738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 8560009908611962896406) (lf 3178773) (lf 3178773))) (node (node (lf 123156108083344) (lf 927853678659469340) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 918836586081779770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 138001058070584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8560081971703559094304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 9060515845) (lf 114355383959614) (lf 1187973)) (node (lf 97318390243469) (lf 12080578612) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1008926170815397978) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 8560009903114404757516) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 1035926879402246196) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 983152) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 139105000128748) (lf 8191048004439824875540) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12416393365) (lf 13825064988) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 9297996781644673400884) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708973774) (lf 1022431475360464928) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 8560262110191096102934) (lf 3211553) (lf 3211553))) (node (node (lf 774711505958748292) (lf 1135020364117164060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 1144016568390189114) (lf 14564270279) (lf 14564270279)) (node (lf 15638249672) (lf 16845078590) (lf 15638249672) (lf 15638249672)) (node (lf 3539277) (lf 1044923081460252704) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 91265639628838) (lf 548883)) (node (lf 3825541159) (lf 1144037459110920220) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1008918474234003532) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1022439175700070488) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 9060679708) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 12483231802) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794259) (lf 126451891093604) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 846753701934104588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 112159112495180) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 918828889500385324) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 1022439171136667668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599345) (lf 8560081965106489327636) (lf 8389599345) (lf 8389599345))) (node (node (lf 15944730714125) (lf 94566053412892) (lf 15944730714125) (lf 15944730714125)) (node (lf 12617973936) (lf 1135006070466281524) (lf 12617973936) (lf 12617973936)) (node (lf 6510288977) (lf 1022418281623388198) (lf 6510288977) (lf 6510288977)) (node (lf 3440943) (lf 8560081968405024210970) (lf 3440943) (lf 3440943)))) (node (node (node (lf 172037) (lf 3506535) (lf 8191291214212866113584) (lf 172037)) (node (lf 15637815465) (lf 112161729380396) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 8486466157483194499150) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 666609714825691148) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 1089656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 138552290541646) (lf 11879702697) (lf 11879702697)) (node (lf 118761350267028) (lf 1144052852273938552) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986798679) (lf 666610816350584846) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632912558071889926) (lf 1144034161046044762) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107974313) (lf 9297969756748374245422) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725987057693) (lf 1044959918186889238) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326217) (lf 936830092528189460) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 837769590141796380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1035927976699265078) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779)) (node (lf 3227961) (lf 936833391063072794) (lf 3227961) (lf 3227961)))) (node (node (node (lf 139271) (lf 3252619) (lf 972878680756518968) (lf 139271)) (node (lf 12550758539) (lf 123156980039726) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 8265123247394833252438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 693631314603229196) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 981880385204600878) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 15033368672) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 124803965747212) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 8191327224318187470862) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 138547525812336) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 95665028628526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913288357932669026382) (lf 1022439171539320858) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293461) (lf 747680007689912342) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 1035940071326973980) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 927843785336537146) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1022425979681292348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 87967104745504) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253521) (lf 94566925828124) (lf 7969930297422576746566) (lf 1253521)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461164236816) (lf 119854284439642) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 963870384875814966) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 17046683768) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 1022439170734014478) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 6936696429023057936404) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 819228) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 918833287546896436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1022439171941974048) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 6936696432321592819738) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 1035945568885194780) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 8265069198701746569292) (lf 15638012101) (lf 15638012101)) (node (lf 128108541313192) (lf 1022431477776384068) (lf 128108541313192) (lf 128108541313192)) (node (lf 3178833) (lf 828752495550857252) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 8191183127821809025072) (lf 1204357)) (node (lf 7046766629) (lf 138546787418140) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 112157703045196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056363) (lf 127558583386204) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 11678048302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953480082866342) (lf 119860458373196) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 139646433362020) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 882782498953134092) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 981897977524863054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277862) (lf 981879284283686956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126021967331868826) (lf 1022407285433204758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1729451534465237088) (lf 7969822183543728963604) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 51129237069837) (lf 95664222879772) (lf 51129237069837) (lf 51129237069837)) (node (lf 103366442483872) (lf 9371783759039157452854) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179345) (lf 1022425978204897318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 828747000005984282) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3391851) (lf 7674692312553558081592) (lf 1220741)) (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 9371909873022863589454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554371571884) (lf 8191020978444014092300) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 9961448974183116652550) (lf 17046741118) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 797232803100295312) (lf 14362214486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134154915709076) (lf 1022401787203895308) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114783959) (lf 693632412101591054) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238822162438) (lf 123154362925152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 833265998702641304) (lf 9371765740242601426990) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826911) (lf 1022408385213284378) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836503805968) (lf 1008906378532012060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217821732469624815622) (lf 1035927977907241014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1044959919931719728) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 999883785980575770) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335897) (lf 3219847) (lf 103360267534396) (lf 335897)) (node (lf 33538124849165) (lf 138550143057966) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 6789122472035066576908) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 95666438078510) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 917604) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 1022399588314824718) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 5903651739295679725588) (lf 2089211) (lf 2089211))) (node (node (lf 3825475609) (lf 138547525812344) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1135002771931463726) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 1022408385615937568) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227927) (lf 828744800982728726) (lf 3227927) (lf 3227927))) (node (node (lf 55528894308389) (lf 1144026463994478620) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 9298140900131284402234) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 138001326506044) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 7674737335355692335136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646745) (lf 112159246352412) (lf 8191327255104513048646) (lf 1646745)) (node (lf 8707709976289488486540) (lf 126456051843126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 1135026961187274842) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007251) (lf 747674508118507532) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 100064484589622) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 9371729710346070769708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 1022405086275698708) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388959) (lf 720657310414012436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404224881745549475850) (lf 16912449564) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 139100905971885) (lf 927840486801653812) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 1022413883442593828) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309861) (lf 720660608948895770) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 1144031961552699420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1022431477910601798) (lf 892971) (lf 892971)) (node (lf 3293521) (lf 7969840206738331500580) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 6936804525309719674918) (lf 90119)) (node (lf 8486285992611741450374) (lf 1135026961187029020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 981896875664425036) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1022435876628267088) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 126450682527751) (lf 1044953867785830488) (lf 1812045835)) (node (lf 26941189316623) (lf 112162668904506) (lf 26941189316623) (lf 26941189316623)) (node (lf 941365585509941392) (lf 1135030259721994336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 792710506405560332) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 102263507845178) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 6863008545114027376684) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 1022420479438716948) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678942) (lf 7674584206371291693076) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119859250946194) (lf 837764092583575580) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216672815) (lf 9371954894725486215220) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 1022431475628900388) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 747682204699901978) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7969840213335401267248) (lf 1335435)) (node (lf 11879653543) (lf 139646433361948) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 1135019264605814860) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389533805) (lf 7674485122781442850828) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000833945388945089052676) (lf 13825531982) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 138552156323916) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 1135033558256975974) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 8560226075896518934540) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 117656804687958) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1135001672419770412) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1022424877619511318) (lf 68725987057755) (lf 68725987057755)) (node (lf 3547567) (lf 7969840197942238478356) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477261) (lf 927840484519739420) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1044959919260631078) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424565) (lf 846761398515499034) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3441009) (lf 972878680487870520) (lf 188423)) (node (lf 11611234467) (lf 138550008840236) (lf 11611234467) (lf 11611234467)) (node (lf 131406606508239) (lf 981897976518230094) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584210991) (lf 5903651734897633214476) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 918828890909671468) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 14630551642) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1022418279878557708) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131097) (lf 8560009904213916385294) (lf 8121131097) (lf 8121131097))) (node (node (lf 963853893275631750) (lf 8926462052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 8486430111093989425198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 124804905025562) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 8559982887014198624278) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164750401552) (lf 102262634922012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 9372080996614564446262) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 6936768493214165762080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253511) (lf 3309953) (lf 1044938474623041596) (lf 1253511)) (node (lf 95119232770189) (lf 119858847760436) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 117655798153302) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 7969714092754625363980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 981883683739484212) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 15436021862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389500989) (lf 7674539170375017906196) (lf 8389500989) (lf 8389500989))) (node (node (lf 12416393367) (lf 11677319196) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9371765743541136310324) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612367) (lf 124805307678752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 891795195766030358) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499043) (lf 1035941170838618140) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 1135009369001164858) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 124808529051710) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 8560226086891635212320) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 846767993571999782) (lf 286731)) (node (lf 1384489) (lf 123152819290140) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 9371927886321861476428) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1044959922079203408) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 9060614172) (lf 11476770955) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 12483067962) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 1135030259722092640) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 828739303424589836) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 112159246549068) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 837764096744439852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 1022435872601735188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817073) (lf 6936768486617095995412) (lf 8523817073) (lf 8523817073))) (node (node (lf 18143888236557) (lf 1008900880973791260) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685090977) (lf 1035926877858742324) (lf 12685090977) (lf 12685090977)) (node (lf 6510321745) (lf 1022439172210409508) (lf 6510321745) (lf 6510321745)) (node (lf 3457325) (lf 6936768489915630878746) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3408231) (lf 96763197767728) (lf 1597603)) (node (lf 12416524453) (lf 98967589650476) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 8043744299713359953998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 15436144742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 123159127523406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449493) (lf 9372081023002843512934) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 1044912086343974924) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 119855693725786) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289750265880) (lf 9372080991117006307372) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605853) (lf 124804636835862) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227913) (lf 1044916484390240276) (lf 3227913) (lf 3227913))) (node (node (lf 51129237020685) (lf 98964099989532) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512800755716) (lf 1008906379606097974) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 827491) (lf 124806381420592) (lf 827491) (lf 827491)) (node (lf 3522871) (lf 882790195534528538) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3391859) (lf 936849883737489464) (lf 1237127)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 131406606491791) (lf 113257214672974) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735087) (lf 693631312589963276) (lf 8523735087) (lf 8523735087))) (node (node (lf 927820697673220230) (lf 94566926450732) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550856883) (lf 139652607492186) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 8560081961807954444302) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1677910037) (lf 1135033558995271782) (lf 1677910037) (lf 1677910037)) (node (lf 1126003273486450842) (lf 9298122879135705120814) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451407) (lf 1022435873004388378) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 6936714444521079078934) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 981896874993221660) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 918836586618650682) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1022439173552586808) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 828750298540867616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 126452897726469) (lf 1044949469739221054) (lf 1253509)) (node (lf 103915728511117) (lf 138550545711156) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 9298167939321234718810) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 6493992581253686394892) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 98964972896308) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 16912449648) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987498056) (lf 1022431474152505358) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1139548161054703804) (lf 8559982885914686996500) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877013) (lf 14362001436) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 9371783757939645825076) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 1022435873407041568) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244321) (lf 1044917583902113814) (lf 3244321) (lf 3244321))) (node (node (lf 810740302977712260) (lf 1144027563506122780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 9372080998813587701818) (lf 15638012103) (lf 15638012103)) (node (lf 15638249640) (lf 124809468690494) (lf 15638249640) (lf 15638249640)) (node (lf 3408207) (lf 8560289137286418513952) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 8560262118987189125158) (lf 548899)) (node (lf 7046766631) (lf 126450683117596) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 9298167931624653324364) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 138547525812252) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 138550948364346) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 1135033558256894052) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 8560136003903971360780) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 112159246712908) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 927836088755142700) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 1044959918052671508) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389599329) (lf 6936804515414115024916) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537051025429) (lf 1135001672419213340) (lf 33537051025429) (lf 33537051025429)) (node (lf 12617973920) (lf 9372080995515052818484) (lf 12617973920) (lf 12617973920)) (node (lf 53332287299617) (lf 1022420480646676518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 6936804518712649908250) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3539303) (lf 1044931877553274928) (lf 303109)) (node (lf 15637881001) (lf 113261241024556) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 963883577471844430) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 7674512144379207122956) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 1106040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 139651802185806) (lf 11879702673) (lf 11879702673)) (node (lf 134154915823764) (lf 1022395190134030348) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986798647) (lf 7305586271203111387150) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777027746147745798) (lf 123154362826848) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639145) (lf 9371756733043346669614) (lf 12416639145) (lf 12416639145)) (node (lf 68725718491165) (lf 1022405086678351898) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 8191291198819703324692) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 918834384642424860) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 100063612010550) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 124806381666352) (lf 1859747) (lf 1859747)) (node (lf 3277113) (lf 8560226083593100328986) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3408249) (lf 8560262128882793775160) (lf 204817)) (node (lf 1417261) (lf 126455514972206) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 981902374027870294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 8191048000041778364428) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 95666437914670) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 138553498501216) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022439170599796748) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 5903633724897170210836) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 139646903238768) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 1035923579323858990) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 1130525562596212762) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326229) (lf 6936768487716607623190) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 112157702848540) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 9298086856935755857978) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022431477239513148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 1044923081460006944) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 95666437472284) (lf 8191291226307494019142) (lf 1384593)) (node (lf 6936768500368374268044) (lf 119858981978166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 119854821310554) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 738667310877016076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 100064484425782) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 1044959917650018318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523735135) (lf 720657308400746516) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 15435874332) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 53332690051161) (lf 1130525562998865952) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195173) (lf 720660606935629850) (lf 3195173) (lf 3195173))) (node (node (lf 56628540203047) (lf 117655261069340) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 927853680135880780) (lf 14564335817) (lf 14564335817)) (node (lf 15638003880) (lf 124807723843652) (lf 15638003880) (lf 15638003880)) (node (lf 3211601) (lf 7674674287159932289060) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 846773491130138672) (lf 1138823)) (node (lf 3825606697) (lf 126451354222620) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 112158239916108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 1044959923018727518) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 123158993305676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 138546787582052) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7674737324360576057356) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 1008919575289135182) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277846) (lf 981879284820557868) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126021967331803290) (lf 1022408384944848918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195139) (lf 828743701471100948) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569883) (lf 1035923578652311580) (lf 51131384569883) (lf 51131384569883)) (node (lf 4765294659) (lf 8265060179407863906358) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1022431475763118118) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 8560117997202043240474) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3441003) (lf 7969840217733447778360) (lf 1351813)) (node (lf 3959791659) (lf 11543543852) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644899552838074382) (lf 8265123242996786741326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 17046683655) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 14362280022) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 693632414114856974) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834835) (lf 126452763508836) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 837765196256067630) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1022413882771505178) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 999880487445692436) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164750401552) (lf 1035927976698888220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821735768226848774) (lf 9371981917422762115126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 1044919782925369370) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3391869) (lf 1044938474622795836) (lf 598041)) (node (lf 90673421238059478307651620) (lf 139649654702126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 117655261184086) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210993) (lf 6936696424625011425292) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 983140) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 1022401787338113038) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 6493947549655459119124) (lf 2056411) (lf 2056411))) (node (node (lf 5972959257) (lf 139646903238776) (lf 5972959257) (lf 5972959257)) (node (lf 33539064438813) (lf 1144009971320422446) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 1022413883174158368) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 8560117995003019984918) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 963883575726948380) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1008908578629353530) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1022439173821022268) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 8560181050895361425440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646761) (lf 117656804573212) (lf 972891874896052304) (lf 1646761)) (node (lf 8707709974640019669132) (lf 12214730806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 1144034160576233562) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 747674510131773452) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1144014369970962486) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 6862999537914772619308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1022407285298987028) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678942) (lf 8191075026037589147668) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10404369013426366930962) (lf 17046683676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1135011022429913260) (lf 9298086853637220974644) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018385) (lf 1022418281489170468) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8191075029336124031002) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952419553286) (lf 1008926169741606940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 9371873843126332932172) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1022435875957178438) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 8191291207615796346916) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p31490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc0f941ef807e07ba0f8c03f03e10ece02083b2869b1b841a6434f8dc20d3a1a9c6e106a51bce36d86f28ddf1b6c37746ed8db61bb2897c6df225d44ee36f913aa22b014488a50d1808243428d7c7f908e946b606680952357025c31051a98ab6061a7a1c3cd0b6a0e9434a4e419c823b5c0ca8f42893b127424f8030a34f186c30c809d22194186801901906163d5a808d0610b7e40428d2c097019d097e31881df04bd468e02984e2a2e700a42059172a3433a6479681a11fa9467e0c681a11ca946768cb802b0226081c192519ba33606940d48e3ca3373cfc0d08eaca333398477b81af1fa9465e027805106493cc67988faf032a3a723dec5b10c961adc0fb85c28e531ca43de51958f2a0a323c7c8490f1d425612090948fe721243f95193a322397c0ca8f74a32306340d08e4c85b30b6434a482d8db209041c083428f530b9441688490f5120ae12f878d905621643c647978f2e1f0a8c7c2111b4d45de8bb8062a31b018c8bb80ac906320c442c87f0a3170b3c18e4741909220b205fc04510b61d0405f5189808a02fa397c8550e5e018a8c3c7ff037e1f343b9447388e645568aa8062a30b201c3acc85b0eb1460e3828818a2c305c48b0484f90c2213c33b5181886e131448d517f837e45a68b4875ca2fb20243a7c85d0e9d45ee582835d162545e61ef84f8a2ef459439651758ede071a62ec105026d30f662e853f0a82150c61e4c5da2ea31342a58c5ca2eb15342a78c30a1d730fc2a88c548f6b0ab419787b50f3d1ce68758738a2e70f3422d47ab90b21eaa8b8c6a310a32164428867690172154405516f8ed645b642d8740a2d7202c8b4c8550edd45468b4915118b545a62a685511891459e38287c290071ad426488030b81459642e8738a2c705cc8b0c0fb0101457e07e8080a2bb0d7450e515b89f21cc6031873110194566031847522ab4554397515787c6057c2cb84f908ea202c8aac8550ff1252e3a2877990aa1de24a4c949129602028a9c0f3010106260ba8080830f06240128186a2a3153c61d514f9c361be46f6514d864a0c740898167028d12f610c81e0896b12d433e84bca2831b7c28f851d0c2a4502856c6dd2159452e36e86bb0ca61c0287dc6df21f5452636d90faa24b4494380480190b2200241ec64508c2181441e843c8ceb1b640bc852d0ce91f1e3e787c6a28f0acc14e514587f217da419c2b305411eb63d68705909220ca305c60b0c0e1c128a1c37f073145063428706a27f124429f850ea20b16c4882513d81e2033a89dc6190d1e148289cc3b70b8144de0c981a51dc9443e370910ea26b0b3c88051338806109a898c3f5010144be20284950a4144b63b8912b8e62018a894c76f0f6b21543da483d907a21843f7480f901e1ee641187b8a24f17342f947298e521e2a892c6870699206e1b8881a90832104302481b8dc21bcc378860f1035217e378867d0a351c8e391885e86a31b841278350a247093c31048638cfe1a4c25b481390c6204a890c07900fa073288fc6a5096d447637082cf0699446e37082cf069d446624b84990061445e370870686ab1b841aa44e98dc21c12271c4e90d0a138a2e2c5b10b891bfe35e86fea22b16cc2db8206a1f3107487c87e90ce220ee394883b0c091e4e302828d107a21843c951138dc20d4240dc67f06991c96392881a902b218440a5111805a0612887c2cf06a944362da85b700611e6612782a08e4f1c9c3cc47958f2a442e42c8830a21309041465107847a0aa4146508fa11e1812882c3b70b89200e41988491005440e302881910922102880c6170c260d3287fc241058a0d2287ec169028943ee35286eca1f3143c20e881310c61fa287bc6690cc640e23cbc8490f2d43d606a80d3004a01d40a350f3840a195c10450f1865e018c3db8731908a1cc2877c3a107950c0e01f822503a207ba17cc2f90cfe0c0a057c03b04de02ba876c74f21d721743b64181893614720bfc181001a05fa874c0e10379439e088810f0d294396164834ca1c705143628146a1c30b1c18f50df807a0b1c16981308bdf1b0c2f750dd899a134434a50db8b2a19a423950d9807a05b404050c18b9a0fbc86050d783a207b286ac6a905f9434e0288245048e081a868c5b50765433e113822504f143366b583d71ad9432e37082490c4109d601d8275084a02ca860c0512181432602882290101431e0868130a18b087c19550c3821a05b409850c1841200bc1e650bf80a60fbc04050bd8cca19a47f350bb8b661b7435d8694a17342dc058863b04f142de01d80ae8eef21743bb50b3844a42ca85ac393071e407a859c05103a20822858c051044e082a000c011000e000403183b90e561f7642d87dca15f11fc04050ad8cb61c02851c6d907fe05e485187290f7a204c33ac3470cea144a851c7670fd2428c0da50ab87f202022fcc5f90bfa19dc1a1885110b21f02854c49521331b7c2ac9098a14f218c3de44898dbe125428d4483890601e424450a58dc209241b78350a12f18d484b50a38b361072850c6db0c721a941bd86eea13f0b24180509d8d8a1a5284dc6370de5424e8498ca48ac71b7c24d85632133102428d47bf90c21efa84bc0a304c542561618342a1271c4465450918e82216c3fa508f90c220f2846c6dd0e09422e16283468bdf16cc32b82030bad17b62f6807f0bdd) (ReplayFast.packedGroup 6 0xfa487a5273839e0782938c26d03d949be68b82e31b2149b61249112a4d701e40e6510f849e443a934c0f5016d499e0b2814aa4cb03bc06952638e9e1d6a930c08d0309497e07680b6a4bb0874895525b849e42b43438354a4b319649255249859e49249255257869e444c34386170e01495639e8752a4a7093c1aa5251970a320c0ef8b20a49f044c0a3524d98ba081c013818497ab2f5422f8bcca4971afc38052498c2e0d52923c6a90d29491631c924386f61bba32ac6550d820f1c2e8524187f617da91fc1df0d4616ea91ec2c110a148ee19982c721a948e61b791faa46f1a9c37752358c721bca906c3712416483437752338d7e42b2918c6a706f21bba917c2d1040d48b612282a0a4570914310522996ea117c5be52278802194421f47fd8f461ff2880c703211a1a1c880522586c6289a911c08b0061329635b86b1194948861b6908d0c2e43928ecc6a123b1487e0b181448f5b1adc0fb87bd0f5a0c3a90ec5b10d6e2142658c70d0e2e32c2646cc8d0e2e1c246484c8d99621c34646425584aa444a90dcaef15a6486638b8aeca42f44b40de52158e5e1d12909c16902952e569098b9506b62f9a909c36906c62daa908c4030ad9483e03b807b03994836303860f10b5482e33c867f22021c02904c65b049e216a903d20706d20d945935207972a0dac580520587f617d2901c3b30969480603a848ca3ff05940a251fd85860d1a8fdc249069947e61648694a3ef025406a51f5849247b28f9c25304aa44628f8c08f216d47be202851aa3db0db487251eb8912183487d51e98d76194c38351e7892a12ca0eac1d503d5479607982a0a3c70e841e451e18ca61aec1f683fb0ba1477e32986bb0bae174411585f6a3bb124c25940c784a2031c15051db876612ca8ecc3690dd521068818840a3af0eac3ed8062a3ab425422a51d3812603328e8c6bd0e05473e11b85f4a39b0a84151824d0411472e2648801102d47260b68130a38f093c1a651c5812603528e1d0e70261470639687a3055946fe7cd86cb1f7546f63ac8720a377024c89e51b98126033a8dbc60d0dd90ade15b82b50101210629283ff108146d632d908ca3671af485651b18cb242328d6c6a50de1467e07980d2a33b1fcc40c51918c6e1bba8c6c6590dfd45ce2678506a2c31efc42451578c6e1bb28a6c6590ac21c1a878c21f21e144fe11681f2a273181c380450f8802143a892c2bb0572020224dc5570936146a883c2350be943fe32c87068fe31fc440084c8a1f303c406944538c2a114a87ac3a10799436e36b90f8a14714b485150b98066463241ec3fd1079425602691aca117007c8b94c5d85a64672401c5b1100519d61ff867490cf465c8a645fb807642e22fcc5fb0bf12186074915690bf1ad489c485d8dbe217a42dc6dd224921661f190da90ab06948cf485383464642424c6d9212921160238c5c908708cc8b048418dae44fa25ec037097920fe32391069073013c87a4829870243fa091c035024517062d885c083c700dc0f141e1806e07821d5c03907550eb601c83ac815300cc05440ab806602aa052c0330149029e01980a6815b00cc0564139808e04e209bc047026d04f6023813c8277011c09d4135808e04d2093c035024d02f602280bc8183011406040c5808a0312061c045018507ee02481fa83fb01240fe41f9809207e2094c03502510ebe01c83ae83cb00dc0f241ff809207fa092c0350249209e36c908a8777012c1dd43bd80960ef21dcc04b07710efe02583be8b8716c42e147fb90c220a23ebc8450fad1e1642287848ef721143bd473d908a1cf23d0c8450f411d1e42287468fc721143fd47e1908a1f8a3eac8550fa91e0e42a87828ebb21543ae475190aa1d423e7c8550fc11ebe3e787ae8f231f3c3c847698f9e1da2402c82710091fae41387ea904b212442047a790b21e9a3e6c7cd1049207e3e6881e8fb71f343ed48118f9a20423ffc7cd0ffd1f9e3e687e69047208c41c47cb90461f2a3d1c8230f451e1e41187868efb208c3be47d39046219a38fc85d0e3d1f2642e87d28ecb21743b2477f90b61f2239ac85b0efd19de42986768c0b210c3024733907e1812031c73500c51cb639980628e571cb403147218e56018a00cc72100311c7e38f801886871b641a143498db20d221a2c6d906890d1e36c83468dd71b4c37546fb8daa1bea288c6d70a21145636b85148a1f1b5c28745138dae144a2ddc5af0b75469602691a4a1fb013c87e513d809a44f2274c65b09d11bfe36e86fea1c7013c87150f380a243ca057c0f7015d43be02990eea1371b6c84d41818dbe0602872c6e121c9435e11290d6a18700f486150c184564302863c03d218d09d607c8274840b0144102420780a2081a104c05104110836028820c879b014c1e643d180a60f421e5c05307950f2602983c8879f014c1e747038dba1c0a380c6dd0e011c1e36e87068417014410541ed807e07b228fc6df0a3d147636f851c8a471b7c291451b8dbe146a290c6df0a411bc636d86f0816b00ec05a40b1807602c20ecc5b703b104c601e813081a3013406840d5809a03522ebc5b30bad051e02781468293013c0a4414b809e052a069c04d01a5033602680cc819f013406740b3807602ca05bc03b016d051602781448bab16cc2ea45d38b66174a2e8c5b30ba107ae01f81ea83e7)) (q (ReplayFast.packedGroup 6 0x2dee2df8b7aa733053c612c10502692e362ed8c24971316cc5c48b8d0bc22e2a9cbd3971bf60f74707518fa732463c6c841e1802607829d0c2e324e5433e30d93a10d1e1a442d985b70cf6014486782090606443417e831102394eae1888208a75344ac3a98124a74f03b49d2c08b01994e8e9be8d16a74300fc01d827ea73b186c34885b70cf609f413c93332739029604380a4a4fb16dc93e539f81d60374677539d85fa07ba632c309061636625c9c5b318ce31946304b9197262e429cdd39b1a0e0b7467f539b85be0b846c05399843a085c6bd539787ca0f846fa4a119422068c0c88cfa9423341c0c68d42941b03840748cd093ab283450849d393aa17744e95395803e01940585393944635629c8c2f126f54e3e024804519c94e3604580d09b27364c6de82131b4d364e11082171b2521e61f68878a7170a1c67b53898cce36da9c3c1a51a5d4e1670c81931aa9288e2d98a229a1f05440ab8d2d26fa343a9b0c50b1a5d461609b918509e1288e5119361142f17842f38a169727176c5c95383901a13e29c0d0c700ce4cca9bec16326f94dfe8b680bc8e731ce40df537d821604c29bdc5b7267528362d98a0d0bba282a9bccdcb0d9e3842644d3771902179c64453778bba178464147a5a14e1e929bac02501614dce6a08d3b05c233ea9b8c44507954dbe2dc8d68a6db054409b536b8096011c694536981624d9e0128130a6cb1a0c34785b30b6a139c272844307954d8e9b186c90d9637229b1cdd10d9a385a9b0c5b3143e177450c535fa6be165c2c88e10a6bf38242c68e06a6bb16dc11881eea6b7112494050d1a63a434243cc5b30b6a133c1e6487790ee21e4040535987e20eca9abc30b1a354cce01e9332a6ab1a0c348831ea6a7364468b82e11ba1288e2d98a219436288c2ed8a20935716cc4d689ab0bb626a29a8c3f101f2108c246534f8b6601ac03485f0a69b38746bc8193034a4cd46ac8d1700ce431a9a5d34b19aa0684688534b834a06a465c4dc39afe16e46e15349a69235c466a81a1031e344498d8d50a6934d2465f8193034a32f498d8cb8a69306a40ce81af1a6e4c6c67e5347941a176c50753359c3a064c99a534584120a729a1ce0f0cd236f299fc175010208cc99f534186060a7299fc22f04f54cf607c8484a67708bc0f750eb82ae085c9694c3d8dea30f487553399ac2356c1708cfc9a67380c70a84c51a654cde1138206a66b356470e81a50352345c66c9333821a4cc6046910ca65f16cc03e807b0be14cb61fc932b81fe122a893c3ef224d4ca639884f0a64f0cbc40784f4a64b181c30782a0a6471d3c09351278456449a990c7d71019438e1148208862f438c18b8144a63f07440f5531d8d4a455a73dc0f7216d390e73d830d1c853fc60b581309e073e0c73881951e053d3e7fc8ff1061a3d3a98dc16f218d4c6607a842ca62f101428f531589221452989c5b30d82491e249924690bf16c442f531182ca051a987c663087945d639791748303155c0c0530d840e0c723ced1650f3919de0ef86770e8216ea985c83b0f154c264128676a60f156c3835305846207ca981c3790de14c061db880290970b1c34a47eb8fd6212a97fc23f06854bf631b9230930308fc4c052fb8d861a5297cc1d1040944ce23b9132a5ef1a1c17d484d8926141a3c8c79110994bd6140827d03ce092c0185093a1263222979c483091a03cc22d52f18b460732977c19d0e8549d60158025028249d2976c28b03f14bae17081e0a5d3045c08a8694a5cf022c07690b701624a0406684030cba4ac2972c7e70e951f3e06f80a70e761f3c21b83b8a5c7195c14e42018056009c0778165019a08040a24431820a049a214c4310c1a10a28c3c0e9230e11b2970c12306561ee43aa52ad87aa0e7c09292ad07554b7e2df81faa5bb03a43fc846d08664a0296dc30d0b7e07f23c4c5bf03f60efc3f38788a5b31cd40fc828301994b5e01980e50e41108621083b2a5ab172426a83cca5a703840198047020a1cac3a792cca5a3183c30f842ca59f068405652cd83420492965c107031a0492964c06100ba10dc1dc813b258f1f9c3b14459873e0eaa229c45308b14b161d587db0e7d4b0e2fa92c180f6141a95fc0ff09194af603a8506a57703e424552b9a3d246c41e752b7880a122295ac6790d0a12da959c6070c2a10b2958c63b24554abe8b280aaa55b1f6c3ab52ab82e6141a632c5db18c94aa603f8077091502fe04480bea54f0f6c39752a58d7e1c0a101c6c30cae080c2e952a38c1a187c13c52378c7248da950c41f084a1882191c21b006e011c0a9912a86370c8c343831aa53f056c08284c502714a760e7805700b21e1c3dc877d03fa0cb42ee81e2a53712942558694a527053c08281252526462294cc119011a0d2c0c552978e0a19da94ac2d3059a0cf2949c7510e894a4608c8694a1cf041409242f7846200ac87382f703dd4a3e03b85f0a51b17242f94317862e1a52410c107032a04923a3c74710414a2e22184dd07914a2604680b0a50f02640c24743810a462405391650e854a160919263026d4a0e04280c0a503022c07680cea4ff1a443418320a4fb08b40f7527b8a5614bc4e85131808244c200ad12b00c61d7c3f38139002a0ee2238c089231111ae235805b08e149e61f18e0ea4ef37fc6d085bf1c2d49d624e84e4a1eb) (ReplayFast.packedGroup 6 0x173c17b85cb0be5318e0b9844a8b9f07742e782cd21a9173e01581dd2032086c7f9820f03dd0bae0158205040e0b4c97d41dd98c640b410e8ff30056083c0f7820f03ba00ac631902d042e400c104821d1fe6008400e80252232018402e81031b5636b416d82cd025a0bac9898f0f0b9e049c811874d0ea61f5ca24902702ea2304283807907e60fdc8109433204951263ac83151eae017408193dc98c7008400e802b004a44640ee820f1b5636b4a248f0f18c6408c1f7916b200608447f981ef251a0baaa24c12d2891318e0ee83151eae083ca2582db2646409c262820f03ba018402e80592646409c19e817118c63f1aa25c1dd062a3d5c02e820f0206049c3a687592896408494a93dd204d4a561fa8dad02ea4a54a1a544da62617caa25c1dd062a3d5c1078dad288e409c0ba943507f64a5699185f3252a4c4aa23c4c500c20174218874d0ea61d5c3ee87d71022511c2784c678cc6319aa24c16d06794c8699084f0a64705d419e516b8b9a0822631c59922d6071224ec5970b02409481583eb08860f22189c205200507769918ff30422400c10e902d224e408c9918ff30422400c189821d205a0b4c18283151eae018402e820f02060094010801d005636ac6d681dd07f650d425f849d02721a543af84ab0fc240841cf83bd0b7a17ca0eed02326463fcc10890030626087481682d3060a0c547ab806100ba040c0128021003a00ac6d58dad204e131409c875b0ebe1d8c3a787c90fc2204488c84f10d2a139c3529447204212c47879029024e04940ee853518c5511e030820f073e0ee41de83ab0b7a117c2f983f9204950de0ca9424a6470c1418a8f5700ba040c01693230d860c4c3629003042e40b4a1a9027286e408c26281390eb61d3ca2382db05e2049c7875447841e00ac0f7543787de0f32a1ac17507f650ae4608506a647083c0158dab1b5a1264a15522d8d9213d218ac20f1b5636b4916943520320c4418a9322a86b50d410a821b20060c0c7f9522d841e50dc80c8167245a0cf2a22c021003a0fc48af544387563a0ca20c411287b03d4058543b897e052aa1bc20f005636ac6d682150436088c8018ff3205a08242e592e90d520c0aa1ac10b245a045486a522da86a083c6d58dad245a0c443619323a00650b41088ff2a45b059ca1a81171b5636b49169003042250ec7f9522d85b6042c78781131f1e017402c8103245a50dc7e3522d841e059c085943d205a50d42e69023005643cc10285bd05b63c3c030805d0206009491680ef019e052c21984bf077e4c8c3ef522d8506042c78781131f1e017402c8103004a3b2c91693bd0e8a1d4409181951d0650fe07a90b6a87b50d408b8dab1b5a087410b82231fe6400c80c831102ce50ee17586c1029550d6107802b286a40b410b822320064eac80c5439819e3b2aa1ac2db02163c3c10794350be950de0c681230e9e1db40de543580c20174081802500f20fbc1fc83f52046409481081270ea61f5ca19c4592863104420a942f81623a0aa16c117005650ae17581ee8e8f0824801455581be10e42bc850b23121d1c2aa5429a466196c8a590e30539509e0728415014d509604380a6a787055c9e1542387ae0ee28bfc15122fe04daa10c2370101507e24a8520a83b105c814541b82a6088c09a832f28331ee43b04c25829e498c61252598ada49642b754178c1a116aa0ac0d92311504e0ba90c8a8230fb41e4540f8e9e50363b681c6a8174b9c76553c3820a4f0aa04c08b01da02c2a03c423016123064608398a80b0e7c26383b8a807142c0ce897091830e5428184fb0a0a23047ab81cb028e052c19b93f8a573125428e48c18b46167c815850309f6141495c8237239e47a485a81cb0df222f646088bd01014ae6812902b205a198c85a86f9157a2bc426392b92045500637c8af0a7ff0fdc2d18506a7fb02342fd53fb80964a9a9fcc01d00420202179c01b003e0202175c2f305d61a529fbc3d7086a11b29fac3f701fa12121d1c3a307651716427882f0b89475e025839f23ad4fce17791c8a597055c96553f185de430a9f7c08f012218829f2c4d327c9002601a81c70eda1dbc3a7872f00120492407c4f9101e0cc29f6c439231114ee374853aa63f089498f53eb886e46229d4c03527514fa601a815b07c64ea28aec9c322ba26a29f3c39f0b7e0eea9f2c169249d4f8e07690b6a74b124c275444b807603d404044418882112c310523787aa0e7c1dc83ab0f921f7a8c6c45308061144959865d27490df62b4918c852b0df491b429185220a5431053e1820e066495653df87a601e43e88459082202c29eec4c5026d4f6e08382e1024502a612d80a8a2d745ac27853d982d2134c0a353d780924f5639693d38f720caa9e8c04907b616fc39693cf8f0e07f292ec03702aa011c1f3925c89b7136c08b8146a79b086c184832aa79711341e453c9840e009c06653c78422073c0f15263a4c604929e2c7e1225600141dc53c3834a43b60df90ed02494f061f4844d23c542ae07f90aaa77f00e41ef912aa77b022405e485390a638ac0c88e32a48718e433d9242a777131469a53b98b761fec41753b7863e0822967c0e1259d4ed670b85811c3d4ece049910ca68f4d1c5055331a72a4cc293fc04f00a249fa6dfd39b1afe36fc1718d04a763036c67753af8cce35b29d6c4c11725))) (q (q (ReplayFast.packedGroup 6 0x167c814851d280640aa1ddc13f205a318c81283e502e60774787805d0206008400e804b077640841f982cd0102172606b93a88777012c0898f8f07ca00d402e83bb1d06065404380e522ee509a1ddc1131f1e0094a2093e120510776787814d00be055c0a7815b1f8e3d5c81381131f1e07747418195010e172481087cf20460e7c1dd902518c70fdca2347cf87da4a822e4c1151b5636b41f9929b09b250aa1ddc415258a509a0eecf0f029e3d5c0ac901902b6409c0ab8fc700ae017c0a6813f205a0094010802b01ea112c1f683f307ee408c8109025062a51040ee87dd0fea198c23741dd873e4f9c1dd90030b7a4eaa09fcf0f0042172409f815702b63f1c6319026827f17248b581dd027e3fcc787803500ba040c010801d0f9e409c1fd90bf010250ac06b80ed01f212fc765902524c621147ab811309ae3e3c811808907ae48549f550bf820605a40ba8f5720320b8409187550f724a7a3e7c5c922d60774787805d02060074092874d0ea61cd43eb90c125a610443e7902107be4efc22c83ab2046005c1f790bf224e17cc80185bd03f607f414193131f8e036c0748ecb204a11149c6531382ca05c483052d39e1e07748b585c926ea430602e810301ae03e49f490248f9f040c0928757102245ac02e8021084640a481293e907c6037c2c480d701d23b2c27891311f8e12fc0b28f570986131481593c12045172678781dd22d63a0c2e487cf204e056c2fb805d02060f4c1fc943327511f3e8b5805d0206008400e83fb095640843e78f57029e04943a6875921820204a1580d7097e4ea41ee9025288e4db47e350c1829e01740b990c11f8e408c1ea92d28f9f0fec8b5805d0206008400e81690102035c3e793a907aa408c950c4d728551f3e0898f8f010e00741fd802102d2020402f815702b23f1c80c9447254203bca1a90251d9612fc26b9023073e1f3a2e4cf0f1b5636b42e4814f02b605647ab90272032512497445c99d06077478781030042007409285c901ae038407280d91f8e409476583f9288e02048138165262650748115313a6263d5aa0ec025255b111406745c9804a008400e802b0b9213b488c84b68b933c3c09f8ff303ba3a0c2e4916b020601749d483d3024a1d3c3b69027283a409481494471f8e164c0e343a988220f4c1d483b3204117268b5810300ba4ea41e981250eaa1ee43a9873d004200740168dab1b5a029c04380851f1e3b2c089811b02323d5c34a85c9204e4b5481183d7204a03cc040817520320b8494fd3cd203d1726081805d27520f4c092802d27d24c4c8129023088a17241e5516b808e45ac7ab50d38eaa1ee41984c6387f6318a0eecf0f03ba3f1c2e6c1a52051077678781dd059a3d5c09f85cd05033a0c0d7902884ef09dc30782808b9b053c7f9805d02060094010802b089603d485b817302e217ec12b90272032091417081270e9a1d4c3ac877b24e6400c10290d3060a173494f9022859b00840898f8f031a06547e38e8302ca112a0eec07907a60fbc1fc83fb07ea408c81290272042056c0ee82cd1ead07761fd902707ea40841f79023073e0fe481283d300f2009426281dd0fba508c18ac433086e50e2166c03500ba00946d58dad02263e3c0ca8e8325ce02c47658411059904fe78783151eae044c7c7813f05ef066481442cd81be475a09fcf0f062a3d5ca16916b027e3f1c0b282f700ba040c0128021003a0b349d4902101ae020485f83f92046409495680e5082250baa16cdab1b5a056c0ac9027203250b4a24c4d9286945ae015802d009601248b590232006050c1f785cd07990b3618a8f57027e3f1c0b282f71e1e017408180211b5636b416691312046035c02593a8827f3c3c18a8f5702263e3c0c6815705ee01740818021003a00ac6d58dad2892512c81283f9010204fc8b593a901c2036ca27d40b1d0545ae0258049204645ac801544b862a3d5c0898f8f1e1e03a4a26902702d20feca25544d81d206340ab81032899512678783151eae044c7c7818d02ae0bdc081807900ea035ca2490252896409ca26c59721d9512e78783151eae044c7c7818d02ae0bdc02e810311824ea4283804b09ae408aa24c0d702263e3c0c6815700ba040c0798ecb008a4ea217bcdab1b5a0bdca24447d879211f428343159b5636b418a9449859a408aa23c17301fa4fe2860c1731f8e05d4081813326da04d425f830521824182950c075089603f4741841520494a369508486859b0fbc0128021003a00ac88c81ef059a1aa49468694862b3c3c18a8061204d50ce072902480c3053c01580612627040c3a692fb8eb24f7218ac02b062a07ba964c021003a035c040817520324a56184901e85ef0f641ea902705ee40822e7c1390b974b1c1de4315859a0fec6d686a905fa5134a1a42f787f600ac6d58dad03de0b3494d90d5252a1b0c2f9406180c210c20eec14f008e017401283f907ea409481092d727be3a0a02ec02b041e0c547ab81dd2032086c1118ff3205a173c1f783fb07ea408c813902100ba3c3ca23806185b607ba02ec3151eae077480c8223205a173c1f7902307f6409c26283f520420e7c1fc902500f2086c7f982152006018402e820f020600940158dab1b5a0bdc2e58209060a04e43af92c90fc23b2c1dc8433019d173e0ee9019044640b410d8ff3042a400c1078dab1b5a) (ReplayFast.packedGroup 6 0x3c3c03081131f1e3f1c0c682cd027e40b4000902707ce077402e810307760fc49d48021003a00b4025804520463b2c22280f30792050404043bb859a018408b813f205a000481383e703ba3c3c02e81030042007401693a9009601148118ecb09720fac22280f30cf20204945927507910c4e07480db01c24094765935b1d050b36189902301ae018409f902d0002409c1f381dd1e1e040c010801d07760204166816702ca40647e386cf01d2036c0708281204a3b2c74184c126b640aa1ddcdab1b5a0eec860902488fb1b2427c43bb80fa0c4c811806102263e3c09f902d0002409c1f381dd1e1e0174012802b07e240841cf83bb1d064f7c3ee847d077a16fc0619003060a0c4480c86cf264d11f60128f0f03ba0004813813f205a0f9c03081131f1e0c4c811839f07763a0c06b84c120564d6c76580db1f8e0f062d081cc8777035c06c88211d961d3406787dd086611241dc84c120550c4e06b8061004a0c4c0a093f907d60f0481280cf07750c4e03081131f1e077478781031b5636b4189812510420b3474192e707d611f2189c0d700c204fc8168001204e0f9c0ee8021003a00b43ab8811062640841f4808102ce059480c8fc70d9e127427c431380c2044c7c78001204e3c3c01683131f8e513406d90251d9611ae1f5844507910c4e3ab88110ea61f5c3f1802d00c20c4c81580d7027e40b4000902707ce0774012816527f20fac81280e501be15fc7418ecb22f2510494083af0866179c235431389ba1722030c13f205a000481383e703ba3c3c02e8103005a3d5c023806127520c4c25f84c3098a40ac81185c98b920fac81280e501be3a0c765844d25010c4e1f386c9050304948be84f4818716f42df874680c33d5c023813f205a000481383e703ba3c3c01a805d020600ac0619023098a17347e3806120420a0406b80f501de03f49fd87211d063b2c81287450fba1d6421b9283077e04e414185bf060a0c4a030c001204e131409f902d07ce0774787839f00c23fcc2dc83ad0f92202491642819e1e00948799025280e0a02879c13f205a000481381dd1e1e485403e90f3205148561f3805d242949ae36484f681873d5c01280c300f20fac1f49025204250c48938001204e3c3c023813f205a0f9c0ee803500ba00ac895872b0ea61f2421883af05b616e40f78ff2a42b011c01a921524d63f1a90ac0e9242949ae0238035224e498e99485750399449e6d58dad2183039489340c39eae011c09f902d0002409c1f381dd1e1e00d402e8021003a030c25f85cd1f8e43040ee88451e1d48562cb9328a1831d7c3b1912b1022035c8608080a1e7011c09f902d0002409c1f381dd1e1e00d402e8103004a00840158dab1b5a06bc74192e7089603d47658171216e02c480c86cf09ea201c4068759225604e406f8305262640948798205083e4ac2061cf57018600b4023813f205a000481383e703ba3c3c01a805d004200743af87632256204406b80810b9240ac26185cd1f8e43060b8901910e71b3c27a45c98792110c9e5847da04a0eee06f8eca818700b41e484331eae011c09f902d0002409c1f381dd1e1e00d402e8103005604dc09a84c3060a40ac22193cb204a3b2c06f872122da030c141820504eb400c186901e8003077409f902d1e1e00d402e8103005600b46d58dad00023f1c13a902307da0eec81280e907ca11f416681a11eae3a0c023872122da1d6409b8135097e0c141e484330b92081414180c3281517268308175285511f609f902d077640941f280011f8e03a413a902307da0774787803500ba00b423e83c9086621cc7ab81131f1e17247658045242a11c2439c0e900ba040c02393a888fb03a426b84cf1eae40ac2c2847c8b933f1c0748f0f006a0174226902b0b0a21cc8ba447d808e45d21ddc27520460fb40008021003a0eec079808102ea0e5a1ddcf0f00023f1c13a902307da0774010801d1d960eec040817507390eee1dd8f5701f23a0c04280db005a17341f68103252610cc1e484bf0883498c9b643bb80ea0fb401684d708f909d60008fc703ba04fc8168f0f00ba040c02583db077640941fb85cd04ea3d5c0b485c927f109d60128f0f00023f1c1dd90250b9a0fdc0ee813f205a01740818021003a00ac6d58dad2182035c07092c901b6020474181351d9605d43b0875b20321e1c3a7812305b60b847f9827503d6099c220938d05064a3414c926aa51b0fdc94650c180023f1c78785cd21814a7e22480f3019d49ae80192178b7e07fa860c04b00ba04fc81683db03ba3c3c01a8001242e3f1a1ddcf0f03ba00047e3813f205a03a401a805d27f61dbc0008fc701d207742cd81c48003077409f902d00ba008400e817318c640941f283bb1eae011c8609023000240ac2cf926b0896020474180d701de4b5c765916d086e02148c4526b82e649aa000d0c120460eec7ab8047027e40b4631902507ca05cc0ee8f0f006a01746d58dad098e10d400083f320420e7c1dc87dd22d71c8496b912781be513a000c435098e011c02e8021003a112c0408e8301ae03bc96b80011d9645b49f550c187763d5c023813f205a318c81283e502e6077402e8021003a0fb422580811d06035c07792d71d9645b404290bf27da40aa85fc3ed02e6133c2cf8506877705cc0108113022e3e3c1dd902307da135c2258e830a0e)) (q (ReplayFast.packedGroup 6 0x36b49ed874d0ea61d543ab87dd0ef61ee4408831320560c541df83b9002e0e7c0f190210bba0cb418284f50296409c26c929a862b000403b8025086610eca1c431382223d5c0858f0f006a0174025827500020eec80182251fe608a480c81131f1e4f6c3a9912b00ee00941898fc7093a0c542809024893b04447ab810b1e1e017413a87530eaa1ee43bd874d0fba00041dd9003045240641128ff305c208ac81683bf0772005c0f185dd06610eee24e901904ea04447ab810b1e1e000408185c904623fcc1708127000217241188ff3039e127480c83bb1d9601dc01280cd050601743a6873503f20c1c80f45c987763b2c0008077004a033c219902d0b7e0efc3ef874f09ba09d40888f5702163c3c0818124893b0eec7658025000201dc0668283019e10cc02e822f046e3fcc81681cf0f110eee0008077004a127421983150876409481584dd02223d5c0898f8f009609d40858f0f006a000402e85011f8e036c895872f00c61dc439d87450fb60eec0df450180021684907449d82223d5c13a810b1e1e040c24e801707721f7c3a7812509bb04447ab810b1e1e044c17b8f8e893b012c13a81111eae042c787803502263e3c000807700ba009426e83bf077216fc1cf902d204208c411b8ff320321274895872d0ea61df49ed85cd032a3a0a24ec00100ee009406f80d9093913760888f5702263e3c044804b04ea042c7878035000201dc02e8103004a1f7c3ee871f0e420e7c06f80d92042127681294071d0509d60888f5702163c3c0898f8f000201ec03b807f00ba009402f805702b60564813901904521f3c11782372006408c7f9902d0b7e073ca1584bf09a640ac13a8ecb011210ec8c492e5077d09d606780cd08660a0c3c44111800201ec03f8111097e09d40aa844084eb044425f800100fe01ec13a8441a856409a08dc11b252109d608884bf008e000403f805d020600b426284c3204640ac1e485c9088640941f184411f1e0434787803522561d7c09a849d045209d209ec0850279127680c8111098640ac2629023005a000403f84bf0792110c81283e300ba011c2e484411f1e0434787803522561d7c08192950269110608884c320561314811802d000201fc25f83c9088640941f193cb1d9610cc2e480470266017408184710e8a1d743978135006e3fcc117822520c104460888394875f0a2c90b413d81b2029a088c4411f8e42d40008229200608bc7f981cf046e40b4088807f00ba00b4186813d0ec21e1c0fe92db25da16f481193711d9504f6081813c822311047e3800102064094088805f029e054c0aa8f0f2032409c1149003075e42d4186813c875f000411b902d045e3fcc03b80250eb61f2425690210b7250c41d74111808e0174081802d093a3c3c0878111000a449c09b875f0ec613744089021205212b4813858909e1127601a804700020174081849d224e2114895875b07ca1d3c8168231046e14022a9c5790a16154a2e6c2e124e6095c85b4501a0323fcc1708126893b1d7c4224441893a3e3c0868f0f02a2040c2e68440893b040c9b687590ed612740a8850103811d1e0e781f88a03164c81444dd80720f74895449d832640a21ddc575011201dc03f800b204a121420880a71d06108c81082cd873e0f541d541dd804200740b783f7010104fe39c80a680c30fb4040400180020e62005c08927d500161e983e507ae40b48118dab1b5a0f741f19021027e409a000c0010222043c010802d1b5636b40b5800b204a00149fc844b1d0601841f283dd07c60f5c8169021204e408c09fc4ab25aa1a52030c10d1f1e03bc76580d7027e408c21b8060827f04347c7810b1eae00cc023805d020600b409f902702aa1c848b6875908e204dc21984bf079104fe0868f8f217e40ac21c8061a052105c977400580c2001481383fb205a04fc3659018827f0184002902707f640b40059025000205ac088810f1b5636b409688c1095e0cf481486950d861afc331858f01874ddc849406180f200040b581cd000a409c1f6902307f640b400590250002042c7ab859f0a0240ac2638c66800b0f4c03c800b204a00040b5810b1eae011c02e802d02aa001481183ef07d240b4810803900c212fc261902b0b9244ac40686c9039a15d427c40618072042c7ab8155008e017408181370ebe449c89540058002042c7ab8155001640940818061000a4bec0858f5702aa0f4c06140618002002c812813f20420fd4816810b1eae13140aa83d300c2201c814858924d504fe0858f57098a0f4c03c8025073e04fc3ee8315077104fe01c810b1eae0554061c04700ba36ac6d6916a801700040b5810b1eae008400e8c6301fa51148138081204205541e983f907d640b481184c5073e01843e8800a80c300040858f57020600ac3ee8759077a04e418280c28017000401583ad0b723fcc09681ee800301740818025004200747878035027e40b40ee8001204e0f9c03081131f1e0b341dd81650016409407e9445010240841f590230096475c9d48411032a50ba005c06102263e3c78782f700c20eec0b282cd027e40b4000902707ce0774787805d02060094010801d275204940258045000e002c3a990231d961cf43eb80ef01020fa4810942728850eee166806102263e3c09f902d0002409c1f381dd1e1e01747e3818d077640942cb80088777) (ReplayFast.packedGroup 6 0x1a529e6c03f007a0c02316c1630c591e4e2d8864b03ee1e4a9bbc6d90f7e4dda9e2c225040d4f0656c8ac50a9e2aba891c6dd0cb6448a9dcc67b0ddd4dde9bb884ea75706b472353a18ca61742915c639248648aa9cec40508590b9e08f82e6a71b16c432484011049127e0a1849f02394dfe30c8694800b0f9c00253778c0219cc1a15375826607d41925371a2ee04f2998c67d0a414c9e0ca8e68a6430f7c00246518ca2209298bc05100a6175a3c2c1f90f0a1d7a41fc1f7107d49ee0e882068b8719042f086ad0b8545be8b781be827f021c070818f027d0b6620485590a3d00be016802f05b1106e230841a8bdf0b4c0184203840649ec2f7531381d245fa985c07d00f617da97fc22905354bee0bc8acea5f346f49b641d98596076296ec6530d76174a1a4c6d9102e207442887c70c020d22123c72f25b9076612381d8a5ef00fc01d8276a5df156c98b52ed805200b40c145a787e6169a975c477080610b291ec6b12479407621c901ca5cb028c31a8260a5c33ca474a81a11fa54b7e31a8824a5b706b40d78fd286e70924164837306a54b562008514994f326c2ee8ca6a5a7179c65552cd9e263e4c0ca8e86a5933e747e7818f1d1d4b161ff8512a5874fbc05852bd81ee02da8d0c6070c2a109a76fd2bd1dbe06948d05111805244428d0cedf03323dc28ccd1a1233206940d48e349dbf3b7c0c98ef0a57b3f2c789818d1f254ac678f8f9d032a3a3a950c229040d4a6e07c8274a3ab185c30d861f23a940c6767843b206132662f08c988137026c046842ca4e3028c9385295853a44f415252938052033a948c2d524ea0d52946c62b04c14a2e1ff8605104a1f1c40c8674a507023405a527b846e0fbc2fb524d8cf24bda8cac167028d18b608581468b7718b434f85ba8943103c018440d8942103428d41d983ce0762857c481215d20ee0fb9195249918be31785af03be08f41b2883b0f16425a93ac02700560612939c6f30de2181c33c870090bb1bcc306885ca4e30aa411e930b04c139c605183651ce149ae31285db277249362ed87bc8e830b0c1ac92fe85cb1a8c3e187c10e821e9c2dd86cb05c948b619383948417493410545c58b621712004c1570011203e0b0880e8007011c00150db87fe436a00ac3d9002917261ef85c8a42f086c9e950ed82ae43b28ebc3d523ad485610b93d0a3f318249ce51e380964f12867c609219d3d0e0298f42907b18a441e4dad87c636b26d5c3e71b5545fe084917ea2fb05449e643af842e0eba2aac0890aa90bae88a82eaa2f315f49e1516b80de49d28afc3fb2585173616285cc98cf0f9c6334bb182b22ec2403c3f1100d17fe02785fe8017037c00540a981c602a2893c0df27d543ce1f093e6a1df05549ee42f7881a0bda873c2112741343e0af8d0ea1af00ec99850d382ae4b323a1c0d90e85430610b92dea17f086c97550b58a4e49ea658c71919612166075885888430fe421050ab82e64ffa840c5a327e941f6108927290bf192442f506187f64b52815c0d9250540a61169270908b053c42248298db220a23cdc0dd055a4dfc3cd4f0f81da3c3a813c08b27c5408e11292f8a0430fa48f1501987d243ba7f9c03f21ad173611f838306850626119818889e716242e644ef89de017c2794fc781f202da787c08b25021974066401580961314001c015278a000c3af81389dab011c0aa872e9d9703cc22491b89d07197422a4dad8afe10e42364dab8446323e0b0872e98cf058436784f898c703dc13a4c25a12211b25d8c2e102512e9e0b981cc956f477c2f648c18c0e185c13c4821a1a604a2403c04101f2108c040802380460eca3edc7a10ee11f5e11a90aa8133026c04c86208f9f03f4246478981f2501a3b1c2350bed180e07f84868bff05948af45cd87ba104c2e4d3210755140637091f889bb180c2ff87f30e0a10f433185c0894703c484a441b87fa106a24ec5b50b661a3c34184e108830fac1e5442595862adc2a58ace854701e495e429b8546185c14d43bf974e15845d843bb8e1e323a1d4c6df084a023489d93ee82230444213431582ca0c540a3832d8946146a18ac16509b6493c29043138666438217bc029005a12840c18520850303d413ac08d216d092e125809c83c73b54840843720f9044631d90b7085102ce0828c2480bb053c8734005a256203427b4001800a12fc000807f00f61104002827502223d5c0858f0f000201ec02e810309ba04943aa87b928760c1419b9019065e4b8436482e1205a08c47f940178e5e1d148c4400584ea04447ab810b1e1e0004081801720460014059902d046208dc0f18ff32032409c17081270eae204436684f4816704447ab80b3204e042c78780172046001413a810305ee137414042f781661b2481340b3802e078c811400582223d5c000807b00fe001481683e72542409a002c02d02223d5c08b8115000a409402d827502163c3c0898f8f000201dc02e8103004a08ac118823720063fcc80c82e103c6409c09387530e7a1dec93993c704ae0ea4a1b83df1d06408421180b283c704447ab800100f601fc950401782223d5c000807b00fe36ac6d6801707b20f548139021095650ac26c92e8802f04447ab810b1e1e044c7c782f702223d5c0858f0f00020eec8018229203208947f982e1045640b413a81131f1e045403d805d1b56)))) (q (q (q (ReplayFast.packedGroup 6 0x166c2cc907e8e2f1c5c576871927fe32aa38bc7170e36329aa2acfe90b2a3f8aa29c49309f6447a65aca2b0e2a28b2658c7090e162bb2646d453077732c46468cb5077532c66588ad4a8a7513ca28cad50e262bb2a27c711077532d638d8cb2996332c465a515387ee454aa0bc493223d42762f7909c881b061c0c18495004e1032916c607282d1026204922ca89b1964201845aa62f194c35d9316a8970fb41fb8450a89315848da5447809e014c2755445856609ea168c6c505a21a529f6d3ed0911510e20b84390e85487e085921e80c3014c030544195020e1c52d5421859250823dac21f0f69460e8c1910482cf059c927523b86da48ec88d911d021a4a1a146c64b051950f611f835f0dae1bec31a867125151bae11982bc8c6718cc1b586eaa3a7157c381519d880210748ce843e84ab03348e98254a45b196422d51098e1a2b52187c381058a4424416830f054e0d5c91652d589224b529bfc3eb0799441635a91048a471b7c9bf85228f571adc3d551fd86b605e48fe543b8b6617caa1cd14b040d2de614a86bf0d520de41998b7927c51e5e07e81cc851b0e0441681f70f2e0a328a3c245228d50de11b833ca86b08c40f6543381f60af2882c6492209451e32d9146a8630234018530f8c920edc2d88733211e442c3f7930f10bd50be354803f007a0bfaa16c55b0e0517662ec85e710a2329aa15c36d06a544a630f8426967f05740e3912906552ce659c8383167d4dd69ba84ca8ca3090432854278bb62b9aa11c679215950861b6834e99371c3c64d541d94ba0aa452353ff8bc2176c64f53d78cb211429e9c45127430fb41e653778812159c28d53038d8a139a86dc23d21b54b7e1fc9420a5b714bc20e52c587f2473a948c08501794a16135931e903b0fcc020804d01e206223f6c26f18c51fa60b590c68ed302d405b9283257a49a4012807502623b7a3b3ce5d035e3bca2fec02500ea04c2288c3650f511076248854b0a1d06d61ff81790a6610743f487ed10261da42888587036910761ff81790a661d9c288881d0ed21f1c0da88270b3617f420e476782f214cc2c38583036a10743b385fd214e209a24bc4b5092e0eca91fc105275148ae34893d2a43b068496d425384a64a426d6c0df1b5945ae033916aa36f18c491f4b59806e4f5a2e6c2b30b992d3e03b85f6883b0ffc292841c8f5318c491f81df0f512d2e5a78b59076e2d2a8cdc35b06be2c128c2d19b1fd63bfc0d78e6a8f570b143d5882ca153156c85486ed27fe19e430a9306a153156c303860d21334c1c342851a989f48743994bf78c2a146a5c5c703211a19e430386ee930309044c048518d764e82300c38114bd0d1e40b881d10a21f1c3008346970b156c8f74b7d80fa2df2353c6a726052e0e1c08a5896fb01d42434b7195d21784577482d858a20b2590c10525092c7630686f287430e841d9479d8f3a0aaa58cc15523092c5e233843c86931aa425984b707620d2258ac4b70976140c1d94b01876612ea50cc615085d2196232846917ed1e9e2348b708e831b6c91546f787e612ea1a4c12f01010b9e17383488c9b1934580835b132519361ac835f13591736122827885cf46b417383498e121c3c57743458bc2217a173c70f06f20b9c34d869d17150b9e1bd870f0e220d5c326834905ce19c46368b21141e173498e87c5182a1c942968179047e1b641ff86350ded0b9e1a48671091e0de4387835707060b144328329263a1a948a486230e822c744c9849102f22c641a284fb0f8212dc3d382e68e831c3c1c186d9047e17343a087c518ea286460e872502f214b41ff86f78dee4a2a432c6d9135a2c045c1931d229205e411f85cd16ea188c3e2852d07fe4a2c39286f78dee14421a4c6b106ae0b141c185f906f21c3c432931d162e2c744c98b1502f20d2258bc70f070617343a087c518ea286460e87250df705e437d4865935a2e0c98e817916ea0d261a486fb8a5a4b12326c37b0e1e1c441ab82c506f21bec247867110ca1c3c1ab909916fa2c5c521864d0e1e0d5c16286d9047e17348db87c3263a4b7c60e4b7d8db22c045be931d047e17343268b7525be1f0a37dc3790e1e1c441ab82c50df621965908b850b9a46dc64146fb86ae0b141c186b126ee21941bc90fb0c1a126c37d90a90e1e0e0c3588b1728391bee32686fb0a7a122258bc70f058a2c5ca118c4ea83b2e04a0e8b7ca84717348dbc1df0c620b9228ec51d0a3e19f48db541d8c9a154437d4b35867e0dfa32bc35b1669174e36086570ba54a3603b8075067905260b18148868709041af80a305520d0c394928ca4571974915540b82f22b129ffd3ff0dd920ce32d8832992701d415e43bb991a0eec649540782e207329ffc67d0a351eae0fb87c10f560c3a0e1c02b030507060e080570385459e2f088299052459c3de53f5853608ac8e6448587f21212646c71519194b7e1fe92dea7db185484653eb8132062a9f4c625055248fc12fc78d04bd1e96046943c85d30b0c11f81df068e1e9417453e78c3e0a823a0c2c306b21d040ef82e48cef1aac36a85af0bce19da9f1c2c706660c72328c4010ca14f8635f93df8e021c0c32c856c8943185c13e440d881a128428d4c818bce32029eec0ef019d4f6e11382bca7a719ec5bccff305f52dce5bc8b728bdf0b442f74b79970a11845bc53d18d7a) (ReplayFast.packedGroup 6 0x41fa34fc5dd0bb62bb2300c66515d90c56690810b1a05076ea2b83150da21a7c4158a49153218044cc85b315d629c457181db164a176c5784a498b6e1a7c348861b069a0dbc0f8882b03b629c45718a4903be35fc1948af4945b013402882a49333184430d85b3216649f414e469fa8ae076c36885b30b6e0c5434f820d105651bc516469f83b60c54308861b0d2216cc33d8afd053a42cc17f83150c221b4430d829d0d3e20ac0ed946f1ba20c244cc4afda8fe076c18a86110c361a4433d88e105660a9457e9475009a0e4417f902728de515c6bc8807181e35640c78cd8964b37449a9830926fa34d2584c30d1a452bf6308861b0d2219ec91582fb28ea0a72516cdd1060e369a415c315177628b49218b090c622d6c59282a70c1219ec377923106ae0dc457e8b67173a46dc11f882a945b0c545164b5b862a16cc5df8bbb0bba2f12592c3150b662efc5dd8bc50bba076c1cd8bc10bda1c6c9a193630b462eca57ec3151776490c1bc8b0903be2d9a516cbc7062a2f1438a8bc08da316cca3786d09333487c69a48e18b6616dc113820885770aec6b048578e2a2bc2403c03d0b6e16d4049810d00611fee97d897e8da317b46f8469f8b6616dc11582088b7716ec1b4835b17dd16ee516835d1395126e68f8d350b7e34a215dd3571ab90966999806504e9076e18a8ca902ea076c119833d16b6515ca378de11952076c1c98d7909361a4430d834d04660c54a418da70cf618243778175279a0964a3e899884b30c542d982b305760eec47085030101076e5ad945728de378433d86090dde32a42768327062a186c2d98dbd15fa0cec12c827903b6201c64e8cb315da1a7c2dd87fb10ae2f0465286d0900f182430d8279272209f419d81750d1e19ec9a18807097509662db81ed1b220964a398b2895fb515ca378dbd16b6378418a94831b4e19ec30486ef0c361a442d9937b1b2209e412c8ca3164a2c248e381f715f92d6e18a9483291a0e34a2b947f28de369c6de8df1050a2d6c5b0871516bd32a618a948328ae18242d9946f1b4e32a4657838d291a36f46f88cad050a1c548a48b60995f32a4a2b867b28de0c54a418da70c1216cc3779225195a1c546578bc703ee2d82656ccad178a07dc5af5225a8ae378418a9483291e51f49125473965a1c545975225a8ae3784347867b096e38749c886e928e62cba654d4570cf651bc18a94831b4e18242d98ca9178207dc5ad948f17d24894a46c6110c365232a47c6110c361a448e3948d871a0a72a43d4871bf95216a428d6aa91710cc80c5279a4f20f9c1f28e06a4f349e470b548987b60f6470b54879c1e16fc6cf54859aba16fc6bc54838b6616dc8714951879637ca47fcdf30b723612470c8ff12a207dc4705481966e35e2a3fc60922914b162d992c4a8fb51f45f7836b139551f61b0835f145951ee07b82f3216d51e61fd9477846a50eaa3ac5b728c145ee66684171be9328e8bd8ca3172d45ee8bd836706c22dbaa38c5b3046e0fd42f9546d997e357c12d8d5aa78334ec69f825b19794ee66ad8d6105ba358a9d1c22722294dbe2bd93c0a4df36dc6c5825b19a935f610d821f1af947e66ca85bf1b89447621183b29b3738042c88dfc9af716cc2da84d7079932666bd85b91b352cde9b78d5a862b2bc464c926f28ae0c5416d86830d220c7c18e830326fa4d4a18ad45724de49fc3418691223a0c541bc89b3166e0e446bc831f28da4e8a59bc5b7062a490c88e837903e236445828af10c22186c6de82a904b62cdc66c902705410c5688e831515e2184430d8b9706ee2cbc8fc8dbd05522d8414e82a11fe6409c6c8825b19b147e618a8a2d12c649bc93f8391266a35e288ed26f062a1a0c34885b30b6e19ec9dc8b9705f651d40f4911d05664c3288ec3150c3644745f78de124de49fc8fc9470a8eb49bc348868324560c729dcc609277149be18a8af10c1216cc33d83330bda32649378b970dde490c582937b1b2219ec1c693431b7a096c66c91571f8d49be5788c990b6617b419983150d061a44937838f1af2465ca3a9243145a258c99a5475a6f63644304867b0dda328a937c5b30bda2bc464c833326f6364418a861b0c1219ec88e8de124de51cc3778ca39946077c59754739bc2186c304924304fe25945f7933328e337c41a08d58a8db16dc2da818d0342356466c808d022600ec018449b8356387218ac3150dc62bc430c868f0b6617b464c83bb1c2e51b438a849b1af2167c70e851b0a5e31fa24dcc99093551b63718c0f996a2bc224dc96112be4cd218ac6e315e216cc276946f28da0c5419b8333067217b41dd849b0082303c0e5934c981f186434794711a2e430c8e48e1d0a424fe429b852f0762303aa38c68f0cf6047c25b449b8dc632d218ad3550b6617b4276946f28da387437183bb24fe0104578861926c632d499a852f1af231fc24d8314a8df3264578546d89da51ae347867b096551a60768080a7134e2470e546784564452a32c5b3251f01e49474c998b6632642f385db195932662d98c991941518e341869105260c72135c5b704d6518611681eca75f35e49d78d5ea8bf362c2dc8df6a8bb1a3c33d945b87e612da869c00d21a54ece08993b2a8b3089c1cd54578b6617b2912cde10dde4894659538ba716369aa2ac3f709154fa611e93e8a0ff0fe4a1d4ca7a8aa)) (q (ReplayFast.packedGroup 6 0xc8e001810d095a011405c86110c321a3c2d985b51c2a38646ba851b1c1a115c2c483e301be4064701843706460ecc86b83f519ae387c0198417036611b46ef87f927e236ac6e7432382d6431c08686190c1210b404d825923ea062a001c4ad008a16cc2da83f107661044211800320320c8c70a8e1919ae35d47018033010a03640d9816b07b2377c86393f105ea373c6c7816104361cbc39d80a9072236ea191c411008a1a0c3478335002e0c8c6b78cbf1ae235ac25f84e70066021406c81b307b24df46b182f527e2356c6b0821b02c21cbc031873b102202a427a8d5f0d9e4cb46bc4335808a16cc2ba85a11ade32fc6b88d6b006603640d983d91ac64fc46b081610d9a17b427c8d79101a088c8954323808a16dc00b8d6f197e35c46b5808501b206cc1ec8d6327e235840b0833500f6058c09781ef1a36356c2628323287620344398d78866b005c9f88d6102c20f6401990c7249e0bd468d8d5b098a086c191872f101a1cec27a80a90d9e357c3b18d78802f05ac3cb40038b6a0fc41d98423095a0104219847708f22be42218017140e35bc65f8d711ad600cc04280d90366358c9f88d610006058c9978d1b1af213143678b9280074fc46b0816107b201142d985b7218e493c17a8d1b1ab6131410d872f00061d14182830b01823574141820c802f10cc08680450d061a3c91884e7221a058c0e6937d028a020c1798d6f197e35ac19a820f006603641ec8d6102c2005a57cca071ae915de09f85b50aee35c457c816b01fa0fc41d98c3708ee073261bc53d095a38442d99019093a380421d84c10d061844304867b0dda1c1c61d8c370e16076a57cc53d0c3202e430885b308ae406440384ad0d1e14f434185b32032138408680410c1216d47088e01098230cc61a891b221a026c1d983f51c3a24762ee8c388aef14f4086813f0d06184430c868f0a3615dc999808d00a6511c3c4818b08a2201c88b891b123a15340ed4577827e12b430485b518b60fc41d9857725d614f424e86190d1e146c34186110c1219ec376870703b645442978af90e16311257cc6830c2214f438381db0aa21c2c62b457787e212b42d985772032321421d8d6b0faf03f4245457787e216d41d9853d095a011405c80410d06184430c868f0c3618242d9845b08f2014c87a84bf09ca058c9be8081041e07346b78cbf0aee00cc06c81b31ac64fc417a8d6102c24ca41f38d790fae2b8c6af827b28da0a7c6ae828715f1321629e86190d1e146c086849d187a15dc6428ff11add30f629e86830c2230f464dc70703b5321629e86190d1e146c30485350a5232ca62dc53d0c321a3c28d813f095a02e430886090b66115c2169019100e25445fa85770af2381a5facbf50a5a30fa4a8c53d0b49201e21c843b1bf904fe34186110c321a3c3048c851a12348c6fb946b027e33ac4a88d49021a201c6fc851b18b635a42d184fb229237d421384570e0e10e486b81db22f645445f9852f1399316e3418611100e51ac6918c5b0e0e076c4a88d491bee374c30c868f0a3637e409f8ceb09f632a46f9845b087627842a689de98b725446a48df71ba604fc67588071bf23214684810d0c3218246fa8427288648aa403cc851a1225446a4810d28d637dc69186190c12167c2ce8d69084e374c86b880692a304fc675946b1bee348c2ba89510b3e167443c8d691bea37cc0c98ccd0015254609f8ceb28d637dc69185750b6616d46fc8c5b1ad2064c64d83f71a4e10cc21d89509a4f036c2388ccda2da4d5a64dcc5b0b56348a62dcdf71bf2142c347861902ee148409f8ceb28d6348c30886090cf6168c6fa84570dda10e42aa8c470e123122403cccd027e33aca358df71a46167443c8df522f637cc21b8742827f51ac6fb8d230aea3214684804d100e35246f18c5b1a4e326c6fc859f1ad205449c08ccd22f604fa9c0cde30c1218649bfc4272811326e9bf86090c32378c213804d190a34244038d491bee067464d537f9bee01346428d09100e352428586090c32378c213868f0a4250248bd89ce98b7378c6fa804d190a34244038d4928d637dc6918575007a042c62d910d1bf2020c0458ccd22f6067407280a70e7e1ffc9fb8df326f70fb46bd4de3a8d6348c34186110b3a378a9abc76b03814bee364925d8cc62bb26f1cdf90e0e076c37c8de2a4631a0c347804f00a6139a911c04d2445374e6428d09035606a46e98ccd04b20ddc9c0522ba1ae3332912d25d270542d6144879aa0ff05bc6fdc3f70a0d348e5f785b303b6348c2f68dfb0e2232262d98c889aff042c8864c17a16a305c6bf49d38b66274a83ec5910352274260bc5290a5a305a6bfd0b5142614944ed4d23a8a2076a62dc10b27b1281e0b581cc8a63281c29889ce981b14cc29a8c0c98ab31544f8853518b5347e6bd84b2996748c46244caf885e1232656c04d100d32a62d985b526fd329607a9406994716dc2da803b2861327e11382932229326ea048ccc990b047c641c68f0cf612ea607c22127f52fbe3418bc18c221c02156c0eb0cd20ab25dfc70103b52eee07481be973b012410b872a96cf1a7c5db42fd8d2219ec13582fd24f92d86139902696b7022c0574b2584ba41f257ec6f903b52b8e308861b0542519a524c0db01ce339a4ccc99915da1c4464149998e1e1c4c642482b9962326c64f46d18456) (ReplayFast.packedGroup 6 0x5542628d4312460bbc17a85291a8234ec10d93288873010434785b500fa01ec033807502e61f341d943738172184430c85b506e611541f880fd076610e40b988068873186430880b906e6115422d85a10f2d0dce30c80410d0618242d985b500a60fa487a91a7076610b423b8479088607340b9916a824302e409f86110c3216cc2da80f50136048480c83e921ea115c1d9855d10f2201c0e64121827e000c2f8809b0172184430c868f08aa04846a584390a4238040cc8d0b095a154a090c003024204fc07a83730b3e2e9a1b9c68f0c32148404d8611017211542f883730ef2130248fc6830c2215ae380856a900f0104347807b00ce1f361a4857e8ef3186404d8611017211542a9d45701ea1a3c30d86090cf60ec425b816b0dda154c9b19391071e0e4c2fd802505e60cec098455398a614bc62344c18b6617b426085528aff1a3c33d83b1096e05ac9fc81308aa73844341868f0cf612dc9be84e7172513062f886190136184405c8455098113be30d8691285513066a8868f0c32148430d8691285613021b9c68f0c32148407a85b50cf60ecc05b80b1096e01f41fa9243004a04c41b984bd0982354225ec4bd17fa14bc5f944c1898205e454444c19c3a16cc6208c430bba311a25ec52d0a6e3122090c619027e026c30880b908aa17c4341868f0d2219ec2918807024212b427084bd0ef2104448f8b4b027e16d41d983f500161d143a5880b0f9a1304708850b0af2254461f44c18b6613042bf8553186630d427785dd1c39247e6fe8dff1c0215fc4a88bf48ef31a3c34184e10d2219ec29186190c2202e422a87791bfa37fc48f90911b591de63bc8b4b9c0e3824260850b185d1de606f800b0e961ffc6d693f70af2384225ec68f0d06138430c8611017211546a78d4b1a9a354426085790b4a30c2090c13f100e026c2f880f5008a16d419a83f3076610445a58d4b1a9a33ec6a880df0af20f5c0d8846d1a861fe43fa87ff0ef245b489380350106003c85b80af04ae09cc69f8d3b043212f4090806296972d2c7008e0901be002c3a587ff0b064fda5a5c1991a1a342c06f857907ae2d16612800a900f35544038d1503323862403cd551c06026c70683d701be1a4433d86830d1e148c30c8611017211542f884ad1c2a38642c4891f0e961ffc2368411100d247e06f8470900f38647068e150b1216945fa45f18be21e2604d8d4d1c12067c0cc8dd71a1a12b43c494571c1d1e2670386c915da19941c88db28be316cc2199019008a037c21b8d4b087238040cf81991baa342c2568dff0b120ec42f894570d9238122f8cdff07c605ac07a85b324ba38143c48dc502c213e440685f1041e08c489580371b091e2611b93f927e510e607a85b5076602dc058807d07e6009419a81311c02067c1bb8dd4813716d41f8911c800702e409f86110c3216cc001809b0872247c046878908ae40644038683123e2fc434785b3027e184430c80b9011a1e2422b901909d6146c1409243186e30e45a28c3d19352d163418bf10d1e13ac14092431a2a380c0d88ddf0fda36ec05c86110c3616cc6f782a105122d2c2978b44987b16cc09f90190d061a3c27586190a3630ee65891509873386470084c71a5d30de30886190172115c555491f827e186434786090b6a19eca2e83b3096e10b42bbc5a30aed201e4038e0d086e380a2d3cd330b4e13042618d288b4f37fc2638d2c88df059492744398136000c05c813f0c2218646ba8cfd0646115c6b680df087216cc80c8d6b19fa0c8c6b68d750c321a3c28d8d71035e06c42bc8cbf1ac61fb448f8bf11a36131c2d385b3203243346b58cfd0d1e19ec25b84fb08dd2fc60278bf0923f1a0c3478c3d123e13ac5f8c11319450c8e2da83f1076635c42118bf08137000c09f868f0b6a19ec04d83f1076612dc2118af906452fc60d78cbe95f316742bbc0fd174d026e001813f0aee026a439c59f096d15de34785b50cf651741d984b70c3218242cf8173085a155e07a81cc8137000c022813f0c3218242da8cfd1ada037c2ab83f310f24f941d98d71219a35ac68d8411085a026c0d88437029e04146b180af1abe15cc3fc858f08d915ce01a85b70ea21cbc093820f04320b6c0f78d5a88df16cc61a8c33020a053c2da83b3082230e423785dd0ea61d7c6bc8127027251c41948d6088df35b42d987e323c611bc10785f3275d155e00183358d1e19ec25b432399fa32fc0d78d7084b335e46b792fb1ad9000e05c813f0082184430c86090b6a12b4086857700060c8c12c8d6f1ae235b419a910d2666026c65f83b30366105c1fa83e91ac635e422a8d6b27e210dc6b086cf17f50cd66b68d6f0172184430c804f00a648c468d8455230235aa12cc10d0c3218242da816b218e0cd41d9842d013609648fa8182866b05ac86384ad01721a0c308861900d601fc1e983f507d20ec4890933308aa15d419a855b0aae076c92783130c32184405c845502d6431c2d985b704122be44398573199e38040d98dd495f316cc7088cd31c0e49dc70b84170cc6308a2b9c16b218e02e44398b930ae6336457c8cba8ae706cc2b94b939c3a34bc57cc6c9098a2e4a439c5b30b6e082416d861127e20bd41c89363231e473440794411b8115ce6ed8dd71a4a105c21b84c517e10cd60b590c70d06184434781870e0248ec2b9921f09cd))) (q (q (ReplayFast.packedGroup 6 0x16942c4845119621e6ca278c528f37182433d86ef072227a451193428bff322456a458981de1a0c34785b321ea13942bfc165039911e609f86830c221a3c30485b507e2026c1d990d108f24bac2d091ef093911e609f83f101fa1a0c347848b0b12112422284e10b6604fc87a83f10d1e19ec25b90d10b6a0ecc95b862d0afe169c23c8c5915aa149c63444798d06184438381db027e0fc4868944e875f1a3c2d985b50cf610cc80c83af07e203f41d990d108f212dca2b85ff195a44bc24584330d0618442d0849d893a1c1c0ed85b3105632c48a88e151c3e1b2434f8caa8bff33c46768cf719e61b242c58ad50b4212749d68cf488f311e41d74589944633da1d7c4330d061864304947f075e01e41fa8a2319ee383c70e928101a610b466c90ad082e076c65889da875f10cc30c86090b6616d41d9842d0bda288c9408cf6818b33dc67892fb19dd03063648aec800704fc00180c1075e04fc06285b3086640642f68a230ad7383c21b8e04818b04fc062868f0cf611e425b44c1810a1e6a23cc3f101fa10cc26040c5827e026c2d98433203202e4020816b08f2013c08580c5234d11e609f84ad0b6610cc80c868f0d06139c30886090cf6005c2d386ed0e0e076c65889fa802f168400b43af8b6610cc80c86830d1e16d46b58437087635b46ba83f101360ecc65f84110066036409e873b0ea2202c23c84ad1ade0f641d78d1b09ce131476a815513ea083c27a85e5287635e21d7c783197e0364019804501720ebc90f8d79060a51dc5718d5f1aba0a1c10981f91202073c6b093911ab511e634186110c321a3c33d8cfd096e01742ce8d1b09a64f94290856a8183000c09f80c108f235ac2ff85b507d20ecc20885b32032014c05c86110c321a3c33d8d6d08ae21e46b783e30f9a12dc6b893330b1202fc69b47cd8c32182421645ff8b6a35ac1f483b30822026c3a18cbe88f304fc30485b30b6a11e41f880fd01360ecc3e6892325d6515c2ff47cd8b6a0fc41d985b3203211dc4f645f39446336223cc0b9027e184430c85b308f20fd43e6901921ea115c2ae920f0be51f3630c86110172115409f84790f9a04fc1fa943a8f9b02e4308861b046a08ac6d88d9d053e0a1c4cd44798172184430c85b308f211542ffc46f1c0911e630886190b66406422b90f50b6a0fa41d9855d0c124c6449140c1800602e409f86110c3216cc1da87f5100e515c06084551c1e11be4f3847913c9030606085b507e20ecc2088742818b11bc07e86830d1e210a060c09b01fa0ed402286830d1e33641ed80c5198a037411080c10bfe059423787cd1972210e25683c109c11f360b280fd0d1e19ec08f92f1096d17fe04d8cbb0bfe32e43a4c14f247d17fe04d8cbb0b6a0fc41d984ad19a64d9426289df08ee005a060c0dd07e2026c0208cbd018232ec23887450ea21d744a840c1997a022411080dd07b603f402280b9009e17fc0b291a70206042c65c93a902b2331c864822f1986330414381cf018243043c38748818b026c1f880b900821f3465e8089018a015c8c487450ea21d744a88cbb009e469c421810b198e056465c40c58136031414193a319860a2c66547cd876a1f32062c09b0172010465e8089018a1d143a8875d12a232ec02791a70206042c0928cb88f9b16d41f883b3013618244f692eb0b42168c3e649ed81fa248a4a8c05d021232e487784ad19a5248e21c81cc92030f6464748078b6616d46b683f101360ecc65f84110066021406c80a70e761cdc8b680c10506201ca338d5d050e441c6af48078ea201146bc83db075e35bc2568cfd00ba346c4038d6102b2088c3974807900e23d61889482900f35741458d66875f0f6c3c180450d1e19ec2768dab096e35849c88d5b043a3b5468d921f060a0c446b383af1ab91fd630c83b50c2202e422e845500061a0c38081db0c1219ec3768cb113d91f36341868f09c211bc2d389de8ef338442628d2e8be31a3c2da867b0aa7516c1d944798bb627a21b9c6e91ac5048665881da800704fc30c868f0006048469b8373013635b406f8d710a42066467e84ad1ade16241f18479082202fc6b58437168913be8b6800a817f037c2d99019086611b405f87f488f3026c6b680b90c2218642da83b300f20fa405b84551ad6490c27743739a6e32fc0ce8d708243000c09f8121017201042d98373203211e403583d307ea0fc41f9945d234e040c08585f10aea182430c842d0cf61bb42a9857f033a32ec6678cd3098a2c622f8c68f0d06139c3048619085a148433d86ed0aa615fc0ce8c171976333c66984c518a915fe347868309ce38045c98e108aa71a3c30c85211a9635346a884ef886e12f223cc3730c3218242da83b3085a03f423c84c18b46122a23cc6090c3216d41d9842d01fa10e42d9837320321a3c02280b9008219ec25b847900d2083c8d38103021613046a78cbd1a9634641ec803301b205542629262898313040ce8cbb199e334c26283d90b162c62260c0451c0233547088d2f006603641ec8155237a43ba23cc68f0cf612dc30486190b6a0ecc21680fd087216cc1b990190a4201042ff857f01024d9423c84c11c02384469784c509de248c0bc8900898301440cf819d199232ec6678cd319860bbc2628cc724fe0c2c47a44798d1e186429080451a9e32f46a58d511a320f6401980d90366) (ReplayFast.packedGroup 6 0x10dc23640378c321844029845500a2010c5f889ed24f24d7c2d980371b26018c435887110de266ca43403797e227b42db90290fda463c58c8063035600dc6c04601a462014c02885b31112221443f9277290e14ec2ee85db10c1096609f809b28ae000c9af8259272218049be8b450006343c93c935f036e04fc020934d0e62210e2d98d4f1a76346401b821d008e4ca425f84c521ea352a300c25900060bbc300880796c6064c0c88dda8c03515c9c98259272204fc04d945700064d7c51186008feb013c6bf4601827e026c93c8003008216dc2da8e170c02057c027810b108600c40458cf684b304fc04d945724f2000c9af80410b6616dc2da892304b22d14511804f02163564018808b19ee1fd44218283205236f49e2938a84b3000c09f809b28ae0964398c193100d096658480031246515c09f809b24f24d7c6ac8d4f1a9a35446a082590356088c5768d430cce0bd469f8d3b015e00dc0458cdf008a1cc46334b098006248ca2b813f013649e49af85b726fa2d145848b4b03e209cc5b1cd510356350a5a2cb4527252d2e0018923027e026ca2b927926be16dc5848193032207c41398dda968b288c300c003027e16cc69a860122fe12fc87a4b09800606dc09f8041269a2c2458c81931a9e34ec9128d18963338446c592251a5d2c2612c819326f11f6e3ed82aa9013240466c8cd319aa33040af858d1011031e00180db0b6604fc1f8936521ea27d44f6936b013624040638cd919a6335465d8ccf198216342628809843a4ca2063c13f0136240400180db0b6a0fc41d98411008218442db813d0e761cbc107918f10120144018808101fe031a571c5b3027e0fc49b290f513ea4dac2da83b308221a3c33d84b70136000c02085b7272224044ef804d01e600c486c8083041e08cc50f8a8981ce03846624a1f93da45d43959165014e27ee669858d19a927d6a448dff07ce38124f6c15f02a234b24efc90126d633dc6788cf319c632dc66e8ced07ce057c2c6821d01c2276e26293289337199c67384371b61254602580491b391de63bc8e009247057c0ae8dc8920300dc0198cc090870114001813f0b661fd40df82830ed61dc48b6847108664064404912b006e361c0058d849013083c88a918e8feb45bc9de479b81d24ec23c4ccdb1a16343439fc437230d1cf601a803719fd18066ac8e0f1a6a14ec98945738d061a442d985b7276d14ee70b93bb1c0910e66ca8b091b810c8e69a83db1a5108e6106823884b3353c6ac86cf1a8104862d98b890fea1a7c2f38b8e81670c2405940c582122c62055cd671ab6327c6ae81cf0206022c0768cfd0d061a3c30d86910cf6346c08e8325061a1fb496c8d6306020d343a6877505c6439c091835f16c5029602680410c3218242da83f302ea0ecca34842c8007000c09f868f0b6a19ec0628ce1009a04841f8809b01e60ecc6b88cbf082202946bc80ab0646095c21c8d6f096e162c65693911a6e35840ce808704b2319a21cc3231af2010430d8609095a4cfc6b082fd0d9618046af43239af216dc0f69475045e357c6b082798cca10e2055c121014a35e41f880f301361a4433d8d5b04f212b467e8323015651b440e8d6126720bfc36589ae815712b467e85b50766104465f80410a761d4c39e877b015a02ac071800f1abe42fc40e8d608a7733f4026861b0c1216cc02e8bb11a3635846bd8169267e4324a42899084f304840528d79013632fc6b8868f0cf612dc6568d37033a288a12cd2af1011029604d8cbf006616d41f883b3082235c4079804d0d1e16cc33d94771abe038c12c82791ade12dc2c58cad1a6e0674052873b0e7e207c29d85391ac6142c6ba8449203235ac02584791ab608644808d61093b08dc86c447985ea4d7213cc09b07e251dc12c8cbf1abe038c2da83b3082212b49628cfd1ac20c8c0ac80ad0e761d4409482db26ba4ce212cc5b704ae50d4a364121a8ae04846b6804d0082186430485b70b6a35e412c8663095a0fcc67e85f11ae210b42c780ed011600c408182791abe20746b084398d962bb213cc4111ada35e41f285b301d611d43fc8751024a01740a681591a3602046b08d7b0452521450f41219ada013402086190c1216dc2da94571af209641f28663095a33f42f88d71085a06640d884110b1e022c69b8d6300624ecc3f681031a36357c0a780eb008e15cc8d740c5827e048421c85b5018a4484491879b0765031623c827928ae031213cc5a50d2203bc24e945701164a0481380cd0ab209e40c3836f238d09e615986110c3618243c4882b15da4d8c1c7829d04f24e44867482b8cc64d0a24ec6090cf61bb430c868f0b6a10b41d98b1507ea32b4403849d19a2334c97d8cd8893b1a0c308849d177d201e7048e1d25f6384224ec19d1a9a356420b8cb10cc6309a21cc13f08f21a0c30886190b6a0fc407e83b321a210e40e684770b42515c244849c8f37186430480fd2631048609f812108f315dc23c4589888a406223cc3f321a212b42f886110c3218242d9842d075e167c27d848921ea114494086830c221c1c0ed8c3b19e90ebe07a8ba68243515c09f83af08f203142c4879b28fe288c70e812126c60e4c1c793431bc21ba4512412193d628a42b081208feb16cc5c88b888f3703bc51194071c1e385c9b1859515a916260628611075e1a0c30c870703b6)) (q (ReplayFast.packedGroup 6 0x16cc66c83e70d9e088c8ad894d0d3e2512007d457001e09742da813f06220fc41d98037000616cc2db80c700ee03fc07981430412021c13f40c7801e000c12e815f0b6a04fc18883f107661044347867b096e00dc2d985b7018e2a240b18209041e17cc24084f126ca43d44fa936b101a32b439844f18cf6003c0b185b30b6e082403d868f096e042c0a24163818e00dc2f980879b26000c01b8a89001e09740af85b5027e0c441f883b308221a3c33d84b7008216cc2db8033243e4d9487a89f512a21cac85c916504ae029c09e8083010e058c886812d021a07c49e041638b6e01a402681ed13bd031e007825d006e16cc4708163009e014c9188889110a21fc24d853b098a177c0638cce82c7003c470813f06220fc42da83b3006e01042f485f3018f003c470800304ba057c2da813f06220fc41d984110d1e19ec25b80370b6600cc070921f26ca43d44fa89510e5642e48b28257014e04f4a3a808713be32b46a88d590b1a210a007c25d0d1e19ec09f831107e212dc2da83b3006e000c02086830d22515c27880c7028617cc070800f0902089c86c808102c60c7a240ca231b79050e2d980ff090236f46db858d268d003e09f804106220fc42da83b328ae21ac063800304ba057c01b85b30be600cc0a185891012003c2b591768287000c01b83110b6a04fc1f883b304ba515c02080c70be600cc435815f13ea2544430872f0e76003a063d4570d1e19ec18884b7009e0084033927f15c64e44063400fa8ae0c14001825d02be16d409f831107e20ecc2088037008216cc2f9800f014e43d4041936502864432435c68f0cf612dc2db820f231e364c9c881ef26aa013c07f8348801f00cc053813d001e33dc672921519d917a634785b70bd12186a2b8305000609740af85b5027e0c441f883b308221a3c33d84b7006e01042db804d01e617cc070886b0bd3083c8c7834903dd13c6a2b8305000609740af85b5027e0c441f883b308221a3c33d84b7006e16cc07385e909e203cc2c489f510c225442f9886b995a00cc39787210e76029c041800f010e4b6469e4861a8ae16cc09f831109e216244fa868f0cf60fc425b8cad0bd2000c073825d02be16d41d98411006e17cc406804b1106221c44985dd1c09203601990b90e5e095c12d873b1fe6509469d44f18d1e19ec09f831107e212dca2b85e90006039c12e815f0b6a0ecc208803709e220242f9856b0e61202e30485b325d64d1a404c5b3008a220c4438cf70bb622322b5c3e70ad633da398c0330e5e42e439d825704b604f47f98ce28bd3088410c821f1b224e446e8456b8b6a04fc1f883b3082216cc4fa901908661d0a278c00301ce0a9ca2b825d02be16d409f831107e20ecc20880371b264e3c13f803309e2369c67283e726e113c60018037062216d409f83f107660974a2b827f00664e3c1538d9301ce057c20884f119ee33cc1f3858d22e913c601985b3027a0a1c39d87370e5e45b44fa948b205509fe30d8611054e0a7c2d98cd9196e330c143899d133e176c4d0425da8ae1a3c33d813f06220fc425b85b50766104401b8cd30006038413f916509e200cc70b856b13ea49dc6d0825d173909fe053813d010e33c46568d4e84bb334c30d86090b66343c49182ef272209fc6ec8d8904ba26422b5c311006e334c27889f51c2e37fc025800301c200cc2da813f07e20ecc208868f0cf612dc02080510bd233c40798cad193e353c6da80870442029c50f873b26fa15ac1a445e981c200cc2d985b7027a1cec39b916d0ad6081c14192908ad7083c114892327f513c62da813f07e20ecc20885b320321624219874319e111f6308861b0b6616dc1148207219203fc8f24311806e000c0db86190c1210b42b583111c22334c20b85ad20f90c46001856b01d204fc2da8609006e186421683b307d20fd41e9807d0be24d7c0af831109e22034405876f08fa2eec2f481a9032606ac6678cbd1992012c86382f5101117a666a8e010066063c0d3804b1aa2376c89593f10446372a23ec00301d204fc2da86090c3210b41d983f500d6010499a81c68623000c2b5813f0b6a182401b8619085a0ecc1f483f507a601fc2f884bf062218b429d43118c121864216847d044608742f483111b9606a420b860193a62762188c5b30b6e4e448c78d85041213141888d1c8bd333049c88cc688fb182430c842d0bd24d7c2db847d006624049c881ef198e0b6c367880e8bd3012c7008ccf0bd206a4449447d82be03a49af912b101a11f22f4ce01199e06a420b89d28ad704fc2da8609006e186421683b307d20fd41e985f100064d7c7038cd11c1e37f40af803301c2012c2f4856b265117a6111821d1b8e4e446c3456b897e13143168d2a806f000c09f8041013600dc06b80e901ce1e6c7048db3009a022c88680af1bae06ac2b5809b0bcb288c707456b866a08d40959130806f1a3c33d8037096d13e627c8d51031a344227cc193034a33ea12cce09034a343201bd457027e026c00186110c3209646568bf12666014c918939508aa1044300803719ee14ec2b5891a806f014c5f889ed24f24d7c01b84f90bca1ffc40884751c0e37f469584c509e1179602185e90bba179443680628bd3010c2d9894110de17a403144f98b66179c2f08940806f014c5f889ed24f24d7c01b87ff102213e47038cf11bfe) (q (ReplayFast.packedGroup 6 0x349d4821d22f2091c0278d7b221a044c6a542478b660c8c2c48cdc843b003c09f85b3048e162410e8d4a848f33b443c8cf4843b16cc2c48ecb1c0506fe0a1813f001e0fcc30484ad0be21864005842d28ee031c20880030082336405f813d1ab233dc0268ecb276606ee70f91791a69058e025800302ae00d4304813f001e12b42f88619001610b407f80c708220fcc02083db02be1d2439593a90e9e003409480a705b632ec93e804f198206245d88cc682bf182409f800f095a17c430c800b085a03fc1f980410446087410b815f198e504c661415f827e003c1f984ad0be251dc0638411000604f4967825728ea463c64f8ce2828704fc00783f3095a17c40059477018e10440018d1119aa38740af815701c2380402583db028604f405392cf19e6003412b8c9f275251d48c74143827e003c256800b000633540708d1102ae017c063873880bf002c09f800f095a17c420880030092041c66a80e102be38040a1805f1aa1057e09f800f0016335430484ad0be2186421680c7082216cc80c858908661d0c6794143800604fc007800b020e335407083f3095a17c4a3b8e1d0092055c01a80c708220f6c0a18cf3027a1cec8b2875127f62e7402e82231b4634bc47a8dca828704fc00783f3001651dc0838e1d19aa01240018041009a327c9d98da321d634ba083c593000502fe070805fa59649540424049827e003c25680030b263442005c13f001e12b4001809b0016012468885911a19012600581430fda04fc04d800f0006012402f85910b0a33cc6a88e19259621e43a684ef1b35017e001813f013606ec00540498006055c00581430fda03dc09f809b018e003c1f984ad00821a3c348804d0116327c8868103023a05a46bd808112a2366c107823500924ea41eb83db1c1d01260018157018e04fc007804d0082022c8868103024a1d543dc881d0b6e40a404d80e902c6361c1708dc68017050c3f680f70b6e40a409f809b018e003c25685f108220fcc00180410d1e1a4400580e90f3638246868d871a9a01340458c9f103a4b2c8868d9f1b8e1d543ab811d05c2207c0b485390102142c11a8e0d1c1e134c94e83050295002e0a187ed027e026c063800f095a17c42088003020e343467d804919b6002c3a5916d0ffe1dac0df805f08da02fc21b8d0a801704fc00784ad0b66002c238948b1a1501262db9029027e003c256810719fe026c68681430fda1cf42f8841107e6000c020868f0d2201340458c9f103a44346808d05023a0124108815d1af6342c1eb8246820f050c3f680f7027e026c00783f3095a010430886190d1e1a44083804d01162074886811d02d235ec06780cd08a2518c269814a820f050c3f680f70b6e40a409f809b018e003c1f980030082057c0c4833104ba041c68c85b7205204fc00784ad01ee01041f9818902861fb49b9809b1a9a1a4433d82ff0c2218642d981691af6020422a8235044e34f46a58d59086e2dea083c10721d909760018157027e003c1f98ce919be33bc6718cdd043635ec676804b07ae00da0afc00302ae013c029827f062204fc00784ad0be210440018d2919ba0f5c39f414381ee16dc814813f0136031c00783f3095a000c02086110c321a4433d83010286057c40e81890f36013c029845504ba09fc1988d2919ba3474692843705c62392198c0030623055ca07805c84ff000c3cd8e09278634aa12ec6190c22014c22a80510086013c001879b02ae04fc00784ad0cf61a4418085b31b3609746c38dd71a560b8c59088ed076e239212ec0030b220f5c6c58d2f1b4608443a4415f8006050c0ab813f001e12b42db90290e7a031c6df81290ea61d543dc815f02c609742c885851b16372c70c821b10f2380402583d722550976001813f02be026c0ddc5931c11058e09f809b02c6000a0afc13f001e050c063800302ae16dc81484ad1b7e04a43aa87b90136057c0b1c05901d21e6c6e38c9f0656367c1838de682bf04fc0078143018e000c0ab85b7205212b46df940f0251050e09f800f095a16dc814873d01ee026c06383f3000601046888d0d0b2203a40a1804f02d235ec0c480811a163414107804b07ae05748ba4143800604fc00784ad013634340748d110b2216dc8148cff018e33e40a193551b7e3414470821b1a020c2c59f41438006054409f800f095a026c6868d110b2203dc06385f108220fcc020881d0312014c68583d70f11031e09f800f095a000c9a580a90fda031c68881ab1a0d031e00181a50346376a054c13f001e12b427c8002810f16dc6c99029231d02160c7942480c7254447a936a806f063408393a8801f000c347867b006e12dc007808713f606a40c781a71aa2376c9f880a9001e000c04381b903761a3c33d813f096e16cc01981a9031e384470e8dcb1aa20f9c3678223195a33cc02280851b56018c895874510221edca0a84f5066210cc16d901926fa1de2043c00f0d1e19ec25b8003010e00cc07081a9031e069c7088d511bb6057c65693f119e6372c02280a91c3a0f9c367822322b502a6001800f03521a3c33d813f06220fc425b818f1aa232b46798085034e376c9f88dcb01c216d41d9841128ee1b4423c8db71b4635f46c5828704b61e740544087801e1a3c33d84b7006e000c6698cd502be064c0d58cbd199232b49f88cb7008a036ca2b8cc719a6) (ReplayFast.packedGroup 6 0x35c9b68135097e32a4008830d061637946e090ef046605b48a98de88023040c6cc8d9d061243bc6ca8da104660772006c193000e0a0c04580af009a00ec8868103193e16dc814805b00b2000c3b0875b0eb21e1c3b287c90ed600340078d991b2e0d040e0817f02fa149400883aa801f16dc814803b00b2035c186830b1b0637040e78233258a05b40fd80811be20fac2df8de4801b1f2c3c3800f001a360c3a38d98801f365c3a38d80801b0d041c4400b800e327c02b805901ae362c6d181cf001603441418deb061a1e1409a400b8266015c02d8003086611242228c391c0204dc1cf80098ebe1f841dc400781ce36dc0738a891492013400580e91b66001c01d808b221a040c00183a70c321a3c33d84bb09664ccc09585212812104400680091b7500361fb803b0116015c02d80d70006184430d84490b3a21e40688db1053a0e7c6d7847d075636a448f87d1061212fc3ac813a801706940c98d03266634fa004c57d03821dac3ac936d097e131c6548db0800f013401d808b221a0c546908bf11a7e063400392cb0e9e1db40e04007a6b6161c6dd4003827e000c00380091512026c024400980be04fc0078003095a002c0048cd5269600340ab90e8801304fc04d8009000600dc02fc107001100de2cd8e08801b0024001800b02ae00d4003813f001e12b42db876d0ee21d3c006934b0152069404d8bf11c1234bc2c28047020a3864093887905b6366c1eb912b041e07bc6c582191b6d003609f800f0016000c3a792cb001212b42f88411001a017401b809b00be2fc469585911a5d017e00480031a9a16446a840378012003c0018cd5197a32ec2be93e519ad0026001800b02ae00d4003813f001e12b42f884110012026c544934b006e017c031876d0ede00346628c0f199d018e001813f001e12b4004809b2696001c544800b02ae071a02fc037001204fc00784ad0be216cc80c84770bfd00de001813f001e12b4004809b2696001c544800b02ae017c01b940d000604fc00784ad2696001c544800b02ae17c4208874f001a04a466382db05c24d746604037800604fc00784ad0012026c9a580071512002c0ab85f1082200da02fc003027e003c256800901364d2c0038a890016055c2f88411258a00de66c940d001b45943a790d3014d0026003813f001e12b42f886190c1210b4024945700c600247078dbd006e087c6e8400980c6001c0068009044608846d4400d827e16cc1f283db00be37f43b78053001a4062004c0830092002c00480028107515c0248609027e003c25685f10c3210b4001800b02ae00d40038411015209640d28bf107ca36dc9c48d2f044211d4023915480c718240039457009204fc00784ad0be2186421680030016055c01a84110b66020c052803707ca17fc51184fb034a43d49c4806322b100de00580031c3a02140d2804b07ae00da052c007001e04fc308861b0b6616dc1078d93014a0a8410340378006002c0ab80370e9235645f88d34810b002c09f800f07e6000c70e8e0510f235ec0dd4083801e515c09f84ad000609642f2405f8092000c0058157027e003c2568259038d0126003800301d2039c6d9400d8ea2182409f800f095a17c430c842d0006002c0ab83f3008218442d990f510f235ec25f8457011644340818125270e1d749b68002801716cc2f6813f001e16cc00590f509f6000c2568d1110f234542be8ad51912345a005c003027e003c25686090be21864685800b085a01240548bf119f2054420880071a06039c68683d71a22164400684750ffe1dcc0e24049827e003c25685f10822000c0038d0301ce342c0058d0d07ae34442c8800d08ea1ffc3b981c0801b001c09f800f095a19a4681400b8006001c09f800f095a340c07385f1082216dc04d934b1972002c68b92c51a0a057402481c70eda4594056825704b650d467f400b827e003c256809b1972000c9a580071a06039c2f8841107e601040068d0502ea11f40058d0101e6336c09e82870e6e45b4948400d87b6001c09f800f095a340c110809b197200cc001934b0096039c68885f1082205749fd91750e7615f409e80851a2a336c7658cfa8017001c09f800f095a340c04d8cb900064d2c1f980410c3618242d98175219234042df800b19b601348a9933f045e33fc12d8990801704fc00784ad07e605d402090c91a0216fc65c80032696001c68185f10822184430d85b3017204f4143829f0e7623643c18081218208bc0e78cfe800f04fc00784ad0be20fcc02086190c12002c21680ff28ee001c68b805f1a16003411182171a0a504c680405f801604fc00784ad000e32e430485f10c3210b406384110b6640642c484330e86336a006c003000e04fc00784ad001a34140ae800b1972038401983f328ee345c02f80c700960f6c8ba400d8006002c09f800f095a001c65c80e100660fcc30485f10c3210b4a3b8d1701fe031c2088041103a062466d804f0086014c09e8cf91a161cec0a892a6800f04fc00783f3095a002ca3b80030d2219ec00380e101b6336465b881d05fa0bfc6638cc105c20482003c0c7000e000c0ab805f0e71001e02f813f001e12b42f8800b018e16cc0df8163000e333c4059018800f06fc0b1815f0006055c0a1813f001e0fcc30484ad0be21864005842d28ee031c2088041017e04f40538083000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c3479163255613ac22492a8817f4d5400185b319ba33dc6728ce9061623ec5da88f90b72458c1168ce28093000c2d98c9f009233dc01f893f015b16e467140a787ee002407180d9000e035c00183a70b6633846af804d006e003464f8d5d290a029c0c4803f290224fa053cd791a3616cc6b0935506161b2c5de40a58012038c06c800700060e9c30c86090b66020c27d80a50b4632a42ce8d1b19c2357c6b58d711aea003464f84c7083252142178c00814b039400386830c2235b42cf8e0d0e0e076c37c8de681371864304842e8107000c1d3946a8013001c65f8009199e020c04d8cd101be029465b409b8b46026a052c009199e020c052857500b616cc2da80a701530fb427d83cc814f000c1d38cd719761a3c33d8cd3014e32f465684b8814f130c06240a580060e9c347867b10f212ca04dcca9010b0fac9b240838012333c2d985b50106335c04d8ca9010a0f4204dc009199e020c66b8879000e32fc2d985b522420f2c9b28085889a334406f8cb6810700246678007197e035c341868f0a7a020c5d384e481071a0c34886890b6619ec8908f4280bf13142e440098012005e001800f874e320a004ccbb000e32fc06b8003074e18643048009098e131466b8cd30b3e003c65b80df19a20fdc657400f897e18643478cad0a422fbc2b7400980060e7c65d83a70c321824007842b19a2037c65b8cad197a042400b8cd7086a002200bc0df196e03ac6628c9f1986001c65f8cbb00ae000c66a84f30826334c2cf8393198e4d542c7830b173d003e0038cbf001e32dc06e8cc500be005c66b405f801a336465b83b50d06184430c868f0b6614f421d84eb08b630cc48e8c34801f001c65f8003073e32ec6568cbd021200242198003074e186434786090cf610bc84084b2801705ac1e0400780b6035c00180e101b6001c0058a0d196e003464f8cd9198600dc667839f0b7e003c65d805f197a042404183bd258e4db2041c037199e131c2628cd719a611242ce945480bf000c01b8ccf073e32b47658cb919ae131c2e58844801f03840058007141a003466c80db196e327c6618037199e16fc02f804d2766003a02fc0030b6600fc02f893e801f002c070800701b632dc64f8cc3141a003466c8037199e16fc30d86910b6632f40078cc906a62a441a08cca80bf16e4660400f8016038400380db196e327c6618a0d001a336401b8ccf0b7e000c1358cc10b7216cc56d400b800e03a430d86910b6e19ec01d902900161e6c5ad8d87009a022c64f8dd71b3e003c0418d4d06a6017c3fa83011a1a379c171834114c5020e2db90291b0e4ccc68690e704ae318a02fc0e9001634ac003879b193e367c5ad8dd70d06186c3488d4d06a606446f38325061a0d044da400f81d2002c2db80072052361c3cd8c9f1b3e073c026803b011644340818b5b00ae1dd43bd875300be34ac0078de680bf375c01d8bf10fea284468682e30245003e02c80d7061a4b62005c5b7000e40a406d8003001a002c67b8ce30b72003c02f8cf10106021447a8ce90d9e2b7a042ccf119da1a0c3478cdd09ce131455d408381b6002c02f8cf1001e33b40018007001a33dc2db902919c616e42d98ce50b7e325400686c919ed018e3678c9480bf036c005800f19da000c003800d19ee16dc8148ce30b7200ec06b85b307ee017c66e804919ca16fc4a0818926aa33a41858bb480bf0fdc00180db0016003c676839f000e003467b85b72052338c2dc803b00b6035c027816903120204674822719ca16fc02f87d90759017e0e7805b00b21e1c3be882303fa4f1c19485ea80930144470818926a9002602b805b0011003e06b80db000e002c001800d19ee16dc8148ce30b7232a41f5800f0886014c00183a70d1e19ec68f803b0d061a3c66e84e503124d5467488e119ca0c2c53d4037888a003a005c00b0cf6000c1d3804d26661a3c25d401180060e9c47f85bf1931003e2d985b50881002e045800b227a001a005c04d0076022c8868103000e00342db90290d0618442198449088a003c005870715fa37c2005c5b7000e40a42198449088a002c64f80030d06184430d86910b6634f469d8d4b21e6073c2df87e50e0e0d546a38a910f0e076c1c290c0801716dc0039029001a022c026803b221a040c00584330892111400786910cf61a0c3478523193e016406b8003074e184430d85b300221c1c1aa81db019a0a0c01b8c990b7223fc8798d830b7e1f945488787070607fa01bc4450892013401d808b221a1a0c3478ac70a9a150c55d8ad109c2050423b91530562497a008c0030b66347424d85b926c231ca007c6910cf61a0c3478523000e327c02a80030072186c2d98da51b1e35547018e1f039e0e7c2dc85bf21e631cc3ef871f06aa05ec5f1400d87f251da005c0070116013401d910d0b6e40a4081800b193e015c02d80d7000600340688433089211140078da51b3a0e7c2638009801204da007c68f0d2204cc08e8103000e015c06b800f26da04d42d3830b03ba08cc6e784c71b89003e003805b0ebe1d643f0876b001e064c0088e030afa0702008c13300060e7c1dc90f3098e169c70f83f728ed003e0018d55280a352a006c5b7000e40a4045804d00764434081868f0d2204cc08e800b193e016414180110ec200343c38d3d1a76003c3a340118206001c64f804d00ae) (ReplayFast.packedGroup 6 0x255a09ec06f00da01c403985e7129104de25a884d097504ce01d803f008239dc7398e790826167473a412b892a00f402081298d4a12ea093c5af22e104960ef8e7082473bec73381951ef5048608390ac823b1a4c25d4107807a0104068c6790d0a12ea063cefd264e3df2062ce331dea063c77140bf8e2a258a056c0ad12c502ee8db835904bd02b638a895e81570b1c199942e814f0144026861f0c2a0a92052c70f116d028607893da80c71f6c0e2406187d20e8202dc07f0786081a02cc2870555015e33383e52381015603b807b26ce42da024d0ff23d20f3a01bc2270635006625384af0d29004e35f914c8023004435289c88023271438a89c6801b19f433c855b17ee4c1a005c5b30e2e17fa004c00b0012001c0098d1a8013001c0058d1b00060e9c347867b0022002c0048003074e18643048d2b01be4dfc66e400b80060e9c347867b001a002c008800d0027035c5d380828023168c259400b8016005a007c34d030d002e0068009001e182430c8003074e035c0058025084e02c2005c16b0d2216dc33d800b02620044814839105f5003e0068009001e002c1c98011a73e339c06f8db2801f4e44006800901ae186c012838f072617ea006c009000e000c1d386190c1200346b680df26fe3382006c007001e34dc08480110012035c347869100260084012811d216e012400c83f9093a001c0048011001e34dc08480130d1e1a4408e80d7004a42dc371800d1abe037467080491ab6008400c80551aba073c00180371ad60e7c058841100b6016415d92d90fa20eaa00cc00700060e9ca40801880ab0fe411590d90ae501266b8827306e50066001800700121b8c3478691023a00346af80dd19c2186401285211ae2035c0588d37074e182400c85350a5e31ac8999280803335c400183a70d1e19ec50084b30a16149c6ba859d141500360128d711a6e000c1d3861b0d2216dc814800d015e52046b18353033e04b48ae4013800e34dc004803b01ae000c1d385b70016338406e80891abe40a40068d5b29020064009805319520fac042818926aa0aec53d40198b6e40a400183a7001a520469b803b0c2216d402888e1274600c48878a8f12ea0d8c0bc8d63158e09bc1d48fc68027000c0038d6b073e35e402a805900723574a4281cf00321c7c3f3878121e602ec0fd400f8012001c00183a70b6616dc0098d6d001e328c005805100a6338406e8d5f20520034a4094851281003e001810d001d004e004800700ae01642db80df01d633846af800b195a40a405540118012035c00882752486000c1d3868f0cf6004c08684ba8027001c2d98ca3001601ac0288053129e3384a4280dd28ee357a008c009000e000c1d386090b6e19ec00880130016338406e8d5f20520034a4086ed15c1004e3478619001200440128691023a14840038d7101ae42dc92180211a6e000c1d386830cf612cc09681dd0092004c13993910606358c19082bb033e2702009c0d7001202c420890b7000e016c02c8003074e356c009826f1abe037467080371ad60e7c1d587d129024b1411582bb1aba073c96c4049943a31e4294850b190e16746ba401387ee035c01d80070c3617ec6b1800d0312067c6bc93b9135500460038d3700121a0c30d86911ada037c0758ce11abe327c8138b5b1aba490c6b183531ace0c9418683411735002e01d85b70b6a488a004c009014a012400580e3000e357c06b8a070669002e003800b00220c1447083931a3635741868d668023002c00480d9000e004464f839319c100460058061001a01240428ca9000e015c02d8059000600441c98d6f1aba52146b5839f098a0ef42e787e500264f3a008c00b000e0e4c68d400b80c2003402480851952029400380d726aa2384031800b01423582005d35511c200340428ca900164d8c2d98bb7177a2ea4008853a814316cc6b78d79290a1b3c5de400b85fa4d54006808519524d8c5d4800b0b4d018e9aa88e1001a021465480ad00c651d49b18ad518ca490c2d987171a69018e2d980a11a5a34d424d80c700c5028605380a0815b4d544708438814f000c1d3830b1b3a369c64c84c50d9e3182042c6830d1e021427340a19b920c2c6d040618092029400480e301b203940038d6d1a5633bc6d98c9f1b3e0e4c6e393550616371c70386090cf60e445f786ef03b61b348848bc28093002407180e5000e01246b68db3072602841f6800901ca01240718db301b233bc64f8d9f1a56371c9aa830b28ee383c03086cb16cd028600480e50092001c6b680e31b660e4ca3c800901c603946d980d919de327ca438061801203940718db301b233bc64f8d9f1a56000c1d386190c1210ac2d98dc726aa0c2c5d080a1137d012605280d707ee122c00180490012038c06c8ce7006e36c46908433089236ec2639237083236da024c0a702e6029400480d901ae000c30485b30cf60034024803719ba33dc1c9935519d22384672830b015a01841168ce30b722eb41c886ef0e2d02b6001803f015a23da024c393009200349aa88e1093602fc0628cf719da16fc67240bf91c21a4401f803d285e02fc00891f911d20e449cd40bf8d2250bc01e803f1b4e4d4c6e8830b11c5012600683f70d2216cc024839326aa02fc062803f007a24fca1788f911d64d4c063c003074e16e464c8dc306163472062c04d07ee)) (q (ReplayFast.packedGroup 6 0xc6a2f9c051045602022f8c2b7073517be32386450c822d1a2f5c60d0c0e0134029845a80e30aa403845e988d2117c4f445e5941e274423089e28b5f16bc09045df80f201fc15e40ad815a2f545ef40ad815a2f2c2328bc88b9f173c33486651f6d173e7c886631f29151e332903482430d7c090453f8a8e2b3c29f8ac28a8f151c2a18ab88b97183c3038a2c8b930e0c52f45c1870a0e045424121847e18d4090458d9ff240ec1708f2285970b2c0f645898d2a12cc1d380028ae7044c18d456b96521c6c596455180fa480229dc6f7096d09de27d8ad4840308cc117827680b70594100808100b6034a29cc4f905f60b2c102452b8066038c8954523861207148b481c0838f071c9be41dd982e301420881dd0a6e126a288c66901d611d2280c5b1076e20f227cc2c705f5015e110805689eb062497f44f38d96506a278c395045a0bea277c22524f513ae01a8f4089cb404483344e181f2121a26dc08d030512e62ad92b68947054c18481c12832431224fc6b5076e19242a5840109221fc421e449b982e0eac637401b80361fd2240c01b22a511f600d909c881b006c206434980360d2223cc01b0bdd11de00d90ae8313006c0c4444f80364cd2221c01b25e910e600d91f2856f006c15b443580364492217c01b22c510ae00d91188063006c01840818036020220dc6e10dbe061a204c15513b50e1e59c8387070a2e621f3c6dd27a10f6e32d8653040d0f0e91994388383054c09a40dd82e6070202cc0dd00b10f062a5919c87731b5c32843b58d461442198c61d066102ee11f80ba875b117441543ab8a523032168c5b705a10ea61c087aa85d30d6417443a181e64ab204ec40b0139028614980a0842308443a343898d7e0c4a1b9c2c716f10d4e2b3840885a70b4c24f43438d52140217dc6a905f50cd610c8b588663183c8ea43238c8220ea190c645162d0c5635187a885d31a8c17443118d3a48f200ac15500290c0601c91d685ff18a420d42fd848a20ca15fc01b07f608d48b142bb85ea4a12158c4db062d0aae1b583671365045e192831d022e4652146d0df003109fe3878ad484fb181c306845484d719e433e84e684bf39a47f184151fb5078e26281e284bb3da421b8f6a84b3164c2c78fe4848f1aa417f422389a6484a10ed0f9089e128a0e3c2c7038d07fe00d92de83fb142c0ce8417139d077660b941f13fd071e362924683834484283407380e628a463e852d185501ce03985370a5628120dfc6250c4e2ee20ddc15905c20caa0c5c219050a1d1a0bfc03301ca1cb20becfc7016209c49f7417b8d5e19141db85e102c71704418843c82bf0c6c917831e828741ac769843720d905062a88ab8827f05742c381c4826f0a24143901482673b3476482851da504ae014802d0315041e0aa815320a9032e56c8a7907062a3204ec25101960272056c46908c22f4a055c63904ee09f40e981ee80e727642978c0a80e308f41af92e50e5220b2037c6bd23a5006e458801b11721c5445a406d8e32010638a8ad4807f1c6490c403d8d7e462a01dc2410519006e00d86a5026d00760fb91048037006c44080ad11ae00fc038806f00da01cc4a4803b12864c744869149020e18e48a682bd1196248424382a901461184742401b815a01bc036807100e6006c46e88770bee007498e88d2803b02b446d85e7007e237c85488d5007614b48a486391d5e028c461401b803616bc57686250c8e00fc4af90a912661b5c448931d229246b448a863906ae0ffc93888ce803700fc00e931d0036255c35291ad0d4e179c922835711e64fa4468401d9116179c35291ad0d4e49141ab887b27d221d200dd0a100e201cc2fb80ad00da0af400d8913118e179c15480aa80370074854801b241a062c03880730bee00f446288cd119205e42f3852d1f7d00f601e80410146452425a81070d4e181c383853d0266077c44f41218dae4a2a055c03d00763a2478a81af206d00fe0558cb1007e254a055c03f0156428446640ab824202ac4a14121a63a244a055c88b0c6216bc09580ab047a193c36a812112620ffc4128819287a23bc09f890482434c74095823d0c9e1b540ef862f06ca425c1ff878b0242429c1c28848815702b446d403f815a1c3c46e803f19621c3c4ad403f828200fc14a86a90e1e0de4055813f25fa233c9e688fd120e245415f8387068622420a0c0ad00da01c485082bc807f1c3c01f81410e1e233a01fc2a9128e23c40ef803f263a245201fc03f007639bc051889082830dec97b413f807a00fc354836d213d049e1608126827b16742144121807600fc485890306e239c205fc6cd0d96421a056c0bf027e04f405640bf827e02b405f90a10e1e233205fc0bf015a04fc0908635008200f435284bb091e12d4a29812b0d4e206c0a0892f1262239c481869b058619da0a0c70f128624ac477888b0a9a077c0518132827f048405686d5027e04ac8d69149128e2bb449983570c4618e42d78643119e0dc44488907047e4a2a09fc13f015904860568121122a4c7409fccb112b504860568121263a04f6387870912a50486056870f122502fe0569451015a1c44387893a815b04844af8957015a246498e80be826f01bc01e804100e604da056c12112be255c09e801d003601c403980ad025617dc49a881b121222640c5852d02f23efa056c121015a) (ReplayFast.packedGroup 6 0x507c06e840f016204dc3a841dd8546236c380914b0c2a457c0ee88b591ae22d20a4c8d302923be246ec26f2579235e33488d691b70fdc24648d98b6648141d648d391a6235246bc663206d22d68198665210504de76f88b50cd204da45ac669116904de46981371df11d2e3c286670ee9031e3a580c691ab3ed479a818d1fc5234e0d281931dcd126e2e7878911a606343328f38826f21540a44133826e04cc24d902e875b4d0c1d686651b65234e7c88f11031a3f22468cf351d4606547da4789a17a1e220eec3ab03b914c60d281ab03263b8a0eecc170a620772198d25306620d5243bc6590dba057484a80cd0c1a00a4a2593a110ed233e7f18f3503423a8a466d0691f52419c2aa8ed09117190432289e6834f069c4458e95031e3e9a465c19f0366391a0d3c1910356069a464caa70a5e2a7244fc8311e820684757482d905a227c0d481a51c5d231e41180ce918b011c7b348c39f523cac0ca8e96917325b4230896a916b3f8c4588e37031e3b9a458c18d0342394244fce8703423c4a44cc6090c32109a165d0d505960be2449cc170a6227fa24dc28b20090eae1d5849b0a6e14bc602486b832e3df20a4c1991ef1042e0858148903f1f6440f8461155d0116023804487b707441ed475192e61c644be474b90aa3bac0c78e3a82d305a443540c58ea203143a593ab1db9224672581a11dc1223603f92c0911706a40c98e4c85db0bb400c48878dba16cc35d90bb05db0bb441e4883a1ea03420d3c1a71ca92206734819b1ef921fe72281a11db521ee73281af1fc521de32c92f327ad21d66b88d63033e34da09bc137026521c64b5846912e521be71b81a91e6920b67e5882d1de121964328c4b10ca1184608486d803e060a406c80d12e521ae36e814724261afc9744111822202c20fecf811fde39b47f381fd1fd9128630384a090c321b4430886b1c5a06cc77e486d90da069c0d181ab1c7521b697081a5035238ca435c1b1243a39a2430ce5f243a3bd2429c5e70bc2306a426c7f510933efc0c68f408feb06940c98eee8fcb06647f6415782ae1f922f4cfd70fea3d322f2c5e50bd211944e6483390663c0473681951f01211650b8a20879f0fb41e74843832a399241ec16f238520ee3b68e6d1fda3fbca018f80885b18ec216483390aa3d04418c1a5035238fa059cfd71fda39b47a68fd11e0206bc0594523820a148a416c1af1cb520ae0d78e6c9047009c04a93449043196c8e644a59eb240ec1869006805f129401783b28e9b1d3456a4341904620848378fb70682418a171d03120710b7e16f82e31e4a0b847fd4825a0a640041708f3885bf0b8c16f82dd1e0d208e9ff92d3192d20865488bd917ae127c5ee42e39fee3c6c171903c808b012c02247e58fca3b5c0a98ef2903f1f6454f47a796e611943d3481d87f617dc55b807b1015203640690850afa420a406c5850b2242220aec45307da05723b6c76d15be178456d480b87da45ca2edca6114fa29cc5188a7b0bb602ea404c809208a3d8c1859012901320247ad83071ea52026184830d20111ffe184830d20151fd6184830d1f851db62f39426823b19fc08e44078c1e44a21e6c6bf02bd00be2da802e837b177c394850680bb06f43b6874f00ba4b2c7a3415d8cb2115c22984070799055e0ab815c8ef7086c170877a8fe3014411380808fcf0df413f423380da08ca3cdc79b15a9087685687030e02181c10e47e582b2055c0a78f488fc3014404047df9c6e198c71f47db9cca198c73645c98b922cf2011c4bb0a76008c040423395e61c6c56b40df845a08cc17c40db9d12198c74240d981b6037c06c47d988d2119454d40df81ca037c71040d99cca036476140db81c203a406d8e268fa33e043318f788f573b0c3318ec68f533be43318f0082bb05740a88ed88f3b013407680808f37178464047899f92198c7e647859e2a198c788478187f6141a3bec77d12ba1c3c4b2477d99621c544b040c9819204023bdc15910410a7e12891ab053d1de602983e9010106f60ab81bc808b011475b43a5a0420f241d284ba8813011c204475d850a0a2475844a38cd23a9a1ddc109094509fe1dd875d04fd1dd63348f3889af0fb426b81690a0d1dce1448afa8ee30e4c17d902904da009ca1f44f1867613c22c1c58f0b063ab23b7cfc5042a3f3a3b2c2df05c63fd23aec5750e260eea3adc71315a91d5e14982270409078610d830922fa1ec43d987590eee078409a4755a8320caa3a9c97b014629123a8c0c5034e214a3a6caed08d211945fd44e78d82139a3a5c197033638b2062d19301891d26539867d12d11d1e7408f0d032a3e323a1c9f90e3627da39fc71b14091cf624891cb08391bae07b86ea8e7715848d841ff82e203f40ff4739892a4dda240c61f0c2e156c84c4267809a12020f5c26703a607aa39bc67f0d2612ca398c6190c221152397c0ef27961134949449d80a60fbc24e41c78c5a071c90f472da5d24c42395ca7f06522bb2394c07b19251c7e7728f770342393a26ec4dd261d1c5e7ea8f2d031a3eaa37bc2c306291b567ec84191cc91b4656486a382f22a4a33ec17914ed19de3fd8a988ca7064c0c68f3e8ca301fc246464fa1f61834a0f462f832a063c77b462992e6502c54646258c4a3ab471e81991cad18963128fbd035e3bb2312c195033a3cfa2fdc04f00a2))) (q (q (ReplayFast.packedGroup 6 0x43dc2aa8ece82d32e8c38a8ba4827b252c0f241119dbe199441940b38f2219aa04cc891031e0634718402380463b9c4588f788047008c458818f1c6d008e4218ef8801f1b7401180b3021a003c09e808d013212b40b7810d0262023415184bd20fe044413a93332342183428c91f527d504f600780b3095a04f447840998ab60612007c00f0ab6008c059816f021a04c43538232801f2fbc0b486fd0d0e02cc011810d01324a1c00740998166008c086816f0dba04c40c28187013247d41ba863c82d3008c05984a702d20d0c0c34407882e104c731416981664c6c01140b381b2119c01180b3011a39ec203931d02d216742cf8789116a1dd40d288d288cf05a42cf855b004602cc0468187030a046423387ed23f5119e1b78398880f008c059808d016a05a4281859f0ab6008c0598407272a15b2203d2992472061a0b4c0b30046005c203874b02d20fdc95d86590ace4a6c21bc63b2196061a0b4c4070166008c46c83f311c2141c0ba8168880f008c15192890167008c05987490ab615840c3927508cd055e1049233040d02ce05980d9a29617b2059c7490ac2008c2ad91112822167421b92b325a2061c2ba84eb27ca4c74428885b0eda234c19880b3080e0e342f440b382ae03643b688d3016612ac8cc887f20b2148c7a0474991c610da38cc6a51629154e5228715148d10de21b8023235208cc21b8553004517a606d81a10ee9154e97686a50dda181c38086850aa60342275c59f01b910de21b859f0ac2452c906855b11be13b4275450da2960fec88388b889d707741988871074a118446744ab90621ea40d787da88cf452c8dc91bb238a01dc919865b049e4d1221bd20d04650d2e2c981a514250ba6331866920590b561748ad082d305a41cb418985aa00c20b4c7ed0735050e456871911750116046834b0305008e47280450b3a167c2b0855b004614f40a1928111dd050e0b481430311101e3d58fdf086e3f9a0c4d31d11a5050e316914b0bda0f3c8a5816f263a140c2568429080e46843b680f70e021fc434386bf06aa0cc420782fd0e9206240a185e8881f3edc76084371f65050e0c9874902861ffc7b74169a29617b427688b50b9e221c0b4404591ca1584207859d0b3e011401141b1836214c40cc8f74838b29b438a8a6e82d325c44b7896d111621144bb850d260101162ba85050a06005c98e9281229623641e784ab02d217b402288d306620bf43b6814911aa119c2b6843508c60e34a3d8157041e1f443fa81c509d644b23e8c7d10fca1ea2410d14b24662082207c8e50b3a167c2b08023085240841f9931d156e103c469474b880a484224dc7890b9e126c0c6874a91e341fc477c4ad0851215642a80c7032606a471548ed835e06c472648e7832a06640cb8e9491cb008c471d31d046523668d088e491873b0446c8fac8fbf230c3ef8eef035a39623efc19703361f7a46cc28b1f1523263038a188f0303f407a92b28adb0e641cb80f703110bf645b87151175008e01191ad11a60bf428185050b3e156c01191ad11b211541d2888088ab4e5421a92bc874b232429b88c90a5a2b3217ec8df004646b436e82a305fa507c89d80dd0c1a1854961875110c20e940b7878085fb008c8d68751004646b406e8893111a0a8c46f8881281202c405b8029004e024417e93e10ada081432c84552742207496e48d980460e6246acedf0cd205260a488d4910f1e242e78193116922060d388811fa5202e44988b489473dbc3ff907286632ad438a8ab280470cc4281859f0ac2156c01184a7095e128c46f84ed11ba221c883880a874b236433183a4901707743b683a5874a1e164758e5903523efa1d2c7db0fa206747f64331804605bc283912123c2202c3c0888d054618b425784a3054e237c46e838d0f0a0f3434388e7066208cc85086a70dda06f413e8293074a1db42ed85e911d63eb44718f9e91d7063c0c98eae91cf15b4327823291b323644738fb503523942473c18f03263a8a46ccfe30fb606743e844a38046237c251855b0ac2167c46c83fb117121c64388aa491b31e242e788b50326129c25784ed110e0772251c02311be223446c88e681b7036c33284a291cf12bc446816f0dba0bb406e86bf07360bbc19e48938756224a1e6d2330799238e1848f46897b01ac0338506874b25cc09bc71b12f5008e01188df09da0e4409b855b0ac2140c25e86a5074a2adc8ef88dd081e077225ec8df00460e4446e81370ab6158446980c7097a0524039846110e31c54553413780460e4400b82a711be223446e82330c9e1a942b681690dda490431c81bd24b642b4919838d0d4e1aec06890f504fa028409b440f818e05243318832826f176c3b68809106621c2011c1370c9e1a94376860711ce103c151888d11d61a144718022881f237c27685610a060e948ef8ab7081d23ae09b86a511d344e4376452592e625c4292896a91cf23841f988e581a21c0209bc8df09da04dc33c86850d7614ec47088e50ab6158445c840e91cb04dc33c86850a76238428388e382ea0e6a470c59f2555237e1fb859d11af154428348b9a296473c1cd47858e024f7c30a941e826f13b409b855b0ac2167c2ce850311711dd63c286650ee9234e4bd871512f922e68a5839b239e103e2e788b50f12064c0eec96d117225c44b7849f12ed04de15188db03ba) (ReplayFast.packedGroup 6 0x5ac2ab43db844a0f6a275c2452889058e324816280af03ac02b44ab989a118460c41b19a2606c46b9411b8d2a046c02244678c26174222ac6db28fe0bb2213d31d06f602da211c04b11890e8e35286ed09760e8c303806108a1107e36d86a50d4e00bc25d44179e663ec40ca8ea0881b103420b89ef0a86278220bc5410a922822206ca1513c6153c4ff440b86120c1c7aa4407850e39f2201c2d9234a147a1e7c97f0e1e25ea1d2c68d0d220bb21c3d31d0e310dd687b854721090cc619888b4868719749f38e8286631dd40d780da84c30e1c1308bed07022f12130c38716bd07f621481e503fa0126429804884bf4a049d39409204e100c3a041e583ca097a11cc261034608e497341bd837a3ed2171c6070c1e0a720ead31f03aa0c720f2c4070da906c60d2818d1aa5068e0f281a3032606a472b41a39efe0674735419185c6068c0d88efd03223baa0d8c531033e3b720d1c2e30362068c43542e385c63bd42988f2885c706c47e9818d1f4d0b2e16582e31efe066477f42e38ca6069477642cb9f7a3cfc0c68fea84c34e146ba42399aee386c0c98d5683cb3ab47de818f1fd507760ee81910356354a0eecddd032635120decf930cce3efa0bec5e50e9a21942f38784818f031c42a817d1c8e06bc76e417d833a0664716417582ea21ec77c417590de06840d28ea282d30b2c0f9415d9d6a38a40ca8ebe8223066447640b3a14a47c48894049971a307a007c049001e46c2024c00f236a01240ae811102ea05a495b91e9263a027c0b784ed0466140c2d5845d02fa39ec00f856d0bde0a9c1ab876d083e154c11e862b016609820bec2fd086905a60078049022205d4257837502d105d60ae8049095a0444007816f215605d428183a508a905d60b7855682bb057402484ad001e04440ba834306e905d602484af001e04440b4c169236a06f20b4d2450465057602484ad215610a4088800f23d20f3c0b784ed082e03741c88503235a05a2088c15d0092003c0be92b702220434930411182fa05740ee804908ba003c8f485ed256e4c7411c9281095e0f3c27691b511a60cc417e876d083e0b8c0ba844f02220e640b786dd05da0ddc35f81310056083409981931185077611c81e482fb003c024815d04721d2c0b791e901624a2405b81dd004a4ae4098829502fa0fdc270423982ba012431684ad001e47a40b790ab0aae46d428183a501ea02c49348027004a0bcc098833b0bda0e240f48238874b4684846415d809212b4007815d06872324846415d801e0124257815d0c161bb20aec00f009247a40b7815d215607748f48343257220ec46983a50eda23ac7df415d801e47a42f6800f009205bc27691e902ba0d0e08690c724420d06436840c82bb036c45a92b902b907761fd915f251e12aa0bec5ab101505762e7819d03b904461a082a9083d0126007850d0222012407b800f23d2108c87f84270222012407b86dd001e108c87f86830cb205741a1817d0b550d0e87f868323d20d0c8da840a8847119c088815d001e079421180d10e05119e024811101ee4a240ae800f0092119c2d5881f23d213b40a492b903b9109e213842301a1109e441918c883f1bf452743419472290451b849f1475079600785ab11c5012600791e9084e0fdc0f288830091079621383f7001e04440ae874b23d246d49d381e50cb20d020f2c42707ee003c088815d0e96121c20f84eb03ca180c13a44eb884e003c088815d0e960fdc24391e90bda46d49d3931d0662234c76f8665109a05d2213c15d001e47a42d5915f0f121dd445a81a5108a20321a0d44d211602c2196c8491fd907960468187065a060a0aec15d07260e4400787030d0e43548f491b1211a185430391b5254a42c4855868522022e2c08893a702e61bd427680dd0a36061c0f285ed084e0fcc17e844b086a08b427582df0682202438a8b6489d7061c33188cd11a6154c1b281c483cb05cc281845482bb13ac088800f02ba02341408603030e060c202832c82bb003c8f485ed215622d48da815d079e04449d386f50b9e1d240f2897712de25b442283b720f113ae00791e9236a057408893a701ea05cc2769289016249a404890a10a3e1e441fd85f309d51e4608880f52512003c05880910a3e47a48da815d215613b43a481dc8e970a8c07c85aa8e931dd445a81990b9d180e1b791008223180c088800f23d217b498e88d30eda155237eca5314ae127c52846038222003c85592b3211917a641686650aab227c7f6882b1e01044600781110a1b4a949094111801e46c4088440b854621da0aec6592156057407780cd0052102c9e9416985fa14341988871086a11842a980a31d4a389c21d8e9e822305a40888467001e46d42d581bd214216ac1194169801e044484686150e061a1428d8393072247a48da92a5216219e45c5910108ce13b429d92ab220e061c28687df0cc62024468852302d114360ee90a911a512ae24385aa82eb3fbc763843b1fbd0446255850d0956003c38192a5211a0e641cd86790d0a181c30a81750a761bb428d85070b56121c946836d030e044446944ab801e13b485584ab23d217b2291c5370a5a2eaa275c1dd074a04cc52d871514b912ae3ba80db116a06bc8f48703211a1a1430a851b03b9119e1fb8602882f46d487c43758b56140c301434387ee235a0f2c6630cd2)) (q (ReplayFast.packedGroup 6 0x49658f8c77024a302a1b3c36306cd143e2ba8c8d10362fa438d8bec88ab11541b48363166108ee218823b16d910c61b2835b06d22c42155c43105560da458244dd816a17f405b419389ba143c0d481931c91143e7c9818f1d0d13767b88fcb033a396a265d2c9099606a40c98e4a8997132c7b941a5834a3c7c7e781a11d1d06963b381a5035238c2265c19d1cb9049e24886b9024d118e613870f185510fe1db84dc887b390c74840b98a961b5c32480b888632e5c1b28b2e87831c3c5e74321847e4b943c58813214e19d2090c3ff02420d7c19043b98bee17a2190c66d06410d1e6168b2d194216bc63f413f8ed604fa11dc35b06be2c0a05cc3b70b62124428783c10c26206405c823b0e0a175c152428b8516489a190c6710cde19cc1a38512848714bc20e81f7230502f61db86490d6a16c4248854b080217bc40c88170fe61c14400843f087a0c8442f84c90996198423185e31daa0ee42188745048602f22f7c54b0bdd19461b4836316d1145634e82c30a29193616183468c8714bc317c4910d5e152c1db850f0e7a206438286c910bd0f6e9ba9104848f0f6c1234515868e1452309c40122061072305c6a523cd17ee950832482c70edc0b145f785861a741a3c6d9068d17be0bc92d48bd3124437d45e58d921b2c823456d8d0615b22ebc1f52209026604c85d68bb71c7c3178e61031a38d22ebcef31cba06547b945c98b9e1e240c780da88b71844654845a8b7748d4646458f9f423c8c0ca8e908b171bcc64645899d163c5c0ca8f9681872b543cd80c28afb193c646411b8eea046c06d457b98da14b460a44058dbe183430a84052585125e24b911e8adb19ec348868f0b110d4603e8075091509561a88254808b1f640224245848a4d020e9c1d328c1022604490b48aaf0fd42f94553874200a423541c1861207022a7cad70a5e2b121a0c10d0681152672f819d1ee9079e19981e709f1151e14a80aa8a871a142594541963a507a1acc9c913620d644cb4531a35a3232292c6372739147e3268b0d06ca2daa1c1c38315e113fe1ad8bd689fb16ec5b78363172d135e5ca89ad144a0d744e244cf81f24a221dec079169d0dd61ba83bc870729fc1c18a928387070c57844cd8d52212a260c5c9149912ae2a8928d0ca20cf222bc5df257d0d9e1b58afe86c30d841b389a488ab268c32b8b4085cf0b9c579445186ea324220fcca70b1e164c2c58fe085cf2a5c1738a8288373cb47d581951d3109de5f08b871766322c13b8b52881b452c1e694590635101e6488bdf05ce2eba1e2c5290a6630221decc2908be3142144c3bd078a0a141448e22878b101c71243bd877a06541e2828505123aea1e2cebd050e3e1a1dec75d1e120a1c75943a3800610642098cd0870b03cc24542ed85da3f2c0718e6885db039c0708e8685a3000c1f083d51c0909de19483a883fb0134029845283872a4c1c28a5882fb0a24260412b804e070a022caa308be2ac2017c02f0d0618443808276805f08cc35286db008a04ac26890dd05da00bc08e412b846604ac1de931d0d4a124c27e86ed0746181c306845509aa1142095c2330db6011409584cd09a21a9429384bb005f1a9427f84fd099e134426984cd0db60e341bc83710dda4c7401787630c0e17ec168831b0ba20adc99b412b84661a9427f849309fa0ef402282a7071a0e441bd837906e24c748f591d1227e23743b1812b08aa12b4863937d02621b1436081fd004205f415b90b11012176a095c4bb078a0ecc09580c6878b10342f28fff20a23cdc84286cb0ef50a468d2829080630f14018437586ea12ac2328bfe877b01141fb92bf263a01141fb87e726550ebe321864115d509de13b81da86eb11a4255427f8fba0ef213bc70f0e2609da12cc71b02bf1c4c57a411b832a173a06bcb7115e50176084936c808b01142d9805d0bda0eb202ec04528fe0fdc3f38003074e4aec04d8482808b011402e827f0bda20748f4405d89260fec98e86a50dda17dc2f6860704561b042eb805d00c212ea02ec4af02be149a022c11b00ba0ebc27e80d7008a22d412c86bd15aa0d2e3878ad882371344022c05d075e01b424984fd01ae22d43c485930a82011420d811b00321a941a5877481af03e495d84270fcd017602e84d709a6136427f80d706ea0cc43cb85e886eb071c257815f88aa1b7413f40d78ea214c48f5851f1169017606b805d071e2e9c90780ef02be1d4413f83310dba1af4293415f916a1a9437686070c1a4c940af837523d61bfc22b936e82bf1a943768607263a0dc436d849309fa13442678527083e17440af40d780ba13fc3cb405d80ba22d406d87890352035c3c488b506ea15f42a0875106e247ac0c340d780ba036c26888b50f1206a424984fd0ea2164c1b8931d0d4a11542a092ed1601017602e823309264c74352853100c2135422a84ba80bb124c268805d0836149c06b85e90ea1035e1b8931d0d4a4bb49ac84ba80bb08cc2688493263a1a9422a864f0906236c292865501ae211428f8fed00ba3d022a0c88712e514c698e86a50906236c37680f3245911e623c831e8a4f0e9400c452589764d44063451f92e225cc2928527263a25f208bc693022d0e9633f83a488631b5c9c641418a9e05020ddc21b037509662bd825880b3084c02c4037866e00da0a7c14f0861011608c80448a1b) (q (ReplayFast.packedGroup 6 0x49608d802300620e4406482a7030e057c646931d227e0494252415f8062008c1c885ba8247055c152411b804619d42a740998cce2a52011c0c90062061c1cb811b0132057c2a7837b031a008c09184d324b2088a011c1870d9a2b542ca8023263a120c22b85510ad248cc0a5418d872e057c06481870236176c04c840d0d220634091802f001d06360c386cd15aa166472083091501057e1cb8031191a0dec64682a7263a06d42d7815f15a9046e1cb803101ee09bc21340c980620324065c0fb140d03269be818d081a0e5c08d837f06ae047c98e81b501961c6c06441b595a62a4c5648a430a262a8a0c6c56f0ae2124c9be839702360dfc13b83c700620a9c98e8653075e16bc0fd8ad482370e5c06dc37b0a9d032e3148a8d147a0b5453440c9880e2a945408a95036a2b2a042d2a906a20cf2022c88d264500c60228085030e036c01880c5871e031a055c38304b2032a018c08501b601140c380c5280e4a3492c86c500621c0430384a10f021bcc1d5403180ca061c06280ef01fa483c2b88c8d01560ef408d803108f9021606d804526fa4724016802b0042009424c810f031a0e3c0ea8077251a496436282b1064a15c464686db263a1a9413b82eb010a03220eac0db2392043c24c802b005a05b49be81d505620cf403f854f263a1a941d983e70a0e12ca158c33724b21b14144c3c30649093619390e314fe451c10441d581b606341c791c909320094010802d26fa01142b78c8d0db60dec98e86a504ee02140ea857b093a4c0a0eac1870b92194a0c6c0db02da0e64907833d24b21b148d691c9005605b419e810f26fa0c941e18c8c81b701140c38447073a01dc03a80db072a0dfc36d818d073603f40778bef1042452c947811b15da4c74352824d27c20f3416986bf03aa0df426982b10b1e09a43a38289166617dc5a842698d961b347dd81951d5509368a5835707510636022839d01b601940c385710ade0e6c07e80ef077a046c0188aed0ca21b2c7978e9b032a3eb2018c11b04d2070c1c1809d05420d0c12682d30061036e1ce807500ee111c022818726fa04c424c810f072a0d5c1bf931d0d4a063485d928f073603f40778821079a0ea42e780db0c521c6c203c75315490ea653f86910413296457283a9152506361ce8075088e0e541bf931d06ae04c424c8025005600b403b937d00ca15c42b78277078e4a3c1cd80fd01de11e4104829b080e06343b68ad504c241bc2ca9070873b01140c3839d09560e6c90791210afe18c4246914b079a17d408d8691035d0eae0c383aa8c63111c336839489570e7422380450ae215bc1cd920f224215fc5d38631091a12ac0c385f50236194a318d31d1919163e08d858e888f0114143c2870a9d0e76503839a850f0dec055920f073909a632e84470236070a022c1870a7a027c14382690caa409c318837f0d2a0e3c8a586b900ee4a3407c882127c21afc947837d0e02126c31f931d078a2a8c5698a5914862b2431a804521b51ae63188655084f109c1bf46958caa18c41bf86750735199e0bc8aca8cab42842a74631872a32941cc454f8466486a134c50d04d2195c8a14269a1420a1c31882690caa47248a5802b28524a842a793a7026608cc52c43e78d7a2f041f346558a1a0e6a318c50d0731163e576832d8c621b343334287850e19d464642878ade15c40c383990b1e0dfc32b866d016e3f1c76f8149077a19a432a8aed078a0a1c061832c8ca72bb41438ad28b1f0e642c4c37b1919147e34f87111939051e0a3814b005604549864245848a4c7a273c6530b1112ae24983c688fb147c2c743ab875608ec2a443c7878e139a042c08508fa12aa348c72b14d5153e2a785290a6a2b32346c2e920c619948124675a63a1a9492292688ce7309c6588c288ce34284646466f98c64a0c1cc866da63a0dfa328cf191d1a06547cc46319e3a1b2479044798d8a11e22b5c6c90c6106667918fa103324172287c70f0eb504962d78ad514da1c4c092850f0ad6144c61645af8e361c3c5f08c71164630648cd8320894b2bb428f828724a23c0a1a3c651094a3d84185900e83f71c4c38d83470a1d063638d81fa82470634091440795da101c143c711165231ec5f48513185109de36d84af28fe16ba0fdc70f04ed0166109828700b207ec3c1879e8ccf1b2c79e4661831e3aa232bd31d09b9194e329819b035a3b82329ce31032e392a328c4a506120c1c7a844bb892612ea2d7c4d11079102e3ff840b1eb905f610f817c81cf41047ce819b1d1d018e07380628af705b4a1b44058c32101227fc65109fe15ea2a4ce950b5e3e9a0d7d2b1035e06740cc8e30835f392c0d78ee0834f22040d388cb0a9110c67bb81991ded0fae1f183d720f50d9e00b90dc834303cc1f540058d9e00120c6c18d1c72063c774418d83420634729423b847610c41b3446985be0d941ad846916150fae22283ea8c630884002461386b60d9458344518eca3c1416e8f1886eb0dd422845f796862d245ab8b5508be177441245ef87c64ca2046c08d10c113de1f184f68baf175c5b9457b8ca22dfa1e2c3c50af5178e79382e11ff912de24a84b68baf15d43d392288b5f065479441d78d7e0c6c18f81d70785098e0ef863104c5123e0ca8f3a87b71a4c24783b70d6a200488583da87d70fac245451386be08fc05186352145) (ReplayFast.packedGroup 6 0x226404d83f720fe03e499984bf01023544107801b1a5e011c0a891bd00b9006e25f800309a64dec00d8e191c02022c91b843b19e50126041801702de515c70e8d71015201241fb813d0192043209ec3f7257d0436024808328ae3874054810d027a01dc46d413d802e18242db85b503de07b409682f5088503260038003074e03e4267933d28123f1c0408d51086633cc12b820f019207a423882db28be04f46c5410d80060e9ca2f827a8093020c00b8e0928ae38746b880a9000616cc190828910f2012422f841519aa0434a0483170e6211ba024c0491c390c862ff8e1c863f2b542d98c110bba304a18bc175100d0bae2d989171222177448740a9a8fe515c18b808301520c7c00183a70c1244cc30886830b3a1c1c0ed85b309f60bac30886830e0e076c30c868f0a3630ec70f431f8c221a0c2ce870703b618641fb800309f60b5420c831f09c2502422d431f8b660bac66c43178c22020c05486830b3a0b7e38381db1c321be46f540a9810616cc2da80a928ae0c5c00183a711320b7c6bc8d6d082601262d98049183a1a7c61142df8b56001ca2b831700060e9c44c80830d1e16cc2da867b065a13ec58a82df06420e8c20988dd1c1e0c7c6eb432180060e9c9cb889909da15d434185b305aa076c8a6800f17f20c846048c23093e300a16fc003074e22642d9855b22760c940ed810d05be0e8c024432da8ae184400183a7272e0c5c44c85750d0616cc1d683211c1e035c6588bbe8643000c2d984130642307461187f90d3e1f5422c8e04864b000c1d388990ab644ec08683a30ce50c5e3418611062e2efa190c41308e90c7e37480d6862f16cc2f682eb1c390bce9a7805300a2013c341868f0b66511c25e85a7125a249449389290bba4ed4a4242eb9962035a16fc7cd0006383c66c841505ab32c423142d399621c3c514427b8c36182413d926f147d09ce2db827305ea07c215ec80710e90ac600183a728be16e40d48cc08513386470485851ae1043600183a7021a226486b428786be0c8213bc06b00ca12320eec1dd1ae634e40cf8d6484eb438427c831b0d864f12138c187250e439212cc35f06d62a5a126c33309f1082656a89370bba24e2091c2b5024506961de849a8217137c0854191831e39fa0bac02306f2153a0afca7f17062a4a094c61f283d0496754848f1f71046e1b28a6e81ef1a1c1d240238046153c906881b1919032e2fd831e81834d242b640af86d20dac51740a182f22a52022c665018100c61808dd48047028407b80af0046195401880450196069a07fc0db0d9a410a07bc0af0142430c3f4839681b71b2c364903e815f008c05780db032102be0508023218e4c6c976851700fa036c1bf80ada63a0492050c0a1008a02ae1c8853124e6153a050c0ab0142008c2a0854e8157011405088610236318a050c0450046036c1bf80a10fda02bc46e809104ed028601180db06fe193c011804501b60dfc1c68517034a02842b280ab0d22003c88f40ab871a10349198729249d02868cc80ab008a008c1c681a501b60dfc8cc85170a320a9c07b81750a4a03fc0568129012602842b98182815b02b42eb83750e9a266438786cb0176290a094ce8300c204a207fc5df03861d8c331855481ef03fc88f931d11b50116022815f194a03da101c20914fd040603e807f067903de07b80db073103de07b8259004503de02284db02260464095815f01ee0214946865504e903de02280f7191a426c850928281ef01142c4866e808b057c07b804526fa47240b6802b021e040490780850679040601180f70ace057c02290c3225e120c8e4810f0056193c9be914b07320d5c1bf80850af617241264085866e1afc144404580460114327854e808b008c07b856502be04ac8a58045241e4484a0392ab02ae4a3435f8202808b057c011851701ee159c2b280850202011488f854e8203452c095833706721afc91983c318ba47144338183020219fc29d82f2810b04ac04283511bf64aa435f83c30407218c43340f7840603da12cc64f2285080e0af8203071e14c2101c15f2186466441680ab066e080c334866502ea45142aa420381562bb40e18203212617b42aa851f0185057e1cd82590046057c138943f24d202441ca837f04ef4cc48ab427181b60e5212cc02302be0a1c12c42698d921b34825425983220e520fdc0d50bfa034a0dac6611fd1057e1ca802302be1594976856707361fa428b8519036a036c14041b5a2424aac0da91210fae10b4901418d85d60c5a0afc0f702be0e6c338828082bf008c976839b2242057c36f81fb191a14941d9920322424aac08e818c83f7008c28b839b2242057c3e78af903f606d484d8c8c83f7483c2c48547191906761b4836314c504460888e33033a3b8a0eac3f5096906d688f837e8323193c1bf418d8d4a0d9ca0b415f81ee1fa41cd41258d4a476a07bc57d0045032603b807b26d100c689784dc8047061c018802307260e340d3803100460e3407b80c9024a02dc2a7919128461baa092c03100460e3408dc2710de6153a064c03101ee008c1c68393030e032485b802523920642064c03100460e34138858a804700c40c380c90046483c890839101f615fc5d3811b09ce04948a59107079a195415e90ad0cf2153c8c8913f0f9e1a440af8ad504d20cb20afc71b14da0b7c23485950bc5))))) (q (q (q (ReplayFast.packedGroup 6 0x46e0fb811a824f0e0411f8aed05520c8c50d412183ee275c4ec811b8b861e5441f4117822e42b433c915712d5045e8d991b5002208fc36c8117023604843a1801112f21b648da91b30236048429e8501024e159c39f41278e3627aa090c53d141e27cc4ff85010ace278a08dd1b50a7a46cc854944913e2280c28089e0822f18d48da853d236608fc16286d9022e046c0938121092225ba093c6490c8227a439d8a0e82430ffc2d8873304f60c4434d86a71351046e57689f915aa1404a2489ea822f0ffc8d985b10db2045c57689f90c82210208bc71b12f100469068a91241a00444da80c9a496181c8a44011a41a00449228987138a271c2f091ad0d4e0d5c4d289c306520322006c55b257200341a084b682170c6408540ff866609d205bc11b01fd01ce811853880b713ec98e86a50de20d5c37686230c7201cc40d83790a0a183408b8607024e016c0c380b702422b3c27d931d0d4a1bc41ab86ed0c4618e4039881b06f2141430681170c0e049c02d8187016e04843878aca8243048414381a5161e1c3c589428787822f420d2c1870a5a028c72a80a10e1e19da05bcfc711ba137405b92690349048614482870a5a0482143c2870e1e2a92143cb77185a0a1c6104289946a0a243878a44851305e458d8b05165a124435783b880b7061c5648a430d46016c5b58bcd17ca14b405181df1f0a395405ac1f1004e02d202dcaed15e22af45518add14d6016c24885e90d361932143c23f03be0b0c17291fc824f003c9258a7f15921a8c5498a430dae08fc41387c30f821f143c78725050e300c60e812716e90a1e11f85e90146317c1318b8080e713ec039800f12f101ce4bd80730e1e25e208bc6a5092a507c17b90c7162901ce27d80730d4a1bb430686f106ae4c742828a2b13ba206c1bc89b3022e0bdc24a941f218e0e1a08bc9cb13fa045c504849107fe14543fd89ca80e701cc4fe86af14550436086835884ff13042e08a98842f19fc18e4141884a085c21281410a9a2aaa13dc5b1189d09ce23082ff0fd619aa132c09702790486090865f050d0876552870f1545085e0a08aac831b05e454b400380060632104c003238507be001828c83db000c26641e98006149a0f3c003086d0786001821c83b7000c14f41d380061cb20e3c003038d006600180188373000c89141ab80064ba20d4c00325cd058e0019094827b000c3104117822e25fa091c1230f3104860bc812082370d8c1b58b0e815f02bc08d8a46822f25bc2a68970821b0d844c3835d130503fe5f5835f1655036e06d80ff20c902a68e4810f069d0146054805081f31ad421f40c985820c52060c00301e20a42054ccb115de1c3c579409b87fa11840b1408794e22bd41948a848107020c5768a270e122892041c2d3196901ce35586b313f101764bd897d0e2a25e202dc6ab0d662afa028caf510ae2bda024c15103c1002e077800a801301fc00440438d0a045a01cc37703cd00c613281d28037208c8e6401787221dc2005c05100b5002603484f4800f0f642044003a8fe001c0418009000603f4855945506fa3232001c009000e002c00b808300060e9c30c868f1132224c28d80dd0a1a15941d182d503b5002ea2b8e1d001251fc00540098012001c00183a71132168c04140098012001c00186830c22186434785b30106167c2d194570a361c1ca3f807303b60b542098e0f0e12035a004c083000e1a0c308859f05bd001e00183a70b6616dc054800700d20144029934f001235c4a428d791272250459b81ed2486253c29a88888013001c2d980390012221444a85dd111100260038051269e000c1d380a90d1215b425e84bf003600e42d982090086026c0438411009e00241798053035606e40ba8030808701940298051003e000c2d982eb016214cc20c8cc3199e16fc4444039800e013c004934f00a6014400183a71a6a38140a880390822026c04383008073001c05486890ada12f425f801b05e614f49a78065003e000c0588cd9021a106443e401ba69e014c168804f001201440218003007234bc6d18e011c3a054410b839f0b7e09fc390400780060e9c024809b000e515c6bc80172666006c15e8a228037001ca2b8d791446000c1d3800728ae35e400b8049013609cc59b8083113202a483f802f266644ec02e801b0a5231d202ec00728ae35e405485fe800f001c054801b0b2617fa003c0070b26006a003c003074e012404d80a90106006c44c8017266641fca2b913b097e001c2278d5913fe45fc2858d3509a6387a024c0a90036012400b8003074e1864347868900ba032407c8cbf08320c7c3008529018206cc6b1817505ea146c59b8c0681f302a400d8049002e0174064859301f104360d581a9199205d466b40f98152000c30c868f0d120c7c4ea84190a5a03040d58cc905ea05d4158851b18d50176024801b010602a402e83a3063e180407c8d6d197e15e40d98d7502ea358a07cc5910352334202ec0170c1219ec999913b1126490c37780b7054600bc1e28a228093006c0548017009201746bc844f0006032466c84190b262742064d3331f8e44ec921889280bb020c00b80a9009241fc00d9465090a51fc2b188928093006c054804928ae35e2024c00328ae113c70784130b22274200dc0830152000c01c83a71ae2001c00b816f28ae38741f080490822) (ReplayFast.packedGroup 6 0x1ed2043ceeb018e39540d68549071e06bc0ac8391259a087c01a800501de011c082808705c23e1427993991f7e1d7c118852b07a60082043ceeb018e39540d68549071e06bc0ac8391259a087c002832b0f661d3c0a740359dd639540d68549000a031c0a6816502e23d140d78047020a00d409c875f010e0e440c292cc810f021c0638173024a0f8c1ec8fb50342105a043c1c9018d00d60638173024a05947a2807d097e130c2628fbd0e5e105a002c11f013e06b42a480c7032a106c0028f4506120e3c0d74005823e027c0ca81ad0a9200d404381250836031c077830502ca05140e69267004a0e4425f806f27ba4b342ae80e30c4a001437c88be810f106c06383051aa603147a282230192499c31286a9071e474437c8087035d031620d80c5061206ba01ac11f013e057406381950836068c0d7803506123d140b2817d023e027c0e680c68347027c08f81ad018a152201ac09f023e00d40ae417d81f603f496688d10cd205f201ac11f013e06540d680350a91056e2f98fbe806b027c0638391071e072c0e492cd035e106c0be83070cca19a47c48fbf03563ed2002c15b0aea047c04f81ad0a92031c0ca803507220e3c0e581c9259a06bc20d821f0d9a001418393211f7e3e242ab8f30825704ac0f841899c8a3a1c72a8e9907763a3a026c22d0099019611a8064830b087c295417f83f21e1c0bf418383461374165417b8e2e44dc2184143a0ae405c1858f6c826f0ccc9f1831b0d8a18b206ac06f01a904664bc83cf00bb004402e40c181820a9200fc01f0231045e00f8136817b007c2f840a7803e07fa052c01f057d020600f834880d7007c23b4069803e112a033c01f0871019600f913080a7007c15b404f803e10d2026c01f085d00be00f842a8043020400fc04d00a6007c0178453114e019498b80a50042060c0278041215222cc43488a9115e22ac05e920d1145013e032802100ce1514459800f009d019e01088a880cb019c032806900d605ea052c2fd1165013e017801f00a60134027846503c60692017c06700ca00bc459804100d201ac14a806700ca00bc0e68021115222cc020801f00a64c5c00788af014a229c23283b71fba166483a40a5830600bc00f80a500a6013413e81750de502964598143005f008400f818300ce0194034806b005e22cc43488a9117a4c5c2ad81fd115e22ac45380bd1146029c0dc8243241a22ea010c06700d20194035802102f500be05288b2804300842af81888043060c029804f004205d408b802f274a24f457686bd0e222562010d1ad053d007e00f802100ca01ac245837d00ce01a4459850f1179007e00f818504ca008400f806500a6013c035859d0aba09ac8ab8486830b00842d085a3022d0086033806500d201ac010817b9166029445e402182f60084455417b803e0194029804d00d642a41a9848a8043007c0108287229100860c188a9003e008413b81752135008629e9317115e22cc22e8561114e10040bd88b6803f060c14f88b310d222ec151801f004222a414693170ac2156c45788a7048622ac05e81b9114500862af877c803f0a8c45d88b3053e019c032806900d6007c2af8290803f22ec00f818300420aa40c2828911560a7c151859d11520a3414580a702f2228a154c2a3053e156c14642a3851a474498b88bb053e019403591b1236a1c0c95284870d0a2e14121429f828622ca14ac71311790a4638588bc851b1df44ac8cb10efa2552145c053009e3ee47d884c51e890a260c185370a5e229489788aa8487060c45088af1152229c44e824311550a1e032806b0bd618dc243426580b616a20dcc6bf04c9029e05385cb037107f62b081fc84f7152c24884c884cb0b3c8cb41e383c641da0c1c183112e004444a889b0e1e223a0c4c4fb022d060e44787151129046608c81890305076ea0e8aee82432b2456585e7158d026e120809a817702ec0ed80ce8193048426c921280e303248f5404180822b5c03880c992e605d48d6407180e22b5c020c04115a501c65698ad506961a945698973248a4834064931d147a2a3453c91b5153e01c452a4113822647fa12ec6790a85091e1f192d68477130c09d41ab87f217ca0d2c25d1d7104de0e581c90101043611d810c824f13ec0074121835643f2039c22700e5046e34c85370c65045e02791a281371ad404d40d587121afc92593e3058e0ccc316824681930dcc01192a4817747dc13280d48023452c4bb801112f1026e1db85b10db21244200884f0b8a4c243f7828b0bf100464bd801100de1c6c4b9401192f6178408b809b0022032408d8373249648cc32c8967134e0aa405d89e4823726e438d873b1379032608b862b0c8225ec008823f013616c436c80c913760d14417908f07fa4c744db41178236026c00890a10db22614952924b246614f432c89811316045c4c6806f026e263a08bc501263a262204dc6b7022e04844b390ad236a46cc33c853d248a264c4ca898d0bc24c744c481270136262a093c73b0e36263a090c11700220b141c0812115da265492282950d2e26bc4228a1b0f7a1eb4935882f05ba4582090c1f70c961adc08d85c3105e20dc3df87270f5e0c3a08dd0a11325045e35b85b100221b6411f811712ce192c0fb8381263a048431a81270236069430283ff07fa280c39c89e8834b1c9c3d787c7061d)) (q (ReplayFast.packedGroup 6 0x3df46a981c71e8a395406480151f7207a40248f9301e2089c14980cd2792009c36187568093096c0248faa8193002c00281a7000e0bbc7ce8d53038e3d141848faa812f002c00281a7000e0bbc7ce82f51f0a0b6c72a8f7d1aa6071c7a28151008e3e2418580971f7207a406480cf1f6a11242228fbd1f62131c09d92170ec1033e06783dd095a3eba067c21b01c200cc9ea40c9839e3d14185821b1efa03840a88047019e3ed406483d707ba3ec47d784d52041033e7a2830b1efa0fdc8cf8385050616741088fbd0e6a04fa04bcf451f120c2c10d8e551efa03840a88047006600540748fb501e6467c14182110e6a1c841e980cf233e00a404b8095021103a60e7821b07c603260bf8335050643e47c940159caa3df40708f4502a2011c0198433002a3ec4222844d1f6a3ef4064823a800f002c72a8f7d01c2069c0028d53038e3d1401980e90052009404b8095239204c47ce807d02de3ee408280f71f120c2c0838d53038e3d140a8804703f604247da85970bde001c25f83c91f6104260238d53070a15d40038fb108d60f2c25f85d30b8e4ca409e83df08423eba07bc0050016069c074802523923e74082813102de3ee403a807b00fa009c72a8f7d01c2354c0e38f4502a200cc084819301ee07ec1418299048a3e1412d80630aea165c1c28fb481ef009c72a80e1006610cc04e80f7040a3ed41828445022b00547d841098eae0a4c18280d3020f10cc07b80151f6a11147d84105842a086c10f8f891f0a0aec7c940e9801639547be80e1000a354c0e38f45006603a48e481311f3a01d40b780cf019a3ee40828215043e3e241498f92820b03dc7da844907423ef47d88581000d03de0a8804707c6165c00393291f62130c2268fbc81d3002c7be80e9253e3ed407b8fb90b2e16b402040f7801603a494f8fb5005a39547be80e1034e354c00281e909a212b47d783dd082a03dc7d882cd0f921fdc2cd851108da3e4c219913c81ef0fb49e540e9800a040c0058e551efa03846a981c71e8a054402380331f7a03a40b784ad1f5e161c02084fb0b56154c1338fb1041e0f5426392f881d33ef47be8fb90b0216a402040c987c61d7c3ac912b048e03a473440bfa02a012e2058f6506164122005c00500963a640c7800b1fa9021651981791475012e00280bf01924df408380f7099605b40258305061a0214114833c810b06447e2404b817e00140d380c901ee132c1c682ed03264724015937d020e0424023804b095e12c40da933b02aa045409a82190ebe4efc7ed818f1d39012e05f8005034e032407b84cb2392043c015937d020a012c1aa860f0c2e093c3768163251a0214028404ba392043c015937d024a02140a6804a824b4724087816d067a29cc1178179025229da07bc0bf000a03249be81070212069c193830902a607043b087b9027203dc1978215043e064c15d81910edd03de05f800501924df40838309034e1b3408281b5094e07a407b8145024a05363278050828b19e41f3800f0d7e29fa09cc0bf000a03249be8107021207043b087cb0f72054c18481a7022a086c19786cd020a06d40f480f70252049437a86bf0cfa0e2a094c1292572507c327835502ea1564306837f09d607ea092c04b023f206c02841058dc21b7436f804a819302fc0d3800505b60bd417784cb022a086c0648107038e1b7436f8104822b3f040c78e76820f39140c78f4a820b508402540e787f617ca064c1090612054c3aa81c0817f0014005c00b0042021c05f80c50036012e0258676803703bc503873b0036034c2cf91b4803703bc503857502d61cec8a5806f01a6033c8da8029004a16841e8813105b6006a062c3910726039a00dc42304a2009c32d9233229650a400d81892036413c7ae9055209a083c01980e3020e13142f740bf810e00840778a0702d6012c33b86dd0e76469406980cf236a42b432d82510b3e19e4342813d0966026405f855700ca0b8a043c0ef140e0b648d2941e8097026438786d0806b0634566402181de05aca108131004a0b5c92980cc801703bc0028a070c5a4df40e3921f030213eca1083331c2637343668098800b031c0778005006a0e441c792cd035e106c025800b02ca07340438305060e05149338021004a04540c0806f019a4f7414b855d06aa189437c8676810f031c00280ef006a0e44966838f035e106c025800b02ca07342ba821f018a04943668161065e1ec43db87bb0efe1f8c3d08811020a23442d086250806021c37c87fb0191041642c82ad09ee10cc14184bf1071032637c838a818b031c00280ef006a0e44966838f035e106c025800b02ca07342d1859f11a2189433486f915e2021e39d91b500de20e2025c21f006a031c084815306120eec0e082db0ec21e8c3dc87d30f960cbc3668125174e15d42d1859f11a2189407586690df20abc38e838b04ae1b8c59a40358a92239c0cd8e3a804339fc0ca8f0a80173b6c0ca8e44800b00d47758e55035a152400280c701de0e441c792cd035e106c010800b1f7e0fec0ea400b818e03bc72a8eeb000a00d40d6854907224b341c781af083600841e9807f010e3d140ac80e30066199436587b521e20a0c142804b1f12002c20b402182b2087c0718021018a3e140dd825b0f621edc39a87a103160abc7c4866502b5031611282311f123efc14286650d96) (ReplayFast.packedGroup 6 0x540158205235a046401b8aed172a036a01bc02f0eda00c67d488c308a9009e01481170a060e448d68015000600640e480fb072600dc01c804b0ef20fc4018873b00de452c00690f924ce42c40c3914b004e0464017876d1f52103c27f40318052045c02583f1072600e401b8503072246b400a80030032020c018801701b6416c92e905e809700a408b8503096900e601481170a06072407d8065096900de1c891ad006e47ec3498038806f0064a198029872246b400a8003003207241c982b9045a089c11a8029006e012c3498067069900a63f4937d0262043c1a7810d068e29fc028806f0051012e1c883930032000c00a91ad057208b41138235006e00e601c8050809346b40284039a202482c4394037821a00dc0379267068e29fc014c00f005100de01880372076417c3658a6c802b0e448d6801500a100de228858c802b00640e483930dba01bc35f8015044e00dc01c81d2802b1afc00a40398cf2085a01ac1110a91005e26b84fd19621c3c536835b17d50056037914b028e075a001c01707260e4400180150d5200640e480fb049a04dc11687e103a2140c07f91dd0c5900c6130827f0e120b9a017c0350e2a0262013caed009629fa003c677000e00d200bc01707260e440018015003201cc09691ad0d52479c39b84b304ba09c417d84f10d16045c2ef81d904da00bc02881e10e021854125401787260e448d685030b3e01349268016802b047486a4003872207241c98015009e140c001886321a9005e3818050800703ec0e4806507260054027850307e20fa41d891f505720e9c1c891ad003212a42d28003002e0462001c6a9007204dc13a82070006042c23340178b4a0e4c00c8391054e01cc90f8057002e017c0188347004e2f0c4288cb1178900c6576803100922024428866304c2128c0d98e9a80bf15d40258a7f037e1c3c38a8bc7174a2ee459d855b077e1764323852304e5015e1c9801907221a1c2ea80270092012c53f87151505012e404804b0cc6057c2f2404b828609a4366900d061a3d7a024caed0062202433184a30dd2067c5f58cab10522d72018cbc306c62e62013c34701b62f0c5de8ba30a6e139200ac0fb039201941c88393004e12b401881170fe213c409b82c9243e046400a8047868e00a606d8a80802b0e448d68015016e1c5401440318032177a013c39107260be406f8168803300cc0e480530a06009c00c82b3056a0e4407d83930dba1cec32d90ad01aa452c342924d010242cc31e8031018100ce0138050805309645234027872246b200cc391235a072407d801900ca029412e90ad00a1006615983910032043490480830037481c155870f0e1629b41b28b2a80330724029850307260e4406d82b3003249a4576801b0cc6009c2d091b500a1009e2038e928037101c74b401985660724029847f076210a425a9367287d005600a836306be2c9a00acb0d06d62f9a005c5cf033e22d2002c0052812022c813841100162d8413781a9274e4a0436e86df1aa637b46c68db9050610cc10c80190036005494f844d0ade167c705857501d60fac23680218ffa0ab200ac6e10dbe1b7400a8676803700640029027001609bc0d48db916c2363410c93a705061b7c36e8257036235cc3168d3102a2018c2ba853f0ade08e200cc0050352354c12f86e10dbe00d436e8677250200642ae870d0c51006600281a90dc2354c36f86dd229e19da00ac6f91c35002e0058005204e49b4a04863b03524e9c12f86df1aa637b46ee82b30b9a00d40cb8db906d2344c0ce921f05e234c41dd8dcc801700140058d530351002e002902724da002c0d4825f0d021b7c6ee8313033a00d2005c005204e502431d80ed03524e9c78792810c3a077415985cd02ca0a7411281cd0f3a0ec489940078e161b42002c00b000a001c00a8f8900363e4c077816b140e021c6a981c71e8a3eac010830d050a00640148025012a04c409b802724ca0a74971865b070600cc7da85a10b4611047de84e3028100ce3348f92804f027452540198016006c7c98005000e00547c48fab050a354c0e38f45061a00841098e5501c603bc0b58a0727ba033439d82e300923ed400c8131026e19a41c140199aa6071c7a2801902a63e741c786f300a100660878103005a011c0198d53004e015c1f183d71f7e3ee47d890610031012621985a3088a04547dc4027808e14ac3af81348037002c0028007002a3e24077816b140e354c0e38f45008e39540198391072603147d3825500960c6c0a98215003600949ee80cd00a60acc1e9847b0c264f540728fb4803708541c88fa70aea05ac09882db06561ecc3bb8b251f0a08b408b83d30a063ee4366880e802b03bc0b58d53038e00541c88293019a009c012875701fe04c200ac0ef02d6281c2ba8d53038e3d140238e5500663e4c07180151f6a017c7dc859f01ce22d47de8fbf07ca01240a98fab0036500202fc0331aa6071c7a280ef02d6281c7c980e3002a3ed42ba804702aa0f8c02485f30aae0fbc7d78fb1082a0e7c02f40499f6a3e4c7df81bd0442015c23982830866499200ac575008e16842d181ab1f7a3ee47df8155098615aa003c00b000a354c0e38f451caa3df40d3800705b60bd41778f851f3a025c00a80c90092064a064c29321f1005604b800b000a069c00382ef1f3a0bd47c2821b05b6))) (q (q (ReplayFast.packedGroup 6 0x7dc315823d0cd60ca480e828e80471afc8a582cf2492094c43380170195008638780110465006e25c8aa2802f493c03d820a802304640028011263a2a82008c81b00224c745434011802e4c743538a650022002c16190a12292181c9258a75065228d41da85e71545005e98e8aa880174c7408c8005154900060b88000800f3e6c3648f9e80030004003838f067a002c00b881b226a492c02840178046061c2ad80488017000419e92a5000e0e3c005818710ba0142005c001067a4a9408f4007809a01448a585ed009a005c00080f5071e02cc65280030036008400580070dba452c037802d035202c44108091005613bc29080430679001e0f5800706060a6c787829c800f03d41c780b300161a340034021871e005c6528001003603d40598003009a0094005868d005a0084003c1c3000e3e82010c003002e00041c78ca50036009407a80b3009a002c016841100d20f4c2ba82830042001e0038405283d00867d18f831f1e08640108510805b03d41c780b3194a1b7497781a9104200ae1c7868d00ae1b449528f8f1f5201142cf8fa4804b005c07a8ca5009a0e3c000801b00d202cc0019269281202c44608025011e0a84098802b24960402015c749172a070c0cc401b80d203d403583f1016200940988032802f0004015833c80030e3c000804d002e08040574017866e006c03b822f009a013c0318001071e000c059810d1182423400b400180360cdc1c78001235a013a000c38f003601dc001857700c60004059804b274e00b40cc91ad066e057c11b8229071e01448a59141006d00b61178055005a2304846805080030e3c00d8337046e08a403b8003009a00d48e4803925720094000804b00ae00bc06686650061006e11b920f071e000c00d80470d1a15dc0318059103621740c3405980b2061c0068050808f0e3c907822f00ee000c02382810f4a4ff495188c103ce426c2408050808f000c1c78229066e044c00d8a7f008e08bc7a78201087a096c5214059a2020142023d01f1eae0c34801401b8fd208dc907822f00ee0e3c00180590402011c40d920700364404031833080b3000c14087a527fa4a8c46081e7213609242408016809f08dc9078077071e000c02780b300960164005c00b09ad016602c84050a421a14a16805080b3015c01785ce80af057c3688fa0809f0cf411b838f064e000c10080af006a472401c8001009601448a5820305d21994831402b805601361c791ac805701341c7805124661afc8a5803523924df4087802b019501361c7911b066e000c02684a10a8e492c00b404d871e446c023404b800601dc907822905360b8c02586dd236a196c2b080ba809745240284047a35a043201cd0c3015100ce25a859f01a21c0c02884b50d4a016c25d80dc800b428420886a7000a06dc01992831f8e195c0a4859b00720102019c411000a06dc3538033008e016c020858700464612023c6a50dda181c24b84b5256a0fd41f880610aaa174420f85ad11d2030a019c005036e011c8d686a70c9e012c02d8039005a05b4265841126161e1413c86cb0242101c1b88032805b1a9435386db041200b41f8825c809706dc20880410b0e008c0c14047882200140db86a7218e4c6c03e8075008e0104246841e808f1a9c863931b082200140db91ad007216a45be855906e2061a01cc05b0b59001620886a7000a14cc29691ad06ae0dc401c8a3b14ce2a2c5638121014608fc8db878d04c500e6038805b0d4e193c30582f70095001601c8047009a028c00180050d4e013c02b80fd00c6147402f8ebf1f2619947df9305261617b47c281ab0b7a3e240e7805880c716840114057809e000c02b864f00bf206c04240579f2619a47da404f8006001435291ad0c9e1bb41b88085264a3eac75f87731f25013602384110d4e1fa435291ad06e2061c97691eb092a2c540ba40479036011c3538039013e10440c392ed0096079435291ad23d6479c2ce817480970ecc352807d07e6431c25b40478072028c7be864f010900e620886a70db600e40258e69008e013c0d492830ed23b147be821901123f52025c6a7067e49a40258ea3009a015c2cf8ea900be061c72a8179010a02645638a6706be1b3436486f680bf193c353833f24d2012c751804d00ae0bdc3f48517070d015e353833f24d2012c751804d00b61692026c0230b0601c431481871ca9012e93486a701fa01349079407140e07cc7478e3b009639da026c1c924d2168c75480031d0e01340228eae809b1a9c98283f9014e39dc0168e8f009638ea01cc4110d4e00e4027926900063a1c33286691d5e3a8c1fc930b0f2e168c24b802d8d4e04c401684990159012e02687970b46012a027ce691f8e1da43348fe2809b05c40b98e8f00973aa436682e114d9011e73480b51f8100e640d84110d4e2c345b58be503be1a948d686ed0c1a00e45ed82f709121254a0f8175162a04ac3f48fc08073142435181871caa49a47be40338a12028429681871caa23747c9402982de07ba004c0770011006600c8394804f1a141ed4019872e000e00180aa802b102c05f40038006036401940038006009c3f48391039204c4087834f00320054014802b040a4df408b8503235a0e4c01c8047002e020a01cd14b0392000c01381310052045c28187e90722043c1a7800d072603ec00c8025019a) (ReplayFast.packedGroup 5 0x4cc0fa8ae5157a2ac48c1841c803f14f43728ac915261b4c52c8ae515622af412085b10802007c3998a6b004e07b2006c01b0d7e1cec36e9281238a49940068029003b031c08c401b8e7601bc8a5800b002a0074576801b02322b24009852f004204cc106825324ea057c3688faa80432d5c5a4862f169900768e280d324ca0e6c1cc928d06da0bbc08c815f02f50056001800b002a1cec8a5806f003a29fc92592a50c7e14f42ad8a9314b2004c5648ae515622af400f80d514d5007e1ae86a10586026a00ec00b002a452c39d801b054e004c369830502be2a4c52c8ac915ca2ac4120803b08021b9c3c94015800a1c0c2ad914b00de008c53f80132162046400e838d06de1ca40a580150a5e2b2200ec0050e02185c8f69257069a006488890c3011a007a00bc06f02ce1afc8a580170079006e2ad93ec800b1afc00580050e76008435d8687247201740158aed14fe2b940098ab114860074321882f15921c8c08d801a805700ac0058a588057001439d86bb0d0e196c127925309d2156c015809323724a5403b825302ad00ae00284e90ab6094c127865b0d76048a012c041007e004a010c6bd00162af2002c0050a9d004e0028aee802300141bf400f800a0142006d19f24ca16b2002d31d00220464002821c8017004c01080250c4e01b401584bf001e00b452d802f1596156c95291e915022b9c39d81f700ba2acc882882f0e46002c8ec8a6d24420032005c021004a01b4009802f159601740058537097221c2017c013004a0084015802f156600c48a58ae68063152c20086270da603e440c92db023100be012806d0e760082016c0212296009403691b50ab6512432d802b0c4e004c5598acb15ce017429780b8805700940368021002601bc55f40258026002c57940218026002c02840138e1e1c540088af70042004c2af802a8027008438780110e2a009419f8013024e2a0c8f491b515d229748b3805d001a00ba015c7150e1e00445608021004a004c54182c50d621b6429e855b0ac22b3455a84910056452c574402b8c8a16c42f083b7068a200c41786c7109d004e01286d900421c3c0088715254a452c03780d50026156c5748ac1038a2ad456685b10d5a0d1434e82c309224a5a012c0210e1e004438a806f004a2a5c54192a52466156c01140258e2a1c3c008802100de1ac454b8ac10e76452c55a8ae90b620edc1a2882f106a205440280250a7a156c56686d7080209ec24893150d8e213c0bb82c128420712012c70f00221c54010806f001e2a5c39d8ab51582452c57483452216211c41b87270c8a035c8da85a90c0644049108a5d00060e3c52381db038a)) (q (ReplayFast.packedGroup 3 0x8ac00a40018006002400690ad24664ad4002811900220e6408b833b000100460b682ef067a00441149146800f002c576818702321b448df86cd000d000e004800d215a4ad43428679096600140018053056604bc0b680110031000e1f880030b59002639d800d246646d42cf865b215a00142ad86dd0a061414004928100a602f400980770452005617180ba80270e6499182ef030e0072004c5050a0600348da859f017a00240298820801b002c009800d002a006c952855b0d7e452c12982cf002e032a00ac00d003646a4952400d8e7601bc8a5800b0036492c95286bf0ab6003492480150c7e1b7400f8ac914b2) (q (ReplayFast.packedGroup 1 0x94007800300020034919865b22961cec03c807f118e2082000c003001200348569233236a00142ad865b22961cec36e80010736001c08b81cb27ea) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31490 : (runProg 6 (evenMask 217) (s31490,get4 s31490 0) p31490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h110 h114 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7555,(R u1 Z4 1)⟩,⟨Z954,(R (R Z4877 u78 78) u114 114),Z954,Z954⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),(R Z6638 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4026 u78 78) u114 114),Z7834,(R u68 Z174 68)⟩,⟨Z1128,(R (R (R Z4963 u15 15) u79 79) u124 124),Z1128,Z1128⟩,⟨Z2071,(R Z5838 u114 114),Z2071,Z2071⟩,⟨(R u121 Z2935 121),Z6818,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,Z4388,Z384,Z384⟩,⟨Z1339,(R Z5084 u120 120),Z1339,Z1339⟩,⟨Z2273,Z6118,Z2273,Z2273⟩,⟨(R (R Z3259 u95 95) u128 128),Z7080,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4751 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1564,(R Z5386 u120 120),Z1564,Z1564⟩,⟨Z2461,Z6362,Z2461,Z2461⟩,⟨Z3500,Z7305,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,Z7644,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4895 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z5697 u114 114),Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z243,(R (R Z4064 u15 15) u79 79),Z243,Z243⟩,⟨(R Z1179 u95 95),(R (R (R Z4996 u15 15) u79 79) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2126 121),(R (R Z5861 u114 114) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z6865 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z452,(R Z4530 u114 114),Z452,Z452⟩,⟨Z1391,(R Z5174 u120 120),Z1391,Z1391⟩,⟨(R Z2346 u110 110),Z6186,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3327,Z7126,Z3327,Z3327⟩⟩,⟨⟨Z663,(R (R Z4780 u78 78) u120 120),Z663,Z663⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6430,Z2489,Z2489⟩,⟨Z3548,(R Z7353 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R Z7693 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4916 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2007,(R Z5726 u114 114),Z2007,Z2007⟩,⟨(R u53 Z2807 53),Z6749,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R (R Z4120 u15 15) u79 79),Z304,Z304⟩,⟨(R u57 Z1239 57),(R (R Z5027 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,⟨(R u121 Z3039 121),Z6930,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z523,(R Z4676 u114 114),Z523,Z523⟩,⟨Z1450,Z5233,Z1450,Z1450⟩,⟨Z2403,Z6250,Z2403,Z2403⟩,⟨Z3382,(R Z7168 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4811 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1796,(R Z5505 u120 120),Z1796,Z1796⟩,⟨Z2634,(R Z6498 u95 95),Z2634,Z2634⟩,⟨Z3593,(R Z7407 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R Z7750 u110 110),(R u4 Z157 4)⟩,⟨Z1100,(R (R Z4937 u15 15) u79 79),Z1100,Z1100⟩,⟨Z2033,(R (R Z5804 u114 114) u124 124),Z2033,Z2033⟩,⟨Z2871,(R Z6784 u95 95),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z345 4),Z4252,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1302,Z1302⟩,⟨Z2236,Z6042,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7057,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4728 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨Z2435,Z6306,Z2435,Z2435⟩,⟨Z3428,(R Z7248 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z885,(R Z4851 u78 78),Z885,Z885⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6562,Z2671,Z2671⟩,⟨Z3645,Z7474,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,Z7582,(R u1 Z9 1)⟩,⟨Z967,(R Z4882 u78 78),Z967,Z967⟩,⟨(R u117 Z1911 117),(R Z5683 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),(R Z6658 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),(R Z7849 u110 110),(R u1 Z186 1)⟩,⟨Z1137,(R (R Z4968 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z2080 u120 120),(R Z5843 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2939 121),Z6827,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨(R u64 Z3265 64),(R Z7098 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4756 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5403 u114 114),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2465,Z6382,Z2465,Z2465⟩,⟨Z3506,(R Z7328 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7648 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u110 110),(R Z5704 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2756 53),(R Z6727 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R (R Z4088 u15 15) u79 79),Z251,Z251⟩,⟨Z1186,(R (R Z5001 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u106 Z2171 106),(R Z5865 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6874 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4604,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1398,(R Z5189 u120 120),Z1398,Z1398⟩,⟨Z2352,Z6206,Z2352,Z2352⟩,⟨Z3341,(R Z7133 u110 110),Z3341,Z3341⟩⟩,⟨⟨Z667,(R (R Z4793 u78 78) u114 114),Z667,Z667⟩,⟨Z1724,(R Z5478 u124 124),Z1724,Z1724⟩,⟨(R (R Z2503 u110 110) u128 128),Z6450,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3568,Z7360,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R (R Z7701 u95 95) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4920 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2012,Z5730,Z2012,Z2012⟩,⟨(R u53 Z2818 53),Z6767,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,Z4158,Z317,Z317⟩,⟨(R u121 Z1268 121),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5990,Z2210,Z2210⟩,⟨(R u64 Z3069 64),(R Z6967 u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z543,(R Z4690 u114 114),Z543,Z543⟩,⟨Z1473,(R Z5264 u120 120),Z1473,Z1473⟩,⟨Z2409,Z6262,Z2409,Z2409⟩,⟨Z3388,Z7191,Z3388,Z3388⟩⟩,⟨⟨(R u96 Z803 96),(R Z4824 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1813,Z5521,Z1813,Z1813⟩,⟨Z2647,Z6514,Z2647,Z2647⟩,⟨Z3606,Z7428,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3898 u15 15) u79 79),Z7766,(R u68 Z162 68)⟩,⟨Z1110,(R (R Z4945 u15 15) u79 79),Z1110,Z1110⟩,⟨Z2044,(R Z5814 u124 124),Z2044,Z2044⟩,⟨(R u64 Z2879 64),(R Z6789 u110 110),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4290 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1313,(R (R Z5049 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨(R u64 Z3174 64),Z7063,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨Z2444,Z6318,Z2444,Z2444⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨Z901,(R (R Z4855 u78 78) u120 120),Z901,Z901⟩,⟨(R u68 Z1848 68),(R Z5583 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R Z6582 u95 95),Z2681,Z2681⟩,⟨Z3671,(R Z7479 u110 110),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R Z7593 u110 110),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4886 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z5687 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z6674 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4038 u78 78) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z4974 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z5849 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z6839 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5113,Z1375,Z1375⟩,⟨Z2319,(R Z6154 u110 110),Z2319,Z2319⟩,⟨(R u64 Z3270 64),Z7112,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z655,(R Z4763 u78 78),Z655,Z655⟩,⟨(R u96 Z1646 96),(R Z5409 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2469,Z6394,Z2469,Z2469⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7671,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z4906 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),Z5718,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2760 53),Z6737,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4106 u15 15) u79 79) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1209,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1209,Z1209⟩,⟨(R u106 Z2182 106),(R (R Z5870 u120 120) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3003 57),Z6888,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4634 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),Z5194,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2362,(R Z6220 u110 110),Z2362,Z2362⟩,⟨Z3355,(R Z7148 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z671,(R Z4797 u78 78),Z671,Z671⟩,⟨(R u106 Z1749 106),Z5492,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6466,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3581,(R Z7379 u110 110),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,Z7720,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4928 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2024,(R Z5749 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2822 53),Z6773,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,Z4186,Z330,Z330⟩,⟨(R u121 Z1276 121),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z6006,Z2221,Z2221⟩,⟨Z3076,Z6999,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z551 4),Z4708,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u95 95),(R Z5294 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2418,(R Z6278 u110 110),Z2418,Z2418⟩,⟨Z3415,Z7217,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R Z4842 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5531,Z1817,Z1817⟩,⟨Z2660,Z6526,Z2660,Z2660⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3958 u120 120),(R Z7789 u95 95),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z4951 u15 15) u79 79),Z1118,Z1118⟩,⟨Z2054,Z5822,Z2054,Z2054⟩,⟨(R u57 Z2926 57),Z6796,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4302 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1328,Z1328⟩,⟨(R Z2264 u42 42),Z6082,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7070,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1530 96),Z5352,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2451 u79 79),(R Z6334 u110 110),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3472,Z7295,Z3472,Z3472⟩⟩,⟨⟨(R Z915 u114 114),(R Z4868 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1857 68),Z5654,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6594 u95 95),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3683,Z7491,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7633,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,Z5692,Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z6690 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4046 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R (R Z4978 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5856 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z6852 u95 95) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R Z5161 u120 120),Z1387,Z1387⟩,⟨Z2336,Z6170,Z2336,Z2336⟩,⟨(R u64 Z3278 64),(R Z7119 u95 95),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z659,(R Z4767 u78 78),Z659,Z659⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5428 u124 124),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u64 Z2473 64),(R Z6414 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3543,(R Z7344 u95 95),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,Z7685,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R Z4912 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1986,(R Z5722 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2788 117),Z6743,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,(R (R Z4114 u15 15) u79 79),Z281,Z281⟩,⟨(R u96 Z1219 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2186 106),Z5958,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3015 57),Z6914,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,Z4656,Z517,Z517⟩,⟨(R u96 Z1426 96),(R Z5219 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2370 u42 42),Z6236,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3373,Z7161,Z3373,Z3373⟩⟩,⟨⟨Z771,(R Z4802 u78 78),Z771,Z771⟩,⟨Z1787,(R Z5497 u114 114),Z1787,Z1787⟩,⟨Z2576,(R Z6480 u110 110),Z2576,Z2576⟩,⟨Z3586,(R Z7388 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7728 u110 110),(R u4 Z153 4)⟩,⟨Z1087,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1087,Z1087⟩,⟨Z2028,(R Z5793 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2846 117),Z6777,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4236,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1282,(R (R Z5041 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4720 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,Z5305,Z1505,Z1505⟩,⟨Z2429,Z6286,Z2429,Z2429⟩,⟨Z3422,Z7238,Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R Z4846 u78 78) u124 124),Z859,Z859⟩,⟨(R u4 Z1827 4),Z5557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6550,Z2666,Z2666⟩,⟨Z3639,Z7462,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3984 u78 78),Z7821,(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4959 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2060,(R Z5826 u114 114),Z2060,Z2060⟩,⟨(R u121 Z2930 121),Z6803,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4350,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z5066,Z1335,Z1335⟩,⟨(R Z2268 u42 42),Z6102,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3221 64),Z7076,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z609,(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),Z609,Z609⟩,⟨(R u96 Z1539 96),Z5366,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2456,Z6342,Z2456,Z2456⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩,⟨⟨Z938,(R (R Z4873 u78 78) u124 124),Z938,Z938⟩,⟨(R u68 Z1863 68),(R Z5659 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z6618,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,(R Z7522 u95 95),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,Z7568,(R u1 Z5 1)⟩,⟨Z961,(R (R Z4879 u78 78) u120 120),Z961,Z961⟩,⟨(R u117 Z1900 117),(R Z5676 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6642,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,(R (R Z4027 u78 78) u114 114),(R Z7838 u110 110),Z175⟩,⟨Z1129,(R (R Z4964 u15 15) u79 79),Z1129,Z1129⟩,⟨(R Z2077 u120 120),(R (R Z5839 u114 114) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2936 121),Z6819,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4390,Z387,Z387⟩,⟨Z1340,Z5086,Z1340,Z1340⟩,⟨(R u106 Z2279 106),Z6122,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7085,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4752 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,(R Z5393 u120 120),Z1566,Z1566⟩,⟨(R u64 Z2462 64),(R Z6366 u95 95),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3501,Z7310,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7645,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z5698 u120 120),Z1963,Z1963⟩,⟨Z2753,Z6718,Z2753,Z2753⟩⟩,⟨⟨Z248,(R (R Z4068 u15 15) u79 79),Z248,Z248⟩,⟨(R Z1180 u95 95),(R (R (R Z4998 u15 15) u79 79) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2128 121),(R Z5862 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z6870 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,Z4592,Z461,Z461⟩,⟨(R Z1392 u95 95),Z5177,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨Z3331,(R Z7128 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z664,(R Z4782 u78 78),Z664,Z664⟩,⟨(R u65 Z1692 65),(R Z5451 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z6434 u110 110),Z2498,Z2498⟩,⟨Z3550,Z7356,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3809,Z7695,Z88⟩,⟨(R u53 Z1043 53),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2008,Z5727,Z2008,Z2008⟩,⟨(R u53 Z2808 53),Z6754,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4122,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5028 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R u121 Z3040 121),Z6940,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z535,(R (R Z4678 u114 114) u120 120),Z535,Z535⟩,⟨Z1469,(R Z5254 u120 120),Z1469,Z1469⟩,⟨Z2404,Z6254,Z2404,Z2404⟩,⟨Z3384,Z7173,Z3384,Z3384⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4820 u78 78) u114 114),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1797,(R Z5506 u124 124),Z1797,Z1797⟩,⟨Z2635,Z6502,Z2635,Z2635⟩,⟨Z3594,Z7412,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,Z7757,(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4938 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2036,(R Z5805 u114 114),Z2036,Z2036⟩,⟨(R u64 Z2876 64),Z6785,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4254,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1305,Z1305⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1510,Z5313,Z1510,Z1510⟩,⟨Z2438,Z6310,Z2438,Z2438⟩,⟨Z3430,(R Z7259 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z888,(R Z4852 u78 78),Z888,Z888⟩,⟨(R u4 Z1836 4),(R Z5572 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2673,(R Z6570 u95 95),Z2673,Z2673⟩,⟨Z3647,(R Z7475 u110 110),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R Z7584 u110 110),(R u1 Z11 1)⟩,⟨Z968,(R (R Z4883 u78 78) u114 114),Z968,Z968⟩,⟨(R u117 Z1913 117),(R Z5684 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),(R Z6660 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4034 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4971 u15 15) u79 79),Z1146,Z1146⟩,⟨(R Z2081 u120 120),Z5846,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2940 121),Z6829,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4482,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨Z2299,Z6142,Z2299,Z2299⟩,⟨(R u64 Z3266 64),(R Z7103 u110 110),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4757 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5404 u114 114) u120 120),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u64 Z2466 64),(R Z6386 u110 110),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3527,Z7330,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7649,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,(R Z5705 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2757 53),Z6732,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z253,(R (R Z4092 u15 15) u79 79),Z253,Z253⟩,⟨(R Z1203 u32 32),(R (R Z5003 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2176 106),(R Z5866 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z6876,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4606 u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1415 u32 32),(R Z5190 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,Z6210,Z2356,Z2356⟩,⟨Z3351,Z7135,Z3351,Z3351⟩⟩,⟨⟨Z668,(R Z4794 u78 78),Z668,Z668⟩,⟨(R Z1734 u42 42),Z5486,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6454,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3575,(R (R Z7366 u95 95) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3831,(R Z7703 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4922 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2013,(R Z5732 u114 114),Z2013,Z2013⟩,⟨(R u53 Z2819 53),Z6768,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z323,(R Z4166 u114 114),Z323,Z323⟩,⟨(R u121 Z1270 121),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z5994 u95 95),Z2215,Z2215⟩,⟨(R u64 Z3070 64),Z6972,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4692 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1479,Z5266,Z1479,Z1479⟩,⟨Z2412,Z6266,Z2412,Z2412⟩,⟨Z3390,(R Z7198 u110 110),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z804 96),(R Z4825 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1814,Z5525,Z1814,Z1814⟩,⟨Z2648,(R Z6518 u110 110),Z2648,Z2648⟩,⟨Z3611,(R Z7430 u110 110),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3930,(R (R Z7778 u95 95) u110 110),(R u68 Z163 68)⟩,⟨Z1113,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1113,Z1113⟩,⟨Z2051,(R Z5817 u114 114),Z2051,Z2051⟩,⟨Z2882,Z6790,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z353 4),Z4294,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R (R Z5050 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨Z3183,(R Z7064 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1520,(R Z5336 u120 120),Z1520,Z1520⟩,⟨Z2448,Z6322,Z2448,Z2448⟩,⟨Z3469,Z7280,Z3469,Z3469⟩⟩,⟨⟨Z911,(R (R Z4856 u78 78) u124 124),Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z5584 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R (R Z6586 u95 95) u110 110),Z2690,Z2690⟩,⟨Z3677,(R Z7483 u110 110),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7599 u95 95),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4887 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z5688,Z1935,Z1935⟩,⟨(R u117 Z2743 117),(R Z6676 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4039 u78 78) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5852,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),Z6842,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4498 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨Z2320,(R Z6156 u110 110),Z2320,Z2320⟩,⟨(R u64 Z3272 64),(R Z7114 u110 110),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z656,(R (R Z4764 u78 78) u120 120),Z656,Z656⟩,⟨(R u96 Z1649 96),(R (R Z5412 u120 120) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2470 64),Z6402,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3538,(R Z7339 u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R Z7674 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4907 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z5719 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2762 53),Z6738,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z277,(R (R (R Z4108 u15 15) u79 79) u120 120),Z277,Z277⟩,⟨(R u96 Z1210 96),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5871 u120 120),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3011 57),(R Z6892 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R Z4638 u124 124),Z493,Z493⟩,⟨(R u96 Z1421 96),(R Z5204 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2363,Z6222,Z2363,Z2363⟩,⟨Z3357,(R Z7154 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z672,(R Z4798 u78 78),Z672,Z672⟩,⟨(R Z1761 u114 114),Z5493,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6470,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3582,Z7381,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,Z7721,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4929 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2025,(R Z5750 u124 124),Z2025,Z2025⟩,⟨(R u117 Z2843 117),Z6774,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4206,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1277 121),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7005 u95 95) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4714 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,Z5297,Z1498,Z1498⟩,⟨(R Z2423 u15 15),(R Z6280 u110 110),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3417,Z7221,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4843 u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨Z2661,Z6538,Z2661,Z2661⟩,⟨Z3633,(R Z7449 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3975 u15 15) u78 78) u79 79),(R (R Z7792 u95 95) u110 110),(R u68 Z167 68)⟩,⟨Z1119,(R (R Z4952 u15 15) u79 79),Z1119,Z1119⟩,⟨Z2055,(R Z5823 u114 114),Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z6798,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1329,Z1329⟩,⟨(R Z2265 u42 42),(R Z6086 u110 110),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7071,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1531,Z5356,Z1531,Z1531⟩,⟨(R Z2453 u79 79),(R Z6336 u110 110),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3475,Z7296,Z3475,Z3475⟩⟩,⟨⟨(R Z916 u114 114),(R Z4869 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1859 68),Z5655,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6602,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3684,Z7502,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7639 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z5693 u114 114),Z1945,Z1945⟩,⟨(R u117 Z2748 117),(R Z6692 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4048 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1176 u95 95),(R (R Z4991 u15 15) u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2121 121),(R (R Z5858 u114 114) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),(R Z6854 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4520,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u95 95),Z5164,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2342 u110 110),Z6174,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u64 Z3281 64),Z7122,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z660,(R Z4773 u78 78),Z660,Z660⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5429,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u64 Z2474 64),Z6418,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3545,Z7348,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R Z7688 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4913 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1995,Z5723,Z1995,Z1995⟩,⟨(R u117 Z2789 117),(R Z6744 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z291,(R (R Z4116 u15 15) u79 79),Z291,Z291⟩,⟨(R u96 Z1222 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5962,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z3036 121),Z6919,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4658 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1431 96),Z5220,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2374 u42 42),Z6238,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3375,(R Z7163 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z773,(R Z4804 u78 78),Z773,Z773⟩,⟨Z1788,(R Z5498 u114 114),Z1788,Z1788⟩,⟨Z2582,Z6482,Z2582,Z2582⟩,⟨Z3587,Z7390,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R Z7735 u95 95),(R u4 Z154 4)⟩,⟨Z1088,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1088,Z1088⟩,⟨Z2029,Z5794,Z2029,Z2029⟩,⟨(R u117 Z2847 117),Z6781,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4238 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1288,Z1288⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7049 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4722 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z5309 u120 120),Z1506,Z1506⟩,⟨Z2430,Z6294,Z2430,Z2430⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨Z864,(R Z4847 u78 78),Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5562 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R Z6554 u110 110),Z2667,Z2667⟩,⟨Z3641,(R Z7464 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3986 u78 78),(R Z7823 u110 110),(R u68 Z171 68)⟩,⟨Z1125,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1125,Z1125⟩,⟨Z2061,(R Z5834 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2932 121),Z6808,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4352,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5069 u120 120),Z1336,Z1336⟩,⟨(R u106 Z2269 106),Z6106,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3237,Z7077,Z3237,Z3237⟩⟩,⟨⟨Z619,(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),Z619,Z619⟩,⟨(R u96 Z1541 96),Z5368,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u64 Z2457 64),Z6350,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3493,Z7302,Z3493,Z3493⟩⟩,⟨⟨Z940,(R Z4874 u78 78),Z940,Z940⟩,⟨(R u68 Z1864 68),(R Z5660 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),Z6622,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3692,Z7525,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7574 u110 110),(R u1 Z7 1)⟩,⟨Z964,(R (R Z4880 u78 78) u124 124),Z964,Z964⟩,⟨(R u117 Z1905 117),Z5680,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6646,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4028 u78 78) u114 114),Z7840,(R u1 Z176 1)⟩,⟨Z1134,(R (R Z4965 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2078,(R (R Z5840 u114 114) u124 124),Z2078,Z2078⟩,⟨(R u121 Z2937 121),Z6823,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5087,Z1341,Z1341⟩,⟨(R u106 Z2281 106),Z6126,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7086 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4753 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1568,(R Z5399 u120 120),Z1568,Z1568⟩,⟨Z2463,Z6374,Z2463,Z2463⟩,⟨Z3503,(R Z7316 u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7646,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4899 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z5699 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R Z6722 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z249,(R (R Z4076 u15 15) u79 79),Z249,Z249⟩,⟨(R Z1181 u95 95),(R (R (R Z4999 u15 15) u79 79) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2164 106),(R (R Z5863 u120 120) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6871,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4596,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1393 u95 95),Z5186,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,Z6194,Z2350,Z2350⟩,⟨Z3337,Z7131,Z3337,Z3337⟩⟩,⟨⟨Z665,(R Z4785 u78 78),Z665,Z665⟩,⟨(R u65 Z1700 65),Z5452,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6438,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3563,Z7357,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R Z7699 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,(R Z5728 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R Z6760 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4134,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5029 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨(R u121 Z3041 121),(R Z6942 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4681 u114 114) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1470,Z5260,Z1470,Z1470⟩,⟨Z2406,Z6256,Z2406,Z2406⟩,⟨Z3385,(R Z7184 u110 110),Z3385,Z3385⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4822 u78 78) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1802,(R Z5507 u124 124),Z1802,Z1802⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3595,(R Z7419 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,Z7761,(R u68 Z160 68)⟩,⟨Z1103,(R (R Z4940 u15 15) u79 79),Z1103,Z1103⟩,⟨Z2038,(R Z5808 u124 124),Z2038,Z2038⟩,⟨(R u64 Z2877 64),Z6787,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4272,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1310,Z1310⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u64 Z3172 64),(R Z7059 u95 95),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4732,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1517,(R Z5324 u124 124),Z1517,Z1517⟩,⟨Z2439,Z6312,Z2439,Z2439⟩,⟨Z3443,(R (R Z7261 u95 95) u110 110),Z3443,Z3443⟩⟩,⟨⟨Z890,(R (R Z4853 u78 78) u114 114),Z890,Z890⟩,⟨(R u4 Z1837 4),(R (R Z5573 u114 114) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,(R Z6574 u95 95),Z2675,Z2675⟩,⟨Z3649,Z7476,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7586,(R u1 Z12 1)⟩,⟨Z969,(R Z4884 u78 78),Z969,Z969⟩,⟨(R u117 Z1914 117),Z5685,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6662,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4035 u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z4972 u15 15) u79 79),Z1151,Z1151⟩,⟨(R Z2082 u120 120),(R (R Z5847 u120 120) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2941 121),(R Z6830 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4490 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5111 u120 120),Z1358,Z1358⟩,⟨Z2302,Z6146,Z2302,Z2302⟩,⟨(R u64 Z3267 64),Z7107,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z653,(R Z4759 u78 78),Z653,Z653⟩,⟨(R u96 Z1643 96),(R (R Z5405 u114 114) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2467,(R Z6388 u110 110),Z2467,Z2467⟩,⟨Z3530,Z7332,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7650,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4903 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R Z5706 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2758 53),Z6733,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z254,(R (R Z4096 u15 15) u79 79),Z254,Z254⟩,⟨(R Z1207 u32 32),(R (R Z5004 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),(R Z5867 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),(R Z6878 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4612 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1418,(R Z5191 u124 124),Z1418,Z1418⟩,⟨Z2357,Z6214,Z2357,Z2357⟩,⟨Z3352,(R (R Z7141 u95 95) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z669,(R (R Z4795 u78 78) u120 120),Z669,Z669⟩,⟨(R Z1736 u42 42),(R Z5488 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6456,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3577,(R Z7368 u95 95),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,(R Z7714 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4923 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨(R u53 Z2820 53),Z6769,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4174 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5034 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z5998,Z2216,Z2216⟩,⟨(R u64 Z3071 64),(R Z6978 u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z546,(R Z4697 u124 124),Z546,Z546⟩,⟨(R Z1495 u95 95),(R Z5281 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2413,Z6270,Z2413,Z2413⟩,⟨Z3412,Z7200,Z3412,Z3412⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4838 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1815,(R Z5528 u120 120),Z1815,Z1815⟩,⟨Z2649,(R Z6520 u110 110),Z2649,Z2649⟩,⟨Z3613,Z7432,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3950 u114 114),(R (R Z7783 u95 95) u110 110),(R u68 Z164 68)⟩,⟨Z1114,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1114,Z1114⟩,⟨Z2052,(R Z5819 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2916 57),Z6791,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4296,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1320,Z1320⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R (R Z3205 u110 110) u128 128),Z7065,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),Z5338,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2449 u79 79),Z6326,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3470,Z7285,Z3470,Z3470⟩⟩,⟨⟨(R Z913 u114 114),(R Z4857 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1853 68),(R Z5585 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z6588 u95 95) u110 110),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3679,(R Z7484 u110 110),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R (R Z7601 u95 95) u110 110),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4888 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z5689 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6678,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4040 u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5854 u114 114) u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6844 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4502 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5134 u120 120),Z1377,Z1377⟩,⟨Z2321,Z6158,Z2321,Z2321⟩,⟨(R u64 Z3275 64),Z7116,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z657,(R (R Z4765 u78 78) u124 124),Z657,Z657⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5413 u120 120),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6406,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3539,Z7341,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3791,Z7675,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4909 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,Z5720,Z1982,Z1982⟩,⟨(R u53 Z2763 53),(R Z6739 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z5010 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5872 u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z3013 57),(R Z6897 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4646,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1422,Z5206,Z1422,Z1422⟩,⟨Z2364,Z6226,Z2364,Z2364⟩,⟨Z3359,(R Z7159 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z676,(R Z4799 u78 78),Z676,Z676⟩,⟨Z1765,(R Z5494 u114 114),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3583,(R Z7384 u110 110),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R Z7723 u110 110),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R Z4930 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,Z5789,Z2026,Z2026⟩,⟨(R u117 Z2844 117),(R Z6775 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4222,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z6014 u110 110),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7028,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4716 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u95 95),(R (R Z5299 u114 114) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2425 u15 15),Z6282,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3418,(R Z7223 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R Z4844 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5538 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6542,Z2663,Z2663⟩,⟨Z3635,(R (R Z7457 u95 95) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3978 u78 78),Z7818,(R u68 Z168 68)⟩,⟨Z1121,(R (R Z4954 u15 15) u79 79),Z1121,Z1121⟩,⟨Z2056,(R (R Z5824 u114 114) u120 120),Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z6800,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4336,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1331,Z1331⟩,⟨(R Z2266 u42 42),Z6090,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z7072,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R Z5359 u120 120),Z1533,Z1533⟩,⟨Z2454,Z6338,Z2454,Z2454⟩,⟨Z3488,Z7297,Z3488,Z3488⟩⟩,⟨⟨Z917,(R Z4871 u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),Z5656,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6606,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3689,(R Z7513 u95 95),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7640,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4892 u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,(R (R Z5694 u114 114) u120 120),Z1948,Z1948⟩,⟨(R u117 Z2750 117),(R Z6694 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R (R Z4056 u15 15) u79 79),Z225,Z225⟩,⟨(R Z1177 u95 95),(R (R Z4994 u15 15) u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),(R (R Z5859 u114 114) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z6859 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨(R Z1389 u95 95),(R Z5168 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2344 u110 110),Z6178,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7123,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨Z661,(R (R Z4778 u78 78) u114 114),Z661,Z661⟩,⟨(R (R u96 Z1658 96) u128 128),Z5430,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2485,Z6422,Z2485,Z2485⟩,⟨Z3546,(R Z7349 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,Z7691,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4914 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,Z5724,Z1998,Z1998⟩,⟨(R (R Z2805 u114 114) u120 120),Z6745,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4118 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1231 u120 120),(R (R (R Z5025 u15 15) u79 79) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5966,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z3037 121),(R Z6923 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4660 u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1444 u124 124),Z5221,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨Z3376,Z7165,Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4806 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1789,(R Z5500 u124 124),Z1789,Z1789⟩,⟨Z2613,Z6486,Z2613,Z2613⟩,⟨Z3589,(R Z7392 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R (R Z7737 u95 95) u110 110),(R u4 Z155 4)⟩,⟨Z1093,(R (R Z4935 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨(R u117 Z2848 117),Z6782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4242 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R (R (R Z5043 u15 15) u79 79) u114 114) u120 120),Z1299,Z1299⟩,⟨Z2233,Z6034,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7053,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4724 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z5310 u124 124),Z1507,Z1507⟩,⟨Z2432,Z6298,Z2432,Z2432⟩,⟨Z3425,(R Z7244 u110 110),Z3425,Z3425⟩⟩,⟨⟨Z879,(R Z4848 u78 78),Z879,Z879⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z6556 u110 110),Z2668,Z2668⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4004 u78 78),Z7824,(R u68 Z172 68)⟩,⟨Z1126,(R (R Z4961 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2065,(R Z5835 u124 124),Z2065,Z2065⟩,⟨(R u121 Z2933 121),(R Z6809 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4358 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z6110,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3254,(R Z7078 u110 110),Z3254,Z3254⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1544,(R Z5369 u120 120),Z1544,Z1544⟩,⟨Z2458,Z6354,Z2458,Z2458⟩,⟨Z3495,(R Z7303 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z941,(R Z4875 u78 78),Z941,Z941⟩,⟨(R u53 Z1874 53),Z5661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6630,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3694,Z7526,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,Z7578,(R u1 Z8 1)⟩,⟨Z966,(R Z4881 u78 78),Z966,Z966⟩,⟨(R u117 Z1909 117),(R Z5681 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6654,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4031 u78 78),(R Z7844 u110 110),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z4967 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z2079 u120 120),(R Z5841 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2938 121),(R Z6825 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4410 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z5088,Z1346,Z1346⟩,⟨(R Z2293 u124 124),Z6130,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3263 u95 95),Z7089,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4754 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1571,Z5402,Z1571,Z1571⟩,⟨(R u64 Z2464 64),Z6378,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3505,(R Z7323 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7647,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u110 110),(R Z5703 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2755 53),Z6725,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z250,(R (R Z4080 u15 15) u79 79),Z250,Z250⟩,⟨Z1182,(R (R Z5000 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u106 Z2166 106),(R Z5864 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2979 121),Z6872,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4600 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,(R Z5188 u120 120),Z1394,Z1394⟩,⟨Z2351,Z6202,Z2351,Z2351⟩,⟨Z3339,Z7132,Z3339,Z3339⟩⟩,⟨⟨Z666,(R Z4788 u78 78),Z666,Z666⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R Z2502 u110 110),Z6442,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3566,(R Z7358 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R Z7700 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4919 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2011,(R Z5729 u124 124),Z2011,Z2011⟩,⟨(R u53 Z2810 53),Z6764,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z310,Z4142,Z310,Z310⟩,⟨(R u121 Z1265 121),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u64 Z3064 64),Z6944,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4682 u114 114) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1472,Z5263,Z1472,Z1472⟩,⟨Z2407,(R Z6258 u95 95),Z2407,Z2407⟩,⟨Z3386,Z7186,Z3386,Z3386⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4823 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1808,Z5508,Z1808,Z1808⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3596,Z7424,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3891,(R Z7764 u110 110),(R u68 Z161 68)⟩,⟨Z1108,(R (R Z4944 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2040,(R (R Z5811 u120 120) u124 124),Z2040,Z2040⟩,⟨Z2878,Z6788,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),Z4282,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1311,Z1311⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u64 Z3173 64),Z7062,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5326,Z1518,Z1518⟩,⟨Z2441,(R Z6314 u95 95),Z2441,Z2441⟩,⟨Z3451,(R Z7274 u110 110),Z3451,Z3451⟩⟩,⟨⟨Z895,(R Z4854 u78 78),Z895,Z895⟩,⟨(R u4 Z1838 4),(R Z5582 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z6578 u95 95),Z2677,Z2677⟩,⟨Z3651,Z7477,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R Z7588 u95 95),(R u1 Z13 1)⟩,⟨Z970,(R (R Z4885 u78 78) u120 120),Z970,Z970⟩,⟨(R u117 Z1917 117),Z5686,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6666,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4036 u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1152,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1152,Z1152⟩,⟨Z2083,(R Z5848 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z6835 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4492 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R Z5112 u124 124),Z1363,Z1363⟩,⟨Z2316,Z6150,Z2316,Z2316⟩,⟨(R u64 Z3269 64),Z7108,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z654,(R Z4761 u78 78),Z654,Z654⟩,⟨(R u96 Z1644 96),(R Z5408 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2468 64),Z6390,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3531,Z7333,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R (R Z7656 u95 95) u110 110),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4905 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),Z5717,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2759 53),Z6736,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4104 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5005 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2178 106),Z5868,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3002 57),(R Z6879 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4626 u114 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1419 u32 32),Z5192,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2358,(R Z6218 u110 110),Z2358,Z2358⟩,⟨Z3353,(R Z7143 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z670,(R (R Z4796 u78 78) u124 124),Z670,Z670⟩,⟨(R Z1738 u42 42),(R Z5490 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6458 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3579,(R Z7373 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R Z7719 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4926 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2023,(R (R Z5739 u114 114) u120 120),Z2023,Z2023⟩,⟨(R u53 Z2821 53),(R Z6770 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4178 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z5035 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨Z3072,Z6980,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z548 4),Z4704,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u95 95),Z5283,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2415,Z6274,Z2415,Z2415⟩,⟨Z3413,Z7205,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4841 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R Z5529 u124 124),Z1816,Z1816⟩,⟨Z2659,Z6522,Z2659,Z2659⟩,⟨Z3620,(R Z7440 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3954,(R Z7785 u95 95),(R u68 Z165 68)⟩,⟨Z1116,(R (R Z4950 u15 15) u79 79),Z1116,Z1116⟩,⟨Z2053,Z5821,Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z6794,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4298 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1326,Z1326⟩,⟨(R Z2263 u42 42),Z6078,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3206 u128 128),Z7066,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1528 96),Z5339,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2450 u79 79),Z6330,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3471,(R Z7288 u110 110),Z3471,Z3471⟩⟩,⟨⟨(R Z914 u114 114),(R Z4858 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1854 68),Z5586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6590 u95 95),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3682,Z7486,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,Z7625,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R Z4889 u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4044 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,(R (R Z4977 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5855 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),(R Z4504 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5144 u120 120),Z1381,Z1381⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨(R u64 Z3276 64),Z7118,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z658,(R Z4766 u78 78),Z658,Z658⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5417,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2472,Z6410,Z2472,Z2472⟩,⟨Z3540,Z7343,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,(R Z7683 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4910 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5721 u120 120),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6742,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4112 u15 15) u79 79) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z5011 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5954,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z3014 57),Z6910,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4652 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1425 96),Z5207,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2368,Z6234,Z2368,Z2368⟩,⟨Z3372,Z7160,Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4801 u78 78),Z758,Z758⟩,⟨Z1782,(R (R Z5496 u114 114) u124 124),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6478 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3585,Z7386,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,Z7725,(R u4 Z152 4)⟩,⟨Z1076,(R (R Z4932 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2027,(R Z5792 u120 120),Z2027,Z2027⟩,⟨(R u117 Z2845 117),Z6776,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R Z4230 u114 114),Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5040 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7038,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4718 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,(R Z5303 u120 120),Z1500,Z1500⟩,⟨Z2428,Z6284,Z2428,Z2428⟩,⟨Z3420,Z7228,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4845 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z5540,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6546,Z2665,Z2665⟩,⟨Z3637,(R Z7459 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3982 u78 78),Z7820,(R u68 Z169 68)⟩,⟨Z1123,(R (R Z4958 u15 15) u79 79),Z1123,Z1123⟩,⟨Z2058,(R (R Z5825 u114 114) u124 124),Z2058,Z2058⟩,⟨(R u57 Z2929 57),(R Z6802 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R (R Z5056 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2267,Z6094,Z2267,Z2267⟩,⟨(R u64 Z3219 64),(R Z7073 u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z599,(R (R (R Z4746 u15 15) u78 78) u79 79),Z599,Z599⟩,⟨(R u96 Z1537 96),Z5362,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2455,Z6340,Z2455,Z2455⟩,⟨Z3489,(R Z7298 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z935,(R (R Z4872 u78 78) u120 120),Z935,Z935⟩,⟨(R u68 Z1862 68),(R Z5657 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6614 u110 110),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3690,Z7516,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R Z7643 u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z4894 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R (R Z5695 u114 114) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z6702,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R (R Z4058 u15 15) u79 79),Z228,Z228⟩,⟨Z1178,(R (R Z4995 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z5860 u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z6863,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨(R Z1390 u95 95),(R Z5169 u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2345 u110 110),Z6182,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3319,(R Z7124 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z662,(R Z4779 u78 78),Z662,Z662⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6426,Z2487,Z2487⟩,⟨Z3547,Z7351,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3805,Z7692,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2003,Z5725,Z2003,Z2003⟩,⟨Z2806,Z6746,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4119 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1235,Z1235⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u121 Z3038 121),(R Z6928 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z522,(R Z4674 u114 114),Z522,Z522⟩,⟨Z1447,(R Z5232 u124 124),Z1447,Z1447⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,⟨Z3380,(R Z7167 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R Z780 u15 15),(R Z4808 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1790,Z5502,Z1790,Z1790⟩,⟨Z2623,Z6494,Z2623,Z2623⟩,⟨Z3591,(R Z7393 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R Z7739 u95 95),(R u4 Z156 4)⟩,⟨Z1098,(R (R Z4936 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2032,(R (R Z5803 u114 114) u120 120),Z2032,Z2032⟩,⟨(R u64 Z2868 64),Z6783,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z1300,Z1300⟩,⟨Z2234,Z6038,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7056,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4726 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1508,(R Z5311 u124 124),Z1508,Z1508⟩,⟨Z2433,Z6302,Z2433,Z2433⟩,⟨Z3427,Z7246,Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z4850 u78 78),Z882,Z882⟩,⟨(R u4 Z1833 4),(R Z5568 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,Z6558,Z2670,Z2670⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4016 u78 78),(R Z7833 u110 110),(R u68 Z173 68)⟩,⟨Z1127,(R (R (R Z4962 u15 15) u79 79) u120 120),Z1127,Z1127⟩,⟨Z2067,(R Z5836 u124 124),Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R Z6814 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4368,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z5074,Z1338,Z1338⟩,⟨(R u106 Z2272 106),Z6114,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u128 128),Z7079,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z622 u15 15),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R Z1551 u78 78),Z5371,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,⟨Z3498,Z7304,Z3498,Z3498⟩⟩,⟨⟨Z942,(R Z4876 u78 78),Z942,Z942⟩,⟨(R u53 Z1879 53),Z5662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6634,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,Z7554,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31490 ok31490)
