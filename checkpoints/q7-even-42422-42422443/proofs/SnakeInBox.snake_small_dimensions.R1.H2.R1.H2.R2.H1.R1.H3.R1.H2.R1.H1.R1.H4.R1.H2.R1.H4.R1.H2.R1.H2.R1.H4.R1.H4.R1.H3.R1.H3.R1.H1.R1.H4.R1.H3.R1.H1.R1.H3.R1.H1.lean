import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s27564 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 1008901980485435420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486430125394151096454) (lf 1080990361923141708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 828743699457835028) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 1080987063388209180) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 1022401787338113038) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 6936768495413189017636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 94566926204972) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 9297942734051098345516) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1022435875017654328) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 127557845188696) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477275) (lf 1135024762768031830) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 9150548929844295155764) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579)) (lf 3326221))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1144013269854748700) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 9150666042126304673878) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 999883789738131478) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 94560953008133) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1135043453861691420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322158224) (lf 1022407285433204758) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 101166210285606) (lf 974947) (lf 974947))) (node (node (lf 99516071190675) (lf 1080959575597105159) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 94564040409132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 124809469542470) (lf 14564384921) (lf 14564384921)) (lf 136905641238745)) (node (node (lf 4093878285) (lf 1080989263820882020) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 102260621803578) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074083391570215076) (lf 6493974567954688507918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293463))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 125351037075484) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1144052852273938522) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 6493974574551758274586) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198713999) (lf 117656670355484) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688749) (lf 1135006070465789982) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1022435873004388378) (lf 14161584277) (lf 14161584277)) (node (lf 2056403) (lf 846777889176649784) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 1144013270325116980) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 9150395804158429397038) (lf 66524279119897) (lf 66524279119897)) (node (lf 6107537437) (lf 5903624713299868942348) (lf 6107537437) (lf 6107537437)) (lf 2072701)) (node (node (lf 87046200935750735069642768) (lf 95660598870044) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12349472928) (lf 9298167921729048674362) (lf 12349472928) (lf 12349472928)) (node (lf 1908841) (lf 8560136005003482988558) (lf 1908841) (lf 1908841)) (lf 3309863))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1008923970718318620) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 114359544709146) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 139646432673797) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 125351037190174) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 1022425978070679588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712114357) (lf 14899707964) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822190145161576596) (lf 131950321729612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297)) (lf 140204511707358)) (node (node (lf 55528894341157) (lf 837764092583575580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1117010363385823308) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 5903651739295679725588) (lf 132506789404873) (lf 132506789404873)) (lf 3326265)))) (node (node (node (node (lf 548871) (lf 3408207) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1135002771930857500) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 1144046255204073548) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 103364025614356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1035953265466703900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1022425976594284558) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856689) (lf 101166076067876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 1116987274514333740) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8855247897879028072492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 16845865020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089207)) (node (node (lf 1946378261) (lf 125353386082394) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860061) (lf 1135006070466101300) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 127552744914956) (lf 57731139018789) (lf 57731139018789)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 102260621656092) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1135030259721961562) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 999887088273063958) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 95666571690012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 837764092583575582) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898621072) (lf 1044959918186889238) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 127554489745446) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 98964972601396) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 927836087278747692) (lf 12416508055) (lf 12416508055)) (node (lf 16711950553) (lf 1022435876628267088) (lf 16711950553) (lf 16711950553)) (lf 1121531563521933496)) (node (node (lf 18144022421519) (lf 1144039658604183652) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705567) (lf 1080966172667117626) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 87970459942926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490079))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 138546787221532) (lf 11745468587) (lf 11745468587)) (node (lf 5167947789) (lf 9298194966416557129828) (lf 5167947789) (lf 5167947789)) (node (lf 16980484269) (lf 999887088541499418) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842263877932630150) (lf 123154228576284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 1116994970222805022) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443285653) (lf 15234973722) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 999913478834225208) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 1035930177802911802) (lf 5972959257) (lf 5972959257)) (node (lf 1515701) (lf 8855274920576303972398) (lf 1515701) (lf 1515701)) (node (lf 8389402653) (lf 7674512144379207122956) (lf 8389402653) (lf 8389402653)) (lf 139105000128700)) (node (node (lf 10625756950164750401552) (lf 113254932398108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5570617411) (lf 9372026955618059157562) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642343) (lf 936826793187852302) (lf 66528037642343) (lf 66528037642343)) (lf 3522861))) (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1117010363385823260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609439694991) (lf 1022413881831981068) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 90170691190816) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 94566925828126) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 139646433181726) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 14496235582) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 963883579015348302) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 837768492777685044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287299617) (lf 999889286625263628) (lf 53332287299617) (lf 53332287299617)) (lf 3514795)) (node (node (lf 99517413531813) (lf 94564040146972) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 125351037190220) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 999883789603913748) (lf 132506789388457) (lf 132506789388457)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 963869282075574300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1080977167783510094) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 999913476418306068) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 1144039658134208540) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461164236816) (lf 1044959917650018318) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587504) (lf 1044925280483262500) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013756563) (lf 837765197128482862) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 837764093791649836) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 811070) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 18143888187405) (lf 138547391594586) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 9150611980239078457396) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 5903633721598635327502) (lf 130307766132901) (lf 130307766132901)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1080966172666970140) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1117018059967332442) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 103364159832086) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 98965106622492) (lf 79174300680324) (lf 79174300680324)) (node (lf 792729753094504590) (lf 927837185984806942) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12470404365078690807826) (lf 1022407285701640218) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 1008905281503756340) (lf 14429659287) (lf 14429659287)) (node (lf 101167016493206) (lf 1116987273641672748) (lf 101167016493206) (lf 101167016493206)) (node (lf 136904298930377) (lf 16846028880) (lf 136904298930377) (lf 136904298930377)) (lf 1121530463204868280)) (node (node (lf 34636696870935) (lf 1135033558861054054) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685090993) (lf 927843783860142138) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288167) (lf 7674593210272011567118) (lf 135805324288167) (lf 135805324288167)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1008919572671741980) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 9298240003512342544486) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 96767358402586) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 126452763508764) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 6040420382) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070428668052) (lf 1022425977802244128) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 127555697705016) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393367) (lf 1144016568860000314) (lf 12416393367) (lf 12416393367)) (node (lf 1515689) (lf 8265105211006091182126) (lf 1515689) (lf 1515689)) (node (lf 140202833862863) (lf 6936669403027247153164) (lf 140202833862863) (lf 140202833862863)) (lf 1720444884832141422)) (node (node (lf 2617548835) (lf 125351036698652) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 113255738097740) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 107761669537806) (lf 62129454227497) (lf 62129454227497)) (lf 3309873))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 125351037190172) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 1022425976460066828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 936836688792502304) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 8926216222) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 1117018059967332382) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 124809469280294) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 14899773508) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 1035941172919189582) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 9297996781644673400884) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 7674638245168773726220) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 1080958476085461020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 139646433181772) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063144) (lf 999887088138846228) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 1035926877187244060) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1008923970718351446) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 127553281785876) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 1144040757645852700) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 1022435872601735188) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 999913477492047908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83417800140907063963435012) (lf 1026916381478387758) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 9150422824656682041388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 1044959921273897028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 13872496543863466033208)) (node (node (lf 4093911069) (lf 1080987064797626464) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021045) (lf 9298276004821570879540) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 693632412101591054) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162391))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 113254932774940) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 1135039055815114842) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 114359276273686) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 5100503047) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 1080959575597105182) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134467) (lf 1022420479841370138) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 114361021104176) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 1677910037) (lf 1677910037)) (node (lf 135252279607446) (lf 9298276000423524368428) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510305357) (lf 2056414) (lf 6510305357) (lf 6510305357)) (lf 1007675)) (node (node (lf 10551816850382935736334) (lf 1135043454465704056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103366442483872) (lf 1080966172667232314) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394310) (lf 8560081961807954444302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260709))) (node (node (node (lf 335879) (lf 3457387) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 1117005965339246620) (lf 1417261) (lf 1417261)) (node (lf 12322920480632667160590) (lf 9372081032898448162936) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 122056125956122) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 138546786828293) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 136347495530526) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 1044959918857977888) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564533) (lf 107764756545596) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 8926216268) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 1135002771931217966) (lf 12416622745) (lf 12416622745)) (node (lf 139653010940118) (lf 6493974566855176880140) (lf 139653010940118) (lf 139653010940118)) (lf 14093884496544902529086)) (node (node (lf 11476983971) (lf 138546786844700) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 117653784674380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404901) (lf 14899331086) (lf 132506789404901) (lf 132506789404901)) (lf 3522869))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 138546787336220) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125265038) (lf 1044959917515800588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 114359947362336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850316) (lf 810742499852582956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1144046255204073502) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 11811971120) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 118761215164496) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 1026938371710943318) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 1080962874132234292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709555343520) (lf 101164465455116) (lf 123709555343520) (lf 123709555343520)) (lf 3178765)) (node (node (lf 1368103) (lf 810743593928343580) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1035953265466703948) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052578913616040) (lf 8560027921910960783380) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 1026916379263352860) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 1117019159478976588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 101165002326036) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 1117015860944044060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 1022407284896333838) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1022431477239513148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040055) (lf 15571075176) (lf 2040055) (lf 2040055))) (node (node (lf 2214830107) (lf 1144031962022789206) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 1026919677798596660) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 102259682131996) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9298239994716249522262) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 8559982887014198624278) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 94566925828124) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1144050653250650140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080978823360086160) (lf 1022425977131155478) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 103365233573926) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 1135002772535476270) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1026915279751970860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1044959921408114758) (lf 123709622509769) (lf 123709622509769)) (lf 136905641238713)) (node (node (lf 18144022454295) (lf 1117018060839911524) (lf 18144022454295) (lf 18144022454295)) (node (lf 1135011022429913260) (lf 1008908577555447866) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 720654009865863182) (lf 1892455) (lf 1892455)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 126450682920988) (lf 3959808043) (lf 3959808043)) (node (lf 5436448837) (lf 8486529217773582450784) (lf 5436448837) (lf 5436448837)) (node (lf 16175177901) (lf 6936696432321592819738) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198697611) (lf 117653515763719) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688745) (lf 102260621656094) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443449541) (lf 124809469181978) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 103366441533496) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 102263507484730) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423310975000) (lf 9297969756748374245422) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389353501) (lf 6051198665889813790732) (lf 8389353501) (lf 8389353501)) (lf 14020088513050675347516)) (node (node (lf 10625756950164884652056) (lf 98959536406556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103366442483872) (lf 8486529196882861523002) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454243941) (lf 103363622961166) (lf 62129454243941) (lf 62129454243941)) (lf 3375405))) (node (node (node (lf 335897) (lf 3441009) (lf 335897) (lf 335897)) (node (lf 59926672416781) (lf 1026938369496236060) (lf 59926672416781) (lf 59926672416781)) (node (lf 131406606508239) (lf 1022405085738827788) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114734831) (lf 118757591285786) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 139646903238684) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 131948912263198) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419007622332438) (lf 936838889090973732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 127555966140476) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 136348368306252) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 9298239972726016966702) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288977) (lf 6936714439023520940044) (lf 6510288977) (lf 6510288977)) (lf 1148555360443678942)) (node (node (lf 88253503491431971867082756) (lf 94563100622876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359235) (lf 1135024762163740748) (lf 56629748359235) (lf 56629748359235)) (node (lf 132506789404841) (lf 6493947549655459119124) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 837768490630152220) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1135043453861691468) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 9932619796) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1080989262411497500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 936826794463068174) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 846766894060372004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1135001673023848492) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 9150395803058917769260) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 114355853721662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 33537051025421) (lf 126452763508826) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1144013269855060020) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 8559955861018387841038) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1008908577555300380) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1144037459110920282) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 87970996813846) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 98959536390149) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 94563100622878) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 15234940950) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 101166881374256) (lf 679987) (lf 679987))) (node (node (lf 10256524826167014998022) (lf 927840488210939956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577405079) (lf 9298086849239174463532) (lf 16577405079) (lf 16577405079)) (node (lf 15101272217) (lf 1044959922079203408) (lf 15101272217) (lf 15101272217)) (lf 1121531563521802424)) (node (node (lf 34636831121431) (lf 1144039658738401380) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 1116994970222952506) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 7674584203072756809742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 139646433067036) (lf 11611234467) (lf 11611234467)) (node (lf 7315496973) (lf 9298240002412830916708) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 87971265249306) (lf 1957999) (lf 1957999))) (node (node (lf 927837190414786694) (lf 125351036682245) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11215841098488869093392) (lf 1135009369000722462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154915823812) (lf 16845586458) (lf 134154915823812) (lf 134154915823812)) (node (lf 9224480056518695862450) (lf 114361557975096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 9297996778346138517550) (lf 12416622761) (lf 12416622761)) (node (lf 8389238813) (lf 999880490532110348) (lf 8389238813) (lf 8389238813)) (lf 139105000063164)) (node (node (lf 15100813465) (lf 117653515780124) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 9298276008120105762874) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 122055320649742) (lf 62129454243881) (lf 62129454243881)) (lf 3359023))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1135024762163740700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606491847) (lf 1022418279878557708) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040911055) (lf 7674638256163890004000) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 95660598870021) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 1080987063388209182) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 124809469263908) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 1818686) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738740763) (lf 113258623877198) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 8264979113515059462196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179345) (lf 8560027917512914272268) (lf 123710025179345) (lf 123710025179345)) (lf 3383707)) (node (node (lf 125905692598437) (lf 1008900880973791260) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 131948912263244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803273) (lf 84672327663636) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 98962086723612) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1135020364117262414) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 114359142055956) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 1080990361923141660) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573321) (lf 15234875406) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 11006361636) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161240211) (lf 95666437718062) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 837764094731173932) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 1859646) (lf 66526426882073) (lf 66526426882073)) (lf 66527500640313)) (node (node (lf 2214830101) (lf 139646903238746) (lf 2214830101) (lf 2214830101)) (node (lf 12685107381) (lf 9150620987438333214772) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 675618013592076302) (lf 134705812644005) (lf 134705812644005)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1116994970222805020) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1144039658134208602) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 122055857520662) (lf 8389501029) (lf 8389501029))) (node (node (lf 94567463469188) (lf 102263507337244) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071953480082866342) (lf 963865983540641822) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761491) (lf 1022408385213284378) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 11811668016) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1026919680013271092) (lf 14429642899) (lf 14429642899)) (node (lf 135252279705766) (lf 1135001672419590188) (lf 135252279705766) (lf 135252279705766)) (node (lf 136904298930329) (lf 1044959922616074328) (lf 136904298930329) (lf 136904298930329)) (lf 1024123)) (node (node (lf 34636696870927) (lf 1144040758115811430) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685090977) (lf 1008908577555562554) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 8560036925811680657422) (lf 128108608413863) (lf 128108608413863)) (lf 3326241))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 1026933971449659420) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551622) (lf 9298276032309361573990) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 101165404979226) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 131950321729564) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 123151745384478) (lf 11879702697) (lf 11879702697)) (node (lf 134154513055892) (lf 1022431475360464928) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121131061) (lf 882808885621538876) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 113258623778892) (lf 14563877015) (lf 14563877015)) (node (lf 1515673) (lf 8855401021365870575662) (lf 1515673) (lf 1515673)) (node (lf 140202699579599) (lf 999883789067042828) (lf 140202699579599) (lf 140202699579599)) (lf 14093884496544902529086)) (node (node (lf 11208532131) (lf 126450682544156) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1080977167783411788) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 108861181181966) (lf 66527500738601) (lf 66527500738601)) (lf 3375413))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 126450683035676) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191291231262545068174) (lf 1022431474018287628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 972865486348337184) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 9060433950) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1117019159478976542) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 1044959919260631078) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 127556503011396) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403070090) (lf 1080977169192976462) (lf 10403070090) (lf 10403070090)) (node (lf 1126003273486450858) (lf 9371783757939645825076) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709958062288) (lf 8560081960708442816524) (lf 123709958062288) (lf 123709958062288)) (lf 3260681)) (node (node (lf 8412526037914533249156) (lf 1116987273641295900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486189767) (lf 1080987063388209228) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 87970862596116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 1080962874132037660) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1080981565830021206) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 6493947550754970746902) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 138547391594503) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 1117024657037197340) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353737) (lf 1044959918052671508) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 114360215797796) (lf 974965) (lf 974965))) (node (node (lf 10182728842672787832836) (lf 1035923580733145134) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424759972) (lf 9297996777246626889772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 15235317828) (lf 15101272279) (lf 15101272279)) (lf 136905775456473)) (node (node (lf 33537050976269) (lf 1135030260326170720) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 9372062981116543303732) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 7305604285601620901902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211543))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 117653516156956) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 1144046255204073562) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 118757322850326) (lf 8389500973) (lf 8389500973))) (node (node (lf 81604190059559036492267526) (lf 9060319260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 1135002771930857502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 137999044558874) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 118759067680816) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 1116991672560844852) (lf 2214797335) (lf 2214797335)) (node (lf 135251876954262) (lf 9372080991117006307372) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389402715) (lf 15571116136) (lf 8389402715) (lf 8389402715)) (lf 2072827)) (node (node (lf 1318945) (lf 1144050653720461432) (lf 1318945) (lf 1318945)) (node (lf 12617973936) (lf 1116994970223067194) (lf 12617973936) (lf 12617973936)) (node (lf 9076870068535266394278) (lf 96766553096206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162407))) (node (node (node (lf 598023) (lf 3506539) (lf 598023) (lf 598023)) (node (lf 24741897609229) (lf 1135020364117164060) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945547) (lf 1022395190134030348) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 1044919782925123610) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 138547391594524) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 138546787221534) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 15235022880) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 123154228576332) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 8486511175887282241582) (lf 16711622837) (lf 16711622837)) (node (lf 139653010940110) (lf 6936696424625011425292) (lf 139653010940110) (lf 139653010940110)) (lf 1148555360443678942)) (node (node (lf 1351717) (lf 139646432690204) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 1008923970718318668) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 127552879132686) (lf 136904835916005) (lf 136904835916005)) (lf 3211577))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 139646433181724) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 15234859020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 14899478560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 837764097616855084) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1135043453861691422) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 15235153968) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 14899871824) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 1035945570965700694) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126002723126591642) (lf 1116991671688069172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827491) (lf 103363488743436) (lf 827491) (lf 827491)) (lf 3195149)) (node (node (lf 56628003282983) (lf 837765192095219740) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1080989262411497548) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 90169885884436) (lf 909421) (lf 909421)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 1080959575597105180) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 1117024657037197388) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 846758097967349780) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1135030259721961500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1022408384407977998) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 96768029491236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 1035922481221517356) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299797) (lf 810742496966901804) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191327264458147414166) (lf 12617277500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 15944730714125) (lf 123154228576346) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 1080962874132348980) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 118756651761676) (lf 1859747) (lf 1859747)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 927843783054671900) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1080987063388209242) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 84672461881366) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 94567060045852) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 1144052852273938460) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069898670224) (lf 1022431474689376278) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 11140579366) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 1144009971790233646) (lf 12147957909) (lf 12147957909)) (node (lf 12416606375) (lf 1116987273641558060) (lf 12416606375) (lf 12416606375)) (node (lf 136904298930391) (lf 15235334214) (lf 136904298930391) (lf 136904298930391)) (lf 136904835801273)) (node (node (lf 18144022454287) (lf 1117018059967332359) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576082975) (lf 1026922976333365306) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 7674566188674247294990) (lf 57731273252903) (lf 57731273252903)) (lf 3244315))) (node (node (node (lf 122887) (lf 3539301) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 131948912148508) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 720660606935629850) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 8926216220) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688721) (lf 1008908577555300382) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564237461) (lf 138003608715290) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 12348538936) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 102263507599418) (lf 5972893717) (lf 5972893717)) (node (lf 1405189058262794264) (lf 837765193303277614) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389402701) (lf 6493920523659648335884) (lf 8389402701) (lf 8389402701)) (lf 139105000128748)) (node (node (lf 10625756950164884652048) (lf 102258473943068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 9150666026733141884986) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 882783596854099982) (lf 66527500755045) (lf 66527500755045)) (lf 3440941))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1035945568885194780) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945487) (lf 1022407284762116108) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194319) (lf 14899429402) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 139646432673799) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 136347495645214) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1022431475628900388) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 972891874627551294) (lf 2072821) (lf 2072821))) (node (node (lf 32437673631771) (lf 138547391594572) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 9372026949020989390894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288929) (lf 7231862344203410636812) (lf 6510288929) (lf 6510288929)) (lf 3195139)) (node (node (lf 88255274414891845003001860) (lf 927836086473162780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 1144031961552699468) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803301) (lf 6936669407425293664276) (lf 136905372803301) (lf 136905372803301)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3457359) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 98961147199516) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1144050653250650188) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 7674728321559367811092) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 1117018059967332380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1022431474152505358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 103365099356196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 1144008872278605868) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9297969755648862617644) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 124808529051710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655)) (node (node (lf 1946378253) (lf 131950321729626) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810925) (lf 9150593965840568942644) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 81373390077966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 1026922976333217820) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1035953265466703962) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 96767089967126) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017453136398098436) (lf 98964972404764) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 94564040146974) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 16845553686) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 7231970450385677025328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 963869285229969460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12013854871) (lf 1026915279752085548) (lf 12013854871) (lf 12013854871)) (node (lf 16711885001) (lf 13959454800) (lf 16711885001) (lf 16711885001)) (lf 9187586568371679461560)) (node (node (lf 34636831121423) (lf 1080990363332509798) (lf 34636831121423) (lf 34636831121423)) (node (lf 1432179320012783646) (lf 1135009369000869946) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 131407277777095) (lf 8560027918612425900046) (lf 131407277777095) (lf 131407277777095)) (lf 3211553))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 963883575726948380) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 9298276031209849946212) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 90170288537626) (lf 7584211047) (lf 7584211047))) (node (node (lf 927837190347636870) (lf 125353251864604) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124826914795094032) (lf 1144016568389681182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761350267028) (lf 1022418281220735008) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007157) (lf 118759604551736) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 1116994971095728186) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 963865983540887598) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162959) (lf 81373255860236) (lf 123710025162959) (lf 123710025162959)) (lf 1139548161054703804)) (node (node (lf 15100813457) (lf 6040043548) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 9372080998813587701818) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1044913185855356942) (lf 66527500754985) (lf 66527500754985)) (lf 3457327))) (node (node (node (lf 1253511) (lf 3473779) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 1144031961552699420) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 1022420478901846028) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911023) (lf 96767761055776) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 98964972404766) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1135030259721961502) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 15570108478) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707979) (lf 1008919575154917454) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 8855274923874838855732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179297) (lf 90169349013516) (lf 123710025179297) (lf 123710025179297)) (lf 3178761)) (node (node (lf 125906229502117) (lf 1026915279751708700) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 136347495645260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803241) (lf 6493974571253223391252) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1008905279020367900) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 9150666037728258162766) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 118757188632596) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 1117019159478976540) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353743) (lf 16845488142) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 7674728330355460833316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 95666437832750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 8264979109117012951084) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 2056254) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13872496543863466164312)) (node (node (lf 33537319477261) (lf 1026943869269082208) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 9150666023434607001652) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 999881590177972238) (lf 128108474179749) (lf 128108474179749)) (lf 3293461))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1135009369000722460) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1080990361923141722) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 1044917583901868054) (lf 7315693645) (lf 7315693645))) (node (node (lf 94567664820356) (lf 102263641554972) (lf 94567664820356) (lf 94567664820356)) (node (lf 8781442908838841073806) (lf 95663551791134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 1022413882771505178) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 107763951239216) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 1026919677798285319) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135252279705750) (lf 1144008871808548908) (lf 135252279705750) (lf 135252279705750)) (node (lf 9150593986187843141784) (lf 127558584352872) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1040507)) (node (node (lf 34636696838159) (lf 1135039056419192944) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685025441) (lf 1026922976333479994) (lf 12685025441) (lf 12685025441)) (node (lf 131407143297191) (lf 91268994875406) (lf 131407143297191) (lf 131407143297191)) (lf 3178789))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1035941170838618140) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 9298276037806919712880) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 7674692296060883664922) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 136348368306204) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 125351037075486) (lf 11879702673) (lf 11879702673)) (node (lf 134154915709076) (lf 1022435873407041568) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389566565) (lf 1044938474622795836) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 117653516156933) (lf 10805780629) (lf 10805780629)) (node (lf 2039993) (lf 1080959575597465646) (lf 2039993) (lf 2039993)) (node (lf 1144037465621446862) (lf 8559982881516640485388) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 1720444884832141374)) (node (node (lf 11476967587) (lf 131948911771676) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1117005965339246668) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 114358739402766) (lf 66528037642281) (lf 66528037642281)) (lf 3424565))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 131948912263196) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1022435872064864268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 10737926176) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 139646903238686) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 1117024657037197342) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 846773493613166640) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 114362497499206) (lf 8121147479) (lf 8121147479))) (node (node (lf 12483518610) (lf 1117005966212005966) (lf 12483518610) (lf 12483518610)) (node (lf 1126003273486450842) (lf 963869282075770932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709958062240) (lf 96766418878476) (lf 123709958062240) (lf 123709958062240)) (lf 3293449)) (node (node (lf 8412526040113556504708) (lf 1135001672419213340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1117015860944044108) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 6936714443421567451156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1116991671687872540) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1117010363385856086) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 693636810148102166) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 2013495301) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1135039055815114780) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 1022401787874983958) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 14899511332) (lf 958563) (lf 958563))) (node (node (lf 10182836929063844724740) (lf 1080959575597105157) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 9371783753541599313964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 1022431477910601798) (lf 14564384969) (lf 14564384969)) (lf 136905775456441)) (node (node (lf 1946329101) (lf 1144037459580928096) (lf 1946329101) (lf 1946329101)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 999883789201260558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3375461) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 6040420380) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 1135043453861691482) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 14899396630) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370651179753903570950) (lf 113258757996572) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 837768490630152222) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 1022425977399590938) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 14899609648) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 1116991671687872519) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 6510305309) (lf 6493893502061884063756) (lf 6510305309) (lf 6510305309)) (lf 2089211)) (node (node (lf 53328528793625) (lf 1144052852743716988) (lf 53328528793625) (lf 53328528793625)) (node (lf 12617973920) (lf 1135009369000984634) (lf 12617973920) (lf 12617973920)) (node (lf 8781695141208057757862) (lf 8560117990604973473806) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227943))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1144027563506122780) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 1022399588180606988) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 10335272986) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 138546786828295) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 139646433067038) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254295) (lf 16845635616) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114405) (lf 114361826410556) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563942553) (lf 125353251864652) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 9371954891426951331886) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621446862) (lf 7674566187574735667212) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 140204511772910)) (node (node (lf 55528357437477) (lf 783720896249823260) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369576645) (lf 1026938369496236108) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659625) (lf 675621312126959636) (lf 128108608659625) (lf 128108608659625)) (lf 3227961))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 1026943867054456860) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 16845471756) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 127554087092256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 94566926090284) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 783720899202629676) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 16845766704) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 127557308317776) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236565) (lf 1080981567239487574) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 1144013269854945332) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 9395748876) (lf 843875) (lf 843875)) (lf 3244301)) (node (node (lf 10846892702916925472774) (lf 95662612267036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 1117018059967332428) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 8560081965106489327636) (lf 892971) (lf 892971)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1116988373152940060) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1135039055815114828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8560136008302017871892) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1144037459110920220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434513) (lf 1022413881966198798) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191877809) (lf 828752495550857252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 1080958477495304236) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 8264952087519248678956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 12617474108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 33537051025429) (lf 125353251864666) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 1116991671688183860) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 14899314700) (lf 1876069) (lf 1876069)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 963872580610506780) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1117015860944044122) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 720658407912374294) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 95666437472284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 810742494416699422) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 1022435872735952918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 114360350015526) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 1144008871808434220) (lf 12416606359) (lf 12416606359)) (node (lf 15101272265) (lf 16845946950) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933528)) (node (node (lf 34636831121435) (lf 1135032459349426276) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705583) (lf 1035930175722324026) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 999887087736193038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408159))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 136347495530524) (lf 3959775243) (lf 3959775243)) (node (lf 5436448781) (lf 8855473106447699329120) (lf 5436448781) (lf 5436448781)) (node (lf 15906676909) (lf 7231844337501482516506) (lf 15906676909) (lf 15906676909))) (node (node (lf 927820697673220230) (lf 9060433948) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695672361) (lf 1080966172666970142) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443449493) (lf 1044959918455324698) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 107764488110136) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 837765194242801710) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510190621) (lf 6936642381429482881036) (lf 6510190621) (lf 6510190621)) (lf 1139548161054703804)) (node (node (lf 10625756950164884619280) (lf 5100519452) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 9298239979323086733370) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 891790796243058702) (lf 57731273498665) (lf 57731273498665)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1080981565829988380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 1022408384273760268) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194287) (lf 127553684439066) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 139647037456412) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 138546787336222) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 936838890701586468) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 13959299134) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859676187) (lf 139646903238732) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 9298276001523035996206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510223393) (lf 7674584201973245181964) (lf 6510223393) (lf 6510223393)) (lf 3416479)) (node (node (lf 99517413499043) (lf 963864884028997660) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 123151745499212) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 693635710636474388) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3490127) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 927840484519739420) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 1026933971449757774) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 107762072190996) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 1135032458745249820) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1022435872199081998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587536) (lf 936838887815757860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 9371756731943835041836) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 16846143550) (lf 1777753) (lf 1777753)) (lf 2023639)) (node (node (lf 4093878299) (lf 136348368306266) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 9298167918430513791028) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 5682272792713718054926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 1035930175722176540) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 1080989262411497562) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 101165136543766) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 98959536390151) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1135001672419213342) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 1022405086678351898) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 8560136023695180660784) (lf 2023669) (lf 2023669))) (node (node (lf 10256777027746147745798) (lf 98964972716084) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577257623) (lf 1080958476085837868) (lf 16577257623) (lf 16577257623)) (node (lf 16711884953) (lf 15235416144) (lf 16711884953) (lf 16711884953)) (lf 1121531562716496056)) (node (node (lf 17044242358287) (lf 1117019160351539302) (lf 17044242358287) (lf 17044242358287)) (node (lf 1432213954964602910) (lf 1144016568389828666) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 131407277777063) (lf 90169483231246) (lf 131407277777063) (lf 131407277777063)) (lf 3244321))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 113255738097692) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 9150666050922397696102) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 792718200973688858) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 125353386082332) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 117653516156958) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823764) (lf 1022420480244023328) (lf 134154915823764) (lf 134154915823764)) (node (lf 8389599349) (lf 14899675192) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 1135009369605242938) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 8855364992568851546158) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 82472767504396) (lf 140202833862871) (lf 140202833862871)) (lf 2089087)) (node (node (lf 123156108083344) (lf 123151745007644) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161584323) (lf 963883575726948428) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 9529966606) (lf 66528037642341) (lf 66528037642341)) (lf 3244337))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 123151745499164) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606491791) (lf 124803965501452) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 103364830920736) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 9060319262) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 1035953265466703902) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1022431475763118118) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 1026933973664432206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399648923) (lf 9150422829054728552500) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025113761) (lf 6936768482219049484300) (lf 123710025113761) (lf 123710025113761)) (lf 3211529)) (node (node (lf 6641602578041397330052) (lf 1035922479140667420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 138546787336268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 6936696429023057936404) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162431)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 1026919677798285340) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 9298239990318203011150) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 14899380244) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1135033558256893980) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 1022431474555158548) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367650955440) (lf 107763145932836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220629) (lf 1008901982968873006) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 8855274919476792344620) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 1022431477776384068) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466164280)) (node (node (lf 2214830093) (lf 1035951068523839584) (lf 2214830093) (lf 2214830093)) (node (lf 16980091067) (lf 9298239976024551850036) (lf 16980091067) (lf 16980091067)) (node (lf 130307497435301) (lf 82472901722126) (lf 130307497435301) (lf 130307497435301)) (lf 3326229))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1144016568389681180) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1117024657037197402) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 10066837526) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 8926101532) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 1035923578652311582) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728659) (lf 1022418280818081818) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 108863462883376) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1035926879268028468) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 9298167914032467279916) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388194831515674) (lf 1859806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007707)) (node (node (lf 10551816850933027127310) (lf 1144046255673950320) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12416589985) (lf 1035930175722438714) (lf 12416589985) (lf 12416589985)) (node (lf 135805189808295) (lf 7674638246268285353998) (lf 135805189808295) (lf 135805189808295)) (lf 3195173))) (node (node (node (lf 204807) (lf 3441003) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1080977167783411740) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 9372063014101892137072) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 103364428267546) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 136347495137287) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 131948912148510) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 138003608764448) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 12616974396) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 117656670355532) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1116988373153300526) (lf 12416622761) (lf 12416622761)) (node (lf 123160269340878) (lf 84671790792716) (lf 123160269340878) (lf 123160269340878)) (lf 1720444884832075838)) (node (node (lf 12013838499) (lf 136347495153692) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 1135020364117164108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 118756785979406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473717))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 136347495645212) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 124809469067276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 108862389141536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202705) (lf 783720902088310828) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1135039055815114782) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1044959919931719728) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 127556637229126) (lf 8523800679) (lf 8523800679))) (node (node (lf 12483518602) (lf 1008923973201428566) (lf 12483518602) (lf 12483518602)) (node (lf 1126003273486385306) (lf 98962086920244) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709957996704) (lf 999900281741705228) (lf 123709957996704) (lf 123709957996704)) (lf 3326217)) (node (node (lf 8412526040113757855876) (lf 1144008871808172060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 1135030259721961548) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579047833768) (lf 738671706910261268) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1135006070465789980) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1135024762163773526) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7305604289999667413014) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 9059942428) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1144046255204073500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898670280) (lf 1022405086409916438) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958515) (lf 96768163708966) (lf 958515) (lf 958515))) (node (node (lf 10182836931263069331460) (lf 1080959577006932014) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002839869819446395028) (lf 963864884029259820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 1022435875957178438) (lf 16711885015) (lf 16711885015)) (lf 136905775325369)) (node (node (lf 4093878293) (lf 1035953267547095140) (lf 4093878293) (lf 4093878293)) (node (lf 16980091053) (lf 963872580610654266) (lf 16980091053) (lf 16980091053)) (node (lf 9003056068993060733092) (lf 84671925010446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 123151745384476) (lf 3154485291) (lf 3154485291)) (node (lf 5167996997) (lf 1144050653250650202) (lf 5167996997) (lf 5167996997)) (node (lf 16175177957) (lf 127553416003606) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723237347941498886) (lf 117653515763717) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 98962086723614) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352149) (lf 1022431474957811738) (lf 14564352149) (lf 14564352149)) (node (lf 2023603) (lf 127555160834096) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 1135006071070359604) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 8264952088618760306734) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389353549) (lf 78074720927756) (lf 8389353549) (lf 8389353549)) (lf 2056379)) (node (node (lf 10625473221738958618640) (lf 94560953024540) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12617908384) (lf 1144016568389943354) (lf 12617908384) (lf 12617908384)) (node (lf 9076870067985174806694) (lf 101164599672846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260711))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 117653784674332) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 693631315072991244) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 108861986488346) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 138547525812252) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 123151745499166) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788998) (lf 1022408385884373028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2040053) (lf 118759872987196) (lf 2040053) (lf 2040053))) (node (node (lf 14564139161) (lf 126452763508812) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 8855473078959908634670) (lf 16711622809) (lf 16711622809)) (node (lf 139652943757518) (lf 999887087601975308) (lf 139652943757518) (lf 139652943757518)) (lf 140204511772894)) (node (node (lf 55528894308389) (lf 810742494416699420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 1080981565829988428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 82473304375316) (lf 136905372803303) (lf 136905372803303)) (lf 3309881))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 130304812884133) (lf 1035951066443415580) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 1022399588314824718) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 7674593222366639472676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 963864887183458348) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 8264925065921484406828) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 1022431476971077688) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 14899937368) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1117010364258517078) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 9150512901047276126260) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 107761535320076) (lf 1876195) (lf 1876195)) (lf 3260685)) (node (node (lf 10847144904496058220550) (lf 95663551791132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7896134315035445444742) (lf 1144039658134208588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 96766955749396) (lf 909411) (lf 909411)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p27564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e064378814935726a44d5808696ff03ac043417782be021a0bac177004a05d25bdc2e105be021a5b7c2d10cce0ada429c36910a614da585c33b0666042c0a8813489ab08740f144cd899a1ad426a48818e7a3d4a429c7ed0fea20da40ec73d0e0a19a43ae48098e763e1a1f9c3f31f0a2dba3b0cfdf0eb91d5e43b881c87e72e1c5bd875707e62e043b08b7f0a9a20223b0c3f317023e2c5cc8b7b086a192458582410c8a2e442bd8641172a1ce4314860d0c16194424087610c120f84429888f10be19f42e085c317261c2c2dc43f39f162e645bd84350c922c2c1208645172215ec3208b950e7218a47fd8b9b07e622045bf865109022e36304867d1f4e214a440c6290e723e2c5cc8641172a19145c8857b0c922c2c1208b7b086a3fec5cd87570aa2202629c8b8c87e71d5c7c58b9916f610d43248b0b048219145c8857b0c822e5439c86290c1a182c49d85c10b862e4c38285bb0b720c8c1f0876116fe154422f83f307f22e341ef848b1dde162474d47618ca21204304880908a51d6e41d880e8eaf3e2c5cc8b7b086a192458582410c8a2e442bd8641172a1ce4314860f0c161d5c2e18b930ec22e047fd8b9b0e0a1d6a3b0cf8b173219045ca864517221d5c2e18b930b821834305893b0e1616ec2dc832307f60fd41ef8ef10b123a723abcf8b17322dec21a8649161609043228b910af619045ca87390c52183c3058761170222045cd864f0c12214c42c888f10ce217c44a867d09021d5a3b0cf8b17322dec21a8649161609043228b910af619045ca87390c523fec3b08b9a9ff7193c37c8f149f1f1fd43f6484d90ce21325a0c6091f1e1fa23abcb7f1f0a2dbc39a87510eae3fcc1d38b40911b22343f187538e6a1d4c35283649ff33d3443f4ff78cfe3fd615e82b28ec3183c30587609f2315f47c84ff38dee19543a84ff181d2031a7f7c2511f593fb61f485a69fd70944795c73f072e3caa3a3c6410e8d3fa627e833a9fcf0bc47c64fe58856021a7f1c7b11fc31dcc03347dd90de1f7242ac0b91bb1202642a8883101120ae41587df90721f7a270c4ad09c13f3e28d8fce9f0b2e1c3a48f848ed71dac3e14fdf8d7e0dca7eec64f0ea13f6e33386948e930e5c3a44fd990b218223a4c73f0dca1d22440c7070eb51d9e3b388809faf12043404fd58ed621fc3a14fd38e7e09441bb4fd184a2189a7e7c4b30a0d3f3635b86c9099d3f2e39a87569f9301fc04181ce96831be45c98b4117023f1e1fe8f069e3f1cfc78f4f178e7e3c5a2f8c4b5096e00c21bdc73f06f5142e39f85f08a0b142c35e85049f8b10ec21c80309f873e647e0c7350dee19543a945ab8afa16aa7dfc5810cd60ff438585be9f7319047dc4fbd8b0216141084f159e2a1d427ddc76b10a6182241ac60910fe223c42947698ed220d27dcc6e50e7e1d127dbc883105d3ed61268f2c894b12944174fb3805a05ca7d8cf9711253ebe2c1858500613eb639f82f106f53eae37c87509f53220444188609f2b3c2c42f47cb8c623e5433f87cb1f4f223c42f4fa58c9e3e8e39a87529f4315fc37186450b353e7e73a8e0b032235f27cdc76b1f353e7612882b69ed315fc3238f689f3722343a84f8b9f162e1a7cccf8311193e5e43b884a9f2b08fc160829e9e273c4c3044f93873e0d7a7c8c3e90b553e3e43388589f1b186c30b83729f17150c50e4f898bfa181c340829308ad1d4639a87509f0f1b943a24f85943a150c5cc4f83911e21fa7c0c8670f993dfe06680cb004a01ec09a477390ba1dca7bec2f50d96043c19a45af87961002155c0510b5e0aac1084323808208a40e981f286330c6435b8322815f00f413c80ae9ef71e3c7bcc87d0f593dde08481070d953dd617583729ee71c3c09a4f7185d20cd27b7c03f05d20bd40934f078e1a3c1a7b6c03f02ae021a7b5c1d303e1119e376831c84970144124824b04210f4623383d107fd3c162338f049ed31cfc12686269ecf04140934f6584460d0a27dc10502ae049a27ac4fb09ea1b2a7b1c053084a021a7b0ce7d0cf639e27afc5810e7a1c143654f5d84fa3d627adc1050626049a7acc03d015d3d5e1db8eb28f6f21f43db480190f620027aac73d0dfa3d4e338875c9ea30e9405c81b686bf1cec32286e30e8d0d761ae835f010d3d3e21780869e771cd41d48f3b1e521d627a6c88f0fc5080e179835104060cca252c7671121127e24f807f09493d2e39f824d072a0dda798c73b0dca3cc2791c63d1e450ee61cd83b89e3b15ec36c86371e393d2639d86490dca0e7c3a34f4785d60c827a2c57f0b313d0e3ce886f0f0d3d0638786ca9e7f076c15e82669e7b10cc3044f3b8e6a0ea40b2838504820da279cc35b06393cde0b5836c9e6b0bc43654f338e761d22798c6490e8d3cbe36b863b071a1d0a796c73f1e570bc41b94f258dbe1caa78dc7351e551f9639a8f250ed621fc78d87e50ece2244795c7550eae1a6c2fd87429e370d9c34f8f1a9e532244793c8830fc93c9639a87e3111a0d9c35287549e4702941354f2185ce0d9278fc2f104a20dca3a6c73b0e993c760f0858e9e370da42fe87429e331e0c43d88109e2f0bc41ba4f158c122244789c88310a93c4636786390e853c3e39e87609e1b1cdc0b583689e17223c4464f098ed2225a783c5810cda083c2df4f0587a2101a2f8c7090ec517be2f780850be1) (ReplayFast.packedGroup 6 0x2c601e80b0824f00fc09340c9809a0322066c04d019916fe2c085be826b013c09a40cb809a032a062c04d0189031e02680c6816b00f405a459b8afe166a2cfc57f0b3d16f62c085bc8b7716042dd45b98b0216e20f7c04103dd07de02081f683e701040f941f5808207d21efc04307bd0dce39f837286eb1cfc1ba43778e7e0dda1bcc73f06f13cbe3998f2e8b3b15fc2ce45a18afe16823a5c73b0e951d1639d874488bb013422e45998c7e166281bc643206d3ef60288fbca0b3098412e8d6ca0af02e41f48dd2891f10342475055818a026c04ec09d0c4d414e6ed81a51ccd414675f8ebb0e263aaa823c4030b060f4c36550438c3e095c12a86cb097312e425d8030a08339bc76e85691dbd3c2630f861d01463eba407c6550b511d6639a865b08ae1d64784880e88bb03ac22e9024a07f1acc35d8726a04b027406342b5809a014415a4f558b02083c81f42678c6e07841334b938dbe2e4a79ecdcf052e3a925a0c7010dbe1cc628f872a8e5f1cbc35787309367054c0a8872a922f401c015810b04220cea47ac193032e352a468c01f004205ca421c6df0a5a1c9a24cc66509321a52034d01500d11f5e3998f5484973c2c41e406980d2005c039807504960b5c33386950fae40dc1aa88428faf0b5c3338251056e0d541e081cf092a031a125d0150fba1f5c82380430b3226a4822824b121e24cc49389410c661b5412187cc90b31c0c81447cd874e2342125c7dd0fae411c4d487cd0495210e1d183ba8f9b0d5412c83a32085092e01e804100ee1f3447b82dd050e1c0c1aa8fc30c36092c1e088a70d2a0ccc35b872b0ae2152448b47cda08a411c3e68843074e0e9447a48439166150c4a247cda08a411c42187cd10b126a601e804106fa25247c28927071a23ea4a4c2dd0519234632e888d8e6622323f1c03f008641023b5c76b0fc5216636b87330086166447b88fb12063c843198f548f9b411c01e804105ba0a1c7e1823d0c36187c34a87cd114e152c48947cd8e061ccc021859910b21f344a348598cba1ccc2bd8633135225244688f210a921fa44cb8867092a21644af8f3d12e126a631986d71681210e02185991352243416e90251f86170442189b2a08f01a403b801b208d413e2bd883d0fa6163418385c1067a1ca2826c6d50c661d0e3998742a097160481f504985ba093414350478e060bc481482110bbe408a822c6fd20551f1e43387c6a08700fc0208e8d1c120c0476150418a5213326cdc93711da249c00c801700d2007403c854f0aa224bc0bd8403125a24ac0b580b907d2366a790c2431e4140fe2ef86ff20411f3632e80430b32090c17383650fd21fb443387f50f9a22647e0899f0bbe408481ccfc3206707e415e829ea03737cc6b081851c953f5633284950d293f0e2ef8f838cc21a4276ac1e11d0922363a18f8311193b4e7698ed4901b219c4064ed38b123b4a421c6330af61b5c39989511086249412182e706ca1f8c447883d0b1610fc4b34f559faa1f8a5a0c7331f861d0a421c951124a090c17383650cb22d023ebd0230bbe26c42e080430b32269c80d8667206e242c16b8f55137a40e481986550dee1cd431b857b0db2163441e88411086223c43b88670fc6211c3e287d70b5207e4159823d04a2253c173837f2081406e81983550e06248c03b80692046177c00d8211207e26c42e080430b32269c2bd87dd0db20ccc17282f1129e1ce4121901b121618dc1bf858d107a2104421888f10ee219c3f187c50fae41061b5826b0612061446d501b8cb200f4020901aa07f408c2ef89b10cb2010c2cc89a7007a01043ee870306aa0ccc174893f03c2242c80dc2dd050e186c3ae901aa07b0c1c81dc84310ce1f5a81cc1e1206540de01e804105a209241435035908221dc3e25033927e40563709014a03726f437b901aa063186c34a502f9f021fa280ac03f00820ba480a4f87842a33ca056c0671f0e02b2816c665092a1a3a815c6630eb940a61aa8332a04f0d541e05025807a0104348861b050d408e36f901ca04319842dd501f8cce0b5c348501d86aa1c0c39445998afe166280dc03d00820a341be839b127e0a1c39a823d049a253c1d3875905ce224479383649097212c43b880aa0330bc419945998dba17942cc501790ce210a3eec7dd007e010c36086b109a540561aa831e970319542d3477190de1dc403347b3902e07043f987b2891f123c5c08066a027210443b8884904f21bc4138518a023208c3ccc87b0f31403e2288c9492d3114426d89689fff07047ff879ca01b20943c7c87d0f1d2c561c18b14963b2c3c1c18b1c9fbf105428c4f879ff61dba7bcc82710de3d4e3d781c8973703f409647dd9ea617b45cd86171f0e1a541aa8fde8f9f1f743e7477b9ef21dea804c49d010d3f7e35c86b10e561b0c35c900920163f7c043500b81ea0f02804c6c30d72401e0278051067521ae43b886b0d5940164378826a0071eac3c1c87b0f0540064138fff90de1eba7c3cf870d721ac47fec3550e553fee43e877a9f0f3d4c35c86c30e4a3e1c7a98b9b0e4a1b0c35c8b7b1fbf054c19a4fa782ba03cc0434f87809e014419b4f85870e0e0c47c4f538d621ae41aa872897371ae430b86b10bd61a3c2168726972b03d40434b938a5e1caa4c4c989130e021a5c8c5190ee7019c3b9882897032e043b84b87904e)) (q (ReplayFast.packedGroup 6 0x44bc3c3416f820205bc096879d0f49451e04880e5018d1d4e7858f4d0ea5451635086a922873e8c8a0cf2906c944fe04a80f1016144f611881f2a2771c0c19951398a7e150c51f4fe580863f92009cfe100ce1e7c403812f00260faa89bc8390e2d44d63bb88708d4b1a941b2513381aa034c7355131811e02f26d0c0e101ae3682897c79d025544b638685bea2571974121888ca253106469551278972141a432c6f71f823ec443251258d92141a447c41f111d448e41c889283c707440f1512184ea07c288fc73f05e23d0288ec0ed0169446e07380caa23319ac10685bea22f046488ac78f0f35444e0498172a22302640b9510f81ca02d2886c65d1f45368e0d78da2a21708847f050f985e243e487d51098efe1e4a882cfe12209441e3788754a20b20a428b51038e0642ca880c20f067543fe085813490ef21dc108802702e543f611f82a0a1f71c243ae50f98c360dea87bc2431e1943d6324874ca1631c0c85850f38dda1b2a878c64921df0e7c3a650ed8cd61c2c1fe85b8a1d710c42fc50e983c21b642c650e78c0e0db2436cf2710d943961d58754a1bb0eac86e50e3869243861748466a1bf0e0c43450dd8cba3f2a86dc34907260ef2860c703218143661ca90929f1b1b9c3a64761872e3e343b0874ca1af1c2444050d586aa1b6c39550d38de621aa868c0f3039d433e373839d0e9943361798210a1970e94121886ca1930ba41a7831aa18f092415b50c58492189a861c16b06d5430636f8ffca0870bac8218f74a17f10dc32f8458a17b0dbc36550bb9f8a189a832c6eb20c942e629290b4a11b19ac84650b78dd63d1285ac70121671b84858c35b0e5542be0f6859a9293197c4a4437784ae0dda856c5c10b7542ae128908a854302e432f82a09fc73f8c0df4f398dc23ce2854c6250511429e21b80b90cbe115a5cbd0a7172e0e045e350a7871e0e245b650a580fa02040e747618c16184c3b04f8d8d5e1adc7c6875ca14719c41288760a143133c26686e907bd427e25984cea13b01ec254509b82ca0d9a84cc2eb0639425e0f690958c8e1682849c24d06e5424617586ca819b026c066508f812a3d62846c3fd08e1422e1c98f74a1133e643a150878cda16e20ebc1d703dd42161e583fea10719a43828423086216e2840c6690e0a41fe2df85b9045e17e283ec4b3099541ee0d18e36a0f30f7c265430d9eee0c34093507782163dca83ac3d70fe6019a839c81b10e141c619e831aa0df0264062452d8dbe14b4395484f847617da410c437095a21244278fb70eb6208429b8459035e138a3e8c7d10edd41b60ab8126a0d709441b947ed87521fb482e506981320332833cf77024d41960f6831a922f245c78150638ff20f5a830c12f0f321d9282fc6e91e89415604c8ff0a09f026406342d585aa0b4c043504985ce0db2814c6451011401e07580ca9fdb20344194fd981ea073a7c4c66f0aa21d8a7bfcda90356365a7adc2390be53cde16d82d9010d3c86121836c973708e42fb4b81835239ea405c80b0eae137a585c0e90195252611f885088e7186423949179d9e1c4c77f488f8796100a441c6d9209d123e025848e815b00d405648538e72214a43ec65f1f1121ee026905490ef0bd448b4875a00e2c2a3e5c2c10f9521be37d8fec8ec31cf43b0486d8e723cda407c57d101d21a639c8f2090cf011c5cd48658afa2e0242ec6431291216e321904890af0bc481444d580721352423c04f1efd20fe0ab8f5a86d31ce41b4458b8af6162a08cc0370231169e2be85a683cb00e40f241e38072078a1ebc03b07ad0f6601d83d8815700d405540a7806a029a054c035015104be023812e825b011c096412b808e04aa08ec037023902ee02280ba817f011405f40bd808a02f20ffc04903fd07f602481fc823f00dc08f43db80760f6a100c0490401046e01b811a87db012c1f643ef80960fba1f5c04b07d51d5639a87548b5315f42d4483b910620fa3bbc88f0eed206e4478846900b223c40d47fd90ba1ff23dfc85d0f7d1ee642e87b88eff21743bf478990ba1e223fdc85d10091fd643787fa8f7b21bc3de479d90de1e723c8c86f0f211f663fa87d88f931fd43e44821907620823d4c83b0f5121464338fd89083219c432483990ee21d23eac8770fa91ffe43b88408fe71fcc3ff482d8fe6214240cc7f31059205e3f98816900f1fcc40347f190721fc23e8c8390fa11f0641c87c0802b21f400a47f990fa1fe2258c87b09611fbe43d87ee8f7721ec3dd46ad90da1ab23bbc8690d59182642d86088eeb215c30444b1903212c2033c77700cd1dbe3ba80668edb1dbc03347658eda019a00ac76500291fb63f687f511323e8a82ec3a902d60d9c355873506d2181c35286031f4620be4488883105e14da1b2c73906c90db639c836c86cf1ce41b3436b8e720daa788c7331e2114de39b85368b1b15ec2c6458f8af6163a812c04d2049411639e9044a0571cf48154ff1809a3fc2810c58120412dbe1248b6e8e8f1cec3a34f73809e3dca155c22b055502be07780ae8b5f014c2d7505b8cb63eaa7bac73f1ee93c160298f0487a3014c1e84f6b84523daa27dc03f09f53d9e01f8f6684230144108440380a6100a203c053080d1006029840087ff014c1ff440580a610123afc73d0ebd1d7639e875c8ec71cf43b141f1808207c2059c03d0165) (ReplayFast.packedGroup 6 0x1f4416547e186460aca38fc0f10941175e11981f28b6f08ac10845b5998e064c0cb8c9b18f2140608280931f5d13e604180810be5132632786f11f450cb637590ae80af011c02b8d9680b71dcc28a40598c16184c15b4057809601246e98db509f216cc2da85b70992015c393871f0e51015e6498c95009236d40258dd309f216dc26485b322aa140402b8dd7065a081c2618f450b3e191c8fe40578a02161c0248db5065236fc0258dd309f216cc6ed85a300ae016c02c87130bae20b43f083448a0345540248db5065236fc6498c950096374c27c85b70992464c2d98ddb064636bc2808dd70e2624f48ff8301024e3632280c0491b6a45541918daf192632540258dd309f216dc26485b31bb60cb436584c3097e1402264c04b1ba601246da84f90b66376c2db9155192a324c35b86e906520c8c6df8daf0992375c26184c70a0337442808d8c89f345540248db50096374c0278c9519260cbc19683291b7e24d427884f91682375c3748323208e36bc2648dda926b36fc0248db50096374c4478dd1134a1b7c37483231b5e411c6ed84c90b12375c49a84c72409411e1179208934b012c6e9888f1b7e01246da8c95208e021421184250a5a375c4d2832323fa482e3238f44934b376c6e88daf0b3e2692904c4250be9132637486df134a1c4c6e8893d099248161808d8ca407040c0935155809236d40258dd3192a324c37691550dda01246da804b1ba632546499203241205440a992051b7e375c2d987131bb5480e37682fb000e015c904812524063634412878f0239482637680491b6a3254649832f06523df409a520380ae016c0a781531b52375c9018518934b1c4c2c489a4a40f1ff441445018602162449a44f989f21404365515589f214048aa52058106100c1e9832f22a9480e0248db50096374c64a8c930ad237546ec842108be454427e840507a616dc8aa52019ee645528ffc14d02a236341808dbea3fb074c0f751fb81de3d628fcc2f10e1a0cd28fbc1f3064608d42dd51f585ee09541b951f38b4208d47a251f182b23d9a2c5c6d10b1547be073906ea3db12b429b51eb8d2e0edc39751e986ba021c2f6872e9f373e6c43851e7846607da8f2c4b3223d410e3859042a16b147c85a51e38c66171483851e18b021c2c879c4b321e5477e8448750a3bb1b943a3469996f61a5e34c860b0d2d21be2be886e8cc7198c87d51db829e04d28ecc5a70e2a0f8428785029e1f19bc78751d7903621fa8ccd19914021f663ec8a0923ab27fc29f89fc9ea71dc47a94f358e063cd28e9c5cf0e29474617e858ca33346643a48a08a39f177c80e4f358e7e3cd28e6c89310721c528e5c24d072a3cb28e4c6eb03da471e1cd831aa32f0844199487390e61632503c8730e291f6637287d8940b1c5c41c88628fb31f645028a038c8220224eec5d90cc21a3a3eccf3313fa18bc3ec8a07232e0df440486490c8a277450185cf072e27ec120839d13f20b9c0f0858d107a3d344ff90c3138146fe0f086ad202e16328cdcfbb0f8542c68918fa2908b08d40fb47d98e7614a44048f330c1a18a4324864506fa277450190b113f207843ec84cb099a1af425b906d0e551f66501919707aa47142c784cf108a045c3ec830905ca466a8cbc6cd232e28048df8a030da21b6450389f90a5242c28e2c6bd096a1c9c8e1c42b07bd46fe8df9029141147064068452a37f465c50086cf140e14a436b89f90d9a42c28dec66f0eb946e639e870922b5465e8cb8a092372280c36c89f90d9a46ee1ce8f32a373465c50486cd0c8a1d128dbc24106c946d62e082bd0cfd46ce38686ca8e43193c37885cf0e4146c63728f328e431c847d142db850a0a2c16d80b0a0e3225444990171072163438b81db20e146be35f831aa347468c44a51ad83da191c14251ab86b61cba8d4c83b10c144de89b8892a34f173c2c688730e2d469625985348b17173c2c54873907621ca8d1c8410cfd4686381834f1ee1467e36b83830e8546767ca8750a3371c0c36551998a92465e29d89fea15f191c85750438e7e410a390cf950cf91c6e086810f0e421c6c3655195831a06bc8a5471f8e4a1c7c19485baa327043c08686caa323024407280b08f17201c3c5518f829a049c3768f731ede1b2a8c6c66d0565462e07e811c8f6703843d9848ca3130bdc12a8378a30f04641a187df0f29461620583c7023645b41eb51838c8e166a8c0c7bb03fa0a3c062517f81b200d402380fd0eda1e3c0c8811aa2fb3fec3fc80ab07b609642c381f69ef303fc0be811a80c70194031805f1ef214528bdc72522ce18fc2fa47a3900e1e8a23cc3c707ad11ce2398478a2f30f5c3f98780a2ef020429a517581ee12a28b9c07b0a690046095801103f945c62128404a2df1abc35e84cea2db1fcc3cb516b82ba14d2781c67b1e0545a6042807d094d459e39285f6a2770ba489d51658e121d7a8b1c70d0cda083c2dd4f8d8c923e3219cc21f0072011c09e8fe086630ce435f8330a2c308ec21887250bf1457e29a86df0dfe1b2a261c4bd09861b2a8aec0fd0235456e17486caa2b3164c0f9515786560c9c3655155865a1b2a884d1090235454e07f81850235454622f84fd07fd453e04980b0a29b027c0b941ff83fe1eec3da514b811602f405487859ff61e128a4c119222a04b2897c2f5006102fe04580be8f4b))) (q (q (ReplayFast.packedGroup 6 0x4047ff528981ae4a228d9cfbd23654976378929aa32b036492e518f81a246528bfc13b22fd4516081918e8bff17fc8a247cb8ca61f2a945c41d25a52e560278b94a38f0d248e3525181ae4a2a924c0d724a10fb620b83eca48b04fc922522181ae492290dc215244132660a48c98a41f03a490d514b81a2452a8bdc43122f5459e11d9166a27314ec89c515988ca401a200c42508010e661cc92b0a2a308d48ac41e3842a078a2c5c62b0b150a2e306828aa2770d3c89d486f8cae21ba4eec63f13b944ce2109150a2331c3488c40bf81a202fa890c2312241368606b913293f7038c6d0480f8dee203a433c13910cd215e3818856907f00fc41f40e5a33227ea009c0e50025015e0228056a12f039490746eb8dd6425a842c41f21091f7630787dc8b5f107c2d74f6b80823daa177c2ef25794bb67a683648bf717ec2fe9142a3930ba41a491c8a5d7179436e901c9fd33c1c1078fe882ef08dc0bb45bd8cda16f2974c3df00523d62973c23103dd4b9611c85f8a40f04fc1e384db07b2481c28b52e381e202d2970c6e90b3d4b7e210845f08094a3e5bd85f6802702448a386730189000e827867320dd000602584db0026000c000928ea453011c09f8770a16f07bc85b81f0813b03a40649229013910062d98400a5bb03ac232904ea5b7184423b52d98ce611d296bc0ff028a062408d52d58c861a4a969c14b0e261462004c03b0fea1dc400483d6a5a303bc95152cf81d241ba78ccf1909194b363c9811ca59742042f752c9834a2702963c60b0c360a12962c02307bd3d3e11c8f4ea587028404f8626a58303dc11c868d05c54afe07a84a8a57b0bb401852bb88ca4ae607584a0972b053c5ca502b8e0e40aa848c73f21214ade074887aa38f0ba48e352b5884210028b9c4cd09961bb47b347a5a49e04043d242b980fe45ca158c2b90c360ac2959c5db22c54ac67ba86e70c261d32957c249059e016414452ad859e0eea94fc70f0a11225e178929e836f225c0db52ab81ce413a44bc7a9112d4aa61a48f70a543121495052a78d6e0cd2952c0ed2547024c7ac52a18172375294fc35506694a76316919ea5371b3c8ef52998cc216e268bc0fd1a2d457609c915ca52f3dcc08786caa52b13f409a5293888e0674948c08b01a202a2947c79f025d4a360e881fc8ef71dec054528b811e4942944c1b324a14a1e2369146a46b3f843d881c0a2bf108c0ae84e90ada457c201428d860248d2141c2830c260a32942c2fb02394a0e0ae8f8ca36700ac10882f523654a060c29274a4ff1ba40f9527d83de482c0f9527b81da02c293cc0ed1eb10c76357832b063949de06e8445015149d604680a8a4e710341f54fff8276068c7ff812ca4e308ec0434345827a089c095834524571f7c3d04d17827248ac68b526f8c2211ea936c0430852021a935c08b01a202f2934d1930269499e21183fea4cb1eb40e4522781fa489a931c44307ad498611a8f62a4bb3fec3fc925ca4bf12fc2639156a4bb11240cb831587ae003c054430b862a0c2c365525b81ea128292cc3cd07bd3dde09386df1eed495e02583c720e9495611d85f49ef305047bc4097862213ea04ac095012e189a415c4ed248d0d1e28c882b068d494e14e80baa3fb08a48fe525188a202f2927c1af2261487e01b921ea49b00dc0a28419243d492e5168a1707062a3a1f6c3c70b4a0fb2924c08b088a02aa923c15321fd3e3601e80ed010d0e861d08f8ca05b18fc816524589b604b2921c081010616cc2fb52418aca064c800c1c12002145291fc593064548f60a984ed026948ee3b787df0685442e01c813f008e10748855239827604040d18fff025548de07f8189201b051408d900d0a29043e27b810f026940962349024a46b087c1a1523388da0ffa918c211004e03120f2c21503a20792917c46d209d48b6259851f0dbe1342915d1150235000e3fd8fe100060faa914c09b054e0322913c193244b07047bd811aa447107c23690849e9f03dc7a7521b8552084401380c8938b00ec20a8fe09383023c05d419593b627141d389c08303486c0ca818118c144f626d8ca8a1df02647d7428b8c3e0a2a646c0d319193e1e32486b321dd0a2e145913d0511346609c8d1781fa04aa601c5c3180533b668b8d19082634aa66fccdf1f0e33b2910c30303c5487e7f087930235487607280910189486e65c817f18d94866020803d051544f62bf85852279337e110821b19bd345e20d84171a2d485e06c80e118e5485652185c51481484e00f806b0161484664a8cc6988b0c4c622520f812203226dfc4231b7d483664a8d3aa08f0a5c64847218c561c8264ac57f0b02325264cc13b0282329c6238c98a02304b48088514992b325482392098b92173c544520581a23f82901c8290a31311e0a692028ef71dec0e04c458afe16142eb4a7f8afe160453f85c514f9310e6228c430b9e311a622c5c50b9231123e9cf4d0fa547fe09d812c9947012c0238ca2a2ab009409350af886217d2823c57f0b023d1654985c51515375e2b385651a51374623291469b7f16042c184e9080522c645688b1010d22a645388a9010d326e21383de8a0300fc2804c958afe16044d2ca8d1536170c54a493d80ce1fcc1ed4935884e20b607884a88fa3224479383668b6b33640c181930b6a331c64d806d1ecd16d60c185b48597) (ReplayFast.packedGroup 6 0x40f631b90e903c240f29a7c141243d23d647a8df1033a357a8ddc42d094121ae382934e8c0b20c441b886b1f1e18141b5505d86fe2cea373c6e723751916322934c83db0b741cd81ed235a4b1c82e885c9e471dac79153eb8c9a19f29f4c645219d4f9e2e78a90a26b15ec89a91d2a29303f48a44fd78c5e3f5a286c70b0a194f961e583dea1cf3c9c7db90e6a7c71ba490553e18cca11d29efc64f0cf94f7606c8fe2a7b7196c99250bb8cca42ea808c13f20214f662438452a7af133c269852707bd439e8738536a7ab15ec31a93d0a7a7190c7ea53d18e7219741218850a79f1ce4120863110a14f360b28ae2a3a71b448e953cb8852134a8bdc23b22f54c4e1249312a793146c9e3c54d0ae52c269e38b09070227c29e3c37f070a286a82ed13f25f91a8e82e8f290d454f16124866705a20aca300cf8f11321fac3b484ad1f46180429b53c38a3615d2286c3fd0a194f06320901ea77f196c7d14b4387022d0a1fac70b07ea140a136c26d04ee189a15ac249265a190c3338fdb203e0a1415a823520114ef661a90ed182143f616090fca77702e46e553b9871608fc1608268a76f02e485f53b58bf642229d9c16915bd4ec62ec85b8a75f190c34853818cc24e0298dd31b0b7d4eb611b8f6ca75701ec17153a982b6073a9d2c2cf27494e0e3838880838b4e0c26441c3805605c202ec1c300ba0712105c24f04154e9e1c69088a70318fc9c053a5849246b29d1c73904824c962199324a74317242d3539f8de23f72252c4a51f554e763278faaa73716042f78d3aa73318ac16090e9272f40d41335395812649ea184c2e706114e4e1d384c8a0770784874903b06111f4e173824103c20dac3e98308a7230ea43f34df583c20e2c6fa4fdb85ae3f6a9c7c2e70de2450e1d3865d0486450a9c6d2c302e11f460b283a90fa23e8a9c5c625056d46fe37887350af6173c8df538986d64e1e7a6883ca70b0ba41a48332a0e707e4839538391223c9c3f353818bb21a429bfc65f08663eea9bec1bb07814d1621b9344a6f71c243ae875f0cde155a9bcc61b05114dde32e925ca6eb190c14353738cb61d429b8c64305114dbe2e290e88b5719542d547cd870e090431d87cca6db0e9c886536b9e3e47d4108536984920b3c8c653678c562142907c22b241d4d961d291b6a6c7039c063536181e64d7e11582e2a1ef0e9487b512f85e644ba9aecedf1dc61c4c761535b8e0e1b2a9acc041007e0c8297bc14d25ed4d5e12b8faca6ab3c2c2645353845208429a8c64f0c5a42222ffc6050bfd3f463338fd08157022c06880aaa57b199c95e437186e2189a88bc0fd0272445a9a7c6690b7143163248f8721894d3602180410b414d2e073887aa693074c14344bb8afa195c21b8850822b04cc25d8114a1a717648b14f3f8afa434a2cdc63f0d263cfc2cd53478f2220522ddc16b02ca29ea105c20b0b7547ce36e91f2a68b197c428534380a2014c2df533da67a24623dfc1fd0f7e1e7a62ac64d18a94d060e98210a67f19342e486f30b514cf6323859ca007400c0e0477b811a03640bf877aa22f445c09550c98b921bcc38b450b85e2142a3e5c1f90f951b8637090c8a0431c34810533b8de6169a99cc57d0cae214299bc20f06654bfe8b192ff1e0d4cd60708ffea667020c04085f8a663120433e51a9a35219f2574c16915d142b67c08841053e19fc0fc90ac8eeb1ffc3ba532f8e7220c441b886b1f1e18141b6482187d22084437532d808200f4141532b82ca05ac53c5329805200b40bd532786fa3c7a134c0a50c7a09a2992c63d10a14c8e21b85369faf19447eb4c558b9219fa625cc55189617146284c538b9e314a285c37b0c36142a990c8410d01469e31591a6a63f02540584ded81de02d26f1cde3032637b298ec6530cfd3ece0148fb29c83019c40b848c9bdb378c0c48e409bc7378c0c18deca637014c1fd8030845b08b4108531981e24a8a98bc2b3056219cc827518d841e4632880c70d22014c56144919105614c4e1449191218d466e052919aa6230acc7f882baa61f00a4063530d85ee4a6c1bd530b84120ac2984c211066141ce379864d0b9216a48398716a60f195c1f488210b554c1632382730b3616842158b9aa3e716848f981eea607024c05953019f76217a97fc23b084a17e297ec2dd2067190c34a50218cc21a4c8199020a35f1abc8d7425da02e21042c6825d0cfd46d6107870d22c60ccc2e0833d0e2d16ee33682b3236a16ea97dc5c10cfd4be61288f74a5ef040c09a52f58c661b542c652f38c56173c80b88410b16110c33e52f18b9e4bbe89b84c8a347193c31584c90b9e468a976cfe721f53fde3369163041e17047fb52d390fe180c9765039a072412a95ec2490c86189a351c16b1f961d5430186010d46214a958c42507fd3e667978f9921b906de32e80b9036e3e8a94dc027005605ca947c60b0d5e1d728cdc2c1047e466c1344a05940a19fa183c37f060d222e89184c88f931f244455089a1123e8a804c49b201146de8cf8ff921bd426e173838121351f9e173837f236d0c1e173824106ca1fa43f387c70faa1b640f08267060e0af419e83baa4af08e4947434782960d1a000c40f000148960a09224a483052492052278276489a8afcdbf22bd47162059256897b12f48e251878286461a903c40f240d1e960d787a49fff)) (q (ReplayFast.packedGroup 6 0x160ca474bd79a3615fc2c18bd7291f107c1ef4bd79a361874a438615016e11d4a4780ed016a3e1c5e8d49117ae150c5e854918a82152c609548fa90e34bc2c0844d0b5e114469251418c2a15fc30685810bde450434a496992d234daa46c14f21fd25a668d857f0b06326c4b4548b8ad6520e07a8ccd82ba073a4b4c9690d8a1acc66d8ccd1b7e133a666c0b70c2a187423a8ccd199f43ec2ad4ccd8d8a1acc2b684ce993f03b40e74bd58d8a1acc2674969816e346c35d86150c3a15fc2c186b3098a521ca448cd519a625a42808c6307be0684223842b083e333c66c847519a2025c2288ccd0e5a1c4c5ea496999a6335405b86150c3a013c0299483193e11d44b48cd0a91305547b38c1502e9521e2bf8583193552160aa8fd8a9071aec362804f00a61422a40c0c3056d480e8859202a8ff0564a3ec42d0a69310e2bf8581188551e60818fae97ef44e45fb9478a42b15fc2c09214a8f7159c0cb8a3e97ef14f42a08bf6a8f344e45428539149151de53c94758a8a28f2a39c5470a922fba60ccc19183f297c2a48c1ea8e31b1435984ca95d30134574546f81ce073aa36c22b05523ef2146c143051951ae04580a6a8d303840e054678092086c3b65465812202ba643c0d301be321aa31c5c50b862a6aa30c1a3034a31fa7d4c67f1f5250b2574c03f0b0a160c04c8105006116ee2dd8ae913b541765e68b9d16e60e245104bcda0ba0e3c1c08bcca0bb2a941c18a36963b2c745e6905d1739517ea2f89f69f9f311c7e75129a252107420d8d28a25344a4699545fa8be2f341c88a36a8bf0e1c1c28aa4a8bb1acc3068744a70f43a49c387e6a8b710c48a0c23922812c7658e838d070e2dcaa2cc42b0be9515e1178210a8ab43a43ff88851e5d514e03f807d2281511616b9444a8a310bc97e544f8afe160403f807d0be5513633d8cfa84e715fc2c28273046207c2a25c6c50d66512621484cea88f16dc19950ef821643ba823c4310be533ce8238cf2a87b15fca1e5399847e4e62348c6130c361a423afc54f0ebd51163338f9ca8835104a21ce4b031a3582a20c183032e355aa1fce0b1bfe0a646c65439a87237cc0cb8d4ca873064ca1c543d89661ba488f4b7f885a2dfaa1dce9d1d7a097c6c35439833a3582a1bceb91d36097c6c152db8c164b6a627c4b3189d50d601f803d008237ec6b681911cd1504e46d838b127d500e1c6839111614e9e73781971af51c9e28f87269e8344bc7a045eb8bd617b4043526f8c1649ba930c65b2805414e8298e7ca1cf0e3ca164fe98082498262bc02d07fd0bce38782f30d95313e36f911e836f0eac0db4095816202d43218094986f0bc41078fef22023fa41998c2182a243fa60ac39321c63c5c796810522992d8608881728a172a0c2858c5695372d8454d4c05870e09041d38bc58cba1a6a5b0cc370a82301257ac63b274d142e3a787090a1620cc406860118423e2460a90d70eba20745b0864b189e2bd461b83e9017210dc22c46018a9e45921bbc0c520de0dda1b6c4ad0c02439c1b688910c063e8a285c50b178a504c57a816b186d504ea098c568a17315c2858163282750d43af450b8a1650d457a9413186d50d62a78f89184230dc60a9323895a4c8aa19cfc11f62203aa0ac39b28294d9e37c8fa29f231bec7c8512d841a44b2817c2c11fad3c362bd93668543090c150902f1e1920d62bd8633106a41323ebc7d706d50da61218368a28316042bf85f4911b405c874469b911a1a6c34f91408d373e8c34d888ca8632074108542f87421c24376839d06924e1418d835f1ed550b63168742a8571a7c1b55429846a07c212ac2f704aa0dea613c2f10dda0d241c9831a95072a0c61351e59c6206a46e14bf58dca4792541ca830a822fd27c8c6571f21509e1178330a5a70ea47d145fb8bf64ed49698742a84b1bb4020803f063d410e37682eb26b2410a0ffc1d103fe078a7a8c7391ea1432e256816b0a6d3d460b58437282e1fa441990cb0d5614da3d3c16b086e3d443d38fb71e4e14dc3558f20a663194499849498af62522a11c16506d5476637991d8a8430e4c0ba541f9d6a1624742488b8de2222a55dc3a71575222e44591d2a663173c998541d8cca11c2a0dc3a7234550661a483bc929318dc4a451238de24e7c89191d2a2331be45344369874a0da27e5c3a71f9542361fe850d211a44640998fc48d4b3f2c3aa86030d49505e1219344a65f4cbc29b4ed39da63a2a579c5c315e550561a483baa827059c54d54118c9e3f2a410c6fb1041503e21282350bf14cde35b86af266d1a2634486268b57012c02485aaa26f1bc489b939e989b17242e18c4ca81b14a4792540b8aa24592a04c4230805501e104824f056549c688e8d56976f182c3ae417b813205ea5d3c42f24e128be5db8ba70a8228baa02c3550e061caaa01c6f10ea150061cf87468f7b147c86a479da2463eaa008c79d0f7a00429ffc08b01754ff613c92d0a7f71b6c3a253f982aa3d9a6f1c0b3016a4c0c6f6911d004a01ec0938de2a7ef009403d8126a7eb03f490f53f3886a2142351c3a90d454dbe31b936ea73715fc9cd4fd18e7e3f42986c25526194a260479288a74b0e6c9d253f18df24efa2d5c6f70b55431639d90c4a1d318dc87451678862459a86ac70321a94fbe32090cea3c71b548f150718da241c29f6c07d0bf1) (ReplayFast.packedGroup 6 0xb6c0c08c75088e15e4a3d418190220b6c0708d1b0afe160c05783df083e10ac204808319aa375c0a481810a2a40143d78347032e060c0cc8c7118c231b40258f67062e4b221a3c0e10391060640882db1a3615fc2c180af07be107c2158409010a020c66a84d703024bdc66441818d761acc0c0822704420d1c2da872d032e111c90a8a468b6b311466f8ce109b60ca4650434798ca311463541818b6a375c2bf8585030200d489e8c4503e631ac17d8713068d16d60258ca318e2187462381972356235a0c0c14901c2375c7f0876d10523fec28c85b50c3a136c53f8181266a0c446238caa94ff375c0dd857914fd18766388197088e48522dacae90c3a31c42da8c888c3b135c26d90ff18ba31fc2dac19724190b6e68d857f0b0602bc1ef841f0856102466a88111bae34a46398d2b1a3a052401a80d9009616d416d805a8b6b089c1108cff188a339216dc4d709b64bdc65240af9022346ca4380af23223232057c6c50d66133c05792130a0102bea258d1b290e36fc89488111bae02bc622861d1932311c09382db0b6a3d6c3888c7b17aa331a63dcd1b290e44a44088c7b1902401428c8ca719d2011c01c82210ee132063d781c1232251822dac811193244a46eb81bb1a36010c2da818317ab16046608cb1193a00e4110804700b6135c26d888f197918760578811062218740c192108c3b18340578c450c3a346ca438dbf225220446eb80430c2a32a4349823701de32046418149251234a40278c911eda024420f8c8f08ea347c2288bd4990718543068d1b290e1a4c62288111f7a32cc66f9191190632d46424cb3a8da0ca491c8c7e9903331c6608cb1029200e41108cb5196651b464080451ea532d601c8cb6995336fc65a8ca9198d32de0248f52996b02bc6228d1b290e36fc4088dd718f632a68d58c949923013ca3c4c7b9a36521c8948811008616142c18d331952052402781031f7a00c40488c90815f346ca438dbf225220446eb80430d7615fc2c085850b061acc3968d01240602bc63d8f5b192a013c0818cc700620244648903f1f7a0a3c8908cf726a633ca63dcd1b290e1854363857f0c1a16143598c7a815f480c6df8d1b290e1854363857f0c1a161435980af18f71a4c890831b0ee709e46f640af9022060c90188111a021aec6df86b30e5a346ca4391291bae331c6608cbf196e31ec0cc8227153632e433d8317196a32c405780390122320402287732515480e4088d010d7636fc359872d2896346ca4391291bae15fc2c28c47024e0b6c7ad9203289a07d413e9211833232e27adcf5b24210b6e01294870c2a187c2bf860d0b0a1a4c057912105b647eaa26c18310213d6e64a8ca99022346c2c08ca91eb63ffc26b888ea897524468d5203902206ec68d80430b6a4cd40c18cc11962480c64e5335830631ea81dc6d920752e1e20c848d170e1452964d13d18f231d463281490aca088402d4c6981be03646345289829204ec653520d888e4a42680c149028e340289ec039006a31927dec0451022346c2c081a5207e070414787ab0f621e0c898844d0b5e3ef47f0803919ca49446704fbd84263ef466f503f834a400c9644c8d81c232327adccc71a5632a499a8cc99a6644f46914c7b9982331c3898cb69887150c5ec4bd782024042421d46d241920464088cdb1a36210c2bf858317ae3f241ef4bd79926464435986c50afe160c9eb8ae918f6063466448439a36334468d8bd7207e210a4b4cc431505210e30a860d1eb520464b488111a3615fc2c1903f07be160422685af08564a2442194951929210e35d8842a8931aec9fac6150eb94a2669584511a4533462bf858319a1452609c9148a41b1aec363833aa07f521c68d4caf8ade5212408c9691022346c2bf85831936346c6578dbf97ae346a657c0b70c2a18746df84751a4618542bf860d0b0229546578a529b7f185430e860d0b0216bc23b8dbf1eb71a3c81f920c902325a405b8d1b0c2a18742bf858107c220445eb948708ea34ac52a8a530b86525452b4d1382724fd25ebc57f0b06470a45ec57f0b021a347ad481187c210344b48d1b10222f5c45e4cd58d8a15fc2c186b328920f7a5ebc61d07c2185405b847d08ea346c2bf860d0b02160c5298a5517ae0f7c51c842b088e31e4657c5c30d1e295a5ebc61d07c2185405b847d08ea03b45eaca4f147202d429f8f8714b522f630e8615016e11f423a857f0b0632bc5eb88bd0a022f54668c42907bd318e33a85f297af035c2bf858318c60f7c0458447015210a43c08cd5102e158c24648118c3a0f8430a80b708fa11d44088bd70a76293a5ebc61d07c2185405b847d08ea2f5a408c61d07c2185405b847d08ea20445eb8c198a7e293a408c40d01ae123440887832512344a5ebc60d0d661d1452d49699a3625a45eb8c19290e334c05b86150c3a15fc2c183df00fe107c05a847519a23e1ca4b4c19995e06346314bd792d2346c5eb8c189e1334eca268d2e983302dc0218581291e16bca4980710812109c214944b1e1203ec0818c190ac2183435987452932063462e8c7118ea06bc26d901098331b1435d85090c1a1acc3a29499031a2fdc62e8c7118ea136c60c5499997a32fca4bc45117a1525630a860d0d1d524e2bf858307bd52462bf858301060f7aa47c0b70c2a18742bf8583291e326c23a548f8afe)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c17289910a82236a3edc4ab0f3a0b94367853f12a63cbc3ed892f070e42ac4a2495392a612ac634879d0de200fc0218887110a21fc80b88391e161c5438b850f067a13443649425125e43a44c3939f18e226324a9c04300821704970879d12a632444c34953808601042e092e104b61e74172853f190123c601f80430966146c26844ab895640dc480825b095640dc48588718a7e0b92255c25b05ca010402184ab0dd21684323890b100b14fc48044ab8f3a096c2558901117a0e6c4c386d118d226444c6816d125d12ae12d82e5100a12ac29f89a6900b14fc4da44ab98d21e7401f804318ed096e3ce8c69007e010c3228a03099a143c12d8f49120e448c481425b84b631a43ce82e50c7a010c01f86e509a612ac2668a030c8a1b9c3a48805130e263449789450da20b9c8df48058a1e20148918541119920164d0893911a607840528c6e8f3b0b944c7854111a90b964b1825b18d2010402182e512ba19149708c7112ca17044b086cf0c9e1dde378803f00861334421850f12ae1e7438a44e19e163eaa172c25b0da215ec63486f1191e143c28d82e510e221fc8e9871912c20cf481b8a0311fa25947978c6712510b964ab8c690e6a3c2c4028959095a13847f987770252257c172910084b731a401f804300ee01e412d8587190e1bc4478896d0b8217d44cb926112a6133403a8079191925b6478825b190e31a4378916312be17144cb8ff291e3321c12d896d11e21704648c5c518f3458c4c5496b808e4182478c96d18d2321c378825b132e23c44b54999807a010c6c48ef3088a3bf2478c96d18d2321c378825b132e3fcc3aa8c69131621d44a283a911e1265e368803f0086224c41c8c7892db096c31a8c870da231a4378857b0e6a005c00e84350a72323c2878c91087a25b4891865b24c214fc4cc88951126266c333864110a220e439d823d0e2a189c2e28581132d324603a807904b6321c29c8c8f0a6a143c3688c690de2324438a88711e16324c7e3899699273fcc6344c918b8217148768996991f00fc02184cc991b3f1c29a4c898dda1b9449f48759fde0bc47e3820f0e1a21d2643ca8312c631d42a289b899070ff42fa4c758dca31d2616c1e11ad9096e6418c690e6a01cc01e8041008601e46168a831346258c37485a118e218a43238a9b0952096c4844c2d985a321c4ca4c2d985a321e3748c7484b7193c2458d831d363bbc696867d0882096c9804c2d990631a44ae8c87206e240c01e8019002e15144d386e50e8e261c4668397014a251c0bc8c2c990f25744d0864f0c5e122c33e8c8590be3c2c9cf4c838082010c2e092e1134632144d085c919053216021804125c226544ae85452782269a641d163133d32064d385c518ff458c4d84c7b871a497263cc7150a1e13324b5d26112d531de266850f224531a66348c7712cd31d603a803f008601e463a4c7798d2264c2a088e2935701d40398041008601dc03c85c10b9e4b844d54c73937a31cc4b34c75899a46942694c738a7e264a638c04100861ba431f85a098df00f402080431aca35a4221856b1acd31b629c899c98d740dc4d04c6998c22202633c03f00861bb4a128c658d92134a630c03f0086317635786bd09a5316e7228da31c4d311636e9094985b05a46ab4bd584ca23e25e1c9470c8a253a574c57b1f761f0c1334a7fa2c6083c392833091af43a41bf9396917b0b3c9964843807e010c28d84cc8c8b1b8c322482985d20d24a1247b7873e1eda408c3a905ce0e0c9da47db9e2225623dfc6ed05d24d623dbc2490c9248623dac0e926bd1e8e20f93e48e5b00d402292048d8b01f404091551eb1187e11583308a0312fc26386ca88c328ac29d8a28868f0c04703416d8b9e193c31986f102da3f72190c6e5146a09ce514853f144505b644a925d226e405c8e84091815e0f54359816c80c302bc1ea947080ab05540e7401580c2033c05780d901a60d1c00a921718b61cb4a368c7918ce015463883c70b4a024462e827318c204040d1832107de1e8c8ff432180aa31c426d8c7718ea11942b591ba84e74b7463b409181b200541a392170e5a31e40698c5b28da319c02a8c710b4a09cc02690ef012109ce057857f0b020104139899e8123005406c834701a6316ca368c67242e1cb463c805518e2169430f86c70b0231840488c6d06f228bc1b18c6e84e716246324091802a03641a380d318b651b463392170e5a31e402a8c710b4a02bc1398c650b1231842bf858118de069c5774015868e038430f86c70afe1614359803d22420054646946519ca0134048946d1a0633bc2308501197e0de43628c910642325c686830306c6069c55e45018b0a15fc8908ce50a02325c90d825925a11b1600a834710863232230c0e1002a16141a3857f22423394646946d19de074404887b500be033c8c043ed8f6e1f6c1a1401581a60054649405588c2015200ac0150d6602bc1ea804d0a0205b636284d2802b02441a380151fe101562c0858325690056026803d01223ebc07d83470e5a16142bf9121089a119423086c7068e51b402a80af0076187c2bf858119e233ac6618d211a6a07441e385890b4a0fb46168803002a0dec0b68bc28e5b10bc45e461d878e0faa2dac7bf02550d1e6349191190d02be68d8cd1015d0b6e7a18d18830305fc93a40af9a36521c05788110376) (ReplayFast.packedGroup 6 0xe9c6be426380d200cc3df93ef114e08fc01e80411ada3a34131839710b6249c1d38e9290b7010474683970c8a229c32e8019119a22cc42d83a705ce1d4c3e186db0dde220a00cc397007a01046b6803f1bf6006400b818502f2393242dc8a711664e3c46a47bf807a010482c4269807e010474483031c0500ce019837d23ba00cc1be828704d21efc49f4269850e00cc03482fb282500ce143826900661f1663889a68f870b9c8a14033850e09a4414893f1136229c034823f007e00f4019804103c2099c3e287ff1e3a43a420b87c31d0a37ec6b683b1076a3a2474994351cd2050c11383ab27b91f0e0208e8c84d34774453865d00d208fc4148645050e0e5c134893317860e9c3f382e70fd2450c7c086f10dee0a7c4d188c9133d09a639a88a70cba01a411f8829072e00f402080430c6e216c13481e115d235b42208e9684d3229c11f865d115a249c3e1826890b7229c11f865d1252250c13387c3874e1d4c3e14069850e01a48ee803d008221744854069850e22a4485864310b601a44dc485b850e00f402088b710b6253a45bc6f106fa229c143914305ce0e6c49f48a9873e4fbc320837d114e197447c839711f60e9c12182e710d2450c3f486f10dee3e0448490391209229e12d807300f201dc03a8857915224542a08912906b0e7c996434785fa0d1a402c6db21e11f361c187768f933cbc3e493b88eef0e9c42b44e1872a0a0a143c4e1050e14fc2a2898489c30a1c4ad853b12b10a1e01f8043099a143c27087e3050e193c02089630d9e1ddc89185c125c22572270c53f12a50a1e14384e10c6714fc4c6428798e2138412d8633050e13844028829116e138431c803f008620d43e6838d114e1bc437c89a3245a25e2453c65d23bd20d603a807300ee01e4a01823f0cba138439a807500e601dc03c904d106a221c80b88a7014a110478e88b0914f413444387c709c208fc32e8735106a10d431c826b03c224ba143c8290c86138431c8287114e22dc45e8361135244aa45ec03d008222f41be885c917b22dc453865d050e190c27086390e82422437886f9117a01a44bf48bd807e00f4020804310b648b44a648b78daa1b5c3e648a789c2096c319c54b114d0a1e270825b050e0e9c453854112290a1e12d803d00820a1c42d8910850f31c445b86430e6a00f4020865d117a0b744d48287047a20d421a894489c3096c01e804109c220a44b08913125223f431983a7118118ce638895d0c66096c489803d008246dc460c85b128522f601e804110b522de12d803d008224641d3885b128d21c6126921890af090c5e244e19052138234dc3870d3513862708857071a18ec12d896326ee244a42bc63b04b601d4039807700f2243c49d865d28064972270c4e10daa1b5c4b087cd98e224ca270c25b007e010c3e6891f10e248b432e887f09c225f23e6c25b003601dc48986df0f9a473c4a1821110ad21c612d891f00821f34797894b184e24e23dbc44110a11e767a68f0b07521a9231ac6ed06b61ca22edc90b0c8a240a2ccc64f0cfd12ae32093fa85cb09448c6425d8082010c622425b84b631a401f8043095648b436f825d13021be41728895108216643ce899b0bb6242c81b89b50c9e18ac31a85c10b8631fa31ac67d091625922edc895202e096c80a893f21d2170480e459984ba31a4021825b007e48b44c086f905ca2254420884d0dbe01044d3887125c216842ed864f0b82182c3098629136219fc3db880e85cb096c6348ff30ea226c43278f551369097645b825b04ba1b7c172862d0086096c01f922d04ba166480a870306aa503431a87430dae24c429d892e916f097412d8043007e48b480a86330b32413431ac37d1e3e22f47c288fa8b3331a4443887f10823c2c7f985990c6a193c9ce88ff04923fda31ac25b1eaa4da4483459998d224144bd9037273a26b212ec25b008600fc9168c6904ba16647f9897b0df21d444af853f13111666021825b007e48b412e863b0dbe40546348041112a224442688410ece3cbc49689370df2195431a893325c216642d085c11272182c30985a90cfe1ede0fc8ff48c6b18ec12d90150daa4134993895684bb18ec12d901518d23d5495991630b8218d444a88910ece3cbc49c89330c9e1b5412e904c8c6b18d4a2a8939273a24b231ac9a1273a25e2255c96d04b61f8c255895b12b214f445b44ab84b61f8c021803f245a40540398079095625dc496863512fa12a424588c10086096c01f922d118a1edc47f48c5807a01040f080a51acd18d6021825b007e48b401e8041206e23fc0f0898b118112ae12d87e30c6a12ac4c2463598d21be431a825b202a14e449789890ea2225442088c5131a122c33e85c10b8631e2462c03d008240dc48081e1118a262e0528d6c9313096c634864f0caa26347aa898a92db191412d807500e601dc03c898912ba1f8c29c8994919307e482548718086269c2cc89b485cb096c020804305ca16642d08647120d1f6e0238d128f3b1f8c12d44ab8a822322172cc6b1205096e01e804105ca096c25582590fb61bb437488711912269c0f0879d129e0dfc4b683a31ac525b605288da8f3b12ac3ed887119121ba412d89a703c21abc3ce82e5007a010403b807911b602946b48c37136217d42e28d6a92af3cbc3a18387124d21c643882e512a7152c46247db84b6)) (q (ReplayFast.packedGroup 6 0x1f2447144e1807a010427046458c5a4d922edc66f0b431bf43ae450b9e1e15442a9937a803b00742858019128246f4476801704b601cc0628931068e24e44878079094e4a84495401d8a1600644a0875f0039142e00c870912810076496825b121e00644a08073002e007403c8f89019224ac40e83ff11da415c49b436b8e1240621a3c0690032198c639428790fe3d341b58169132509967588d7504ca3a12134c2f1067501a603482690db6191403b8079208a20742f9901c80d301a463a42698032264c4b38c6d00d31f8c03440758dda46e2034c64500d2261c466854112b901a612d807500e601dc03c8857140601a400c857b0ac2142c3158653131e1cdc46a88092362258c324837d086a466c48440698032280c1348069136e1b948d886e70b9e43c41be894127322432134ca0311a6173c37291b10dce43c41be88ad2732228a034cf4900ee01e43228a030bf2096c03982e304d2258447e85cf058201a2134c2690a822402134c7611406191412d8073007e005c00e804300f20294372880911e2133463086e70c163e243b180c907fe41fc63781e11b350936320869480d300fc01e8d73033a37f2019c38503c23c8c3f3401980d200644028287105224ec1cf8649243209344a6803307022352019c8a700d200644028287073e192490c824d129a0e9c32289a300662a6c315861b047a4cb415e8829127619743e188690dde1bdc3f490ad135d0066143882900d200cc45385a10bb60d1c4838909003209a41cb88fb074e226a134c073007a010c03c8d7b1db223f42228edd0fc612a200cc019050e0d1c48488a7006620a42d085db05fa09a200cc347007e00f40208dfb1ada0064746819b1145006603483470032228a1a3c8a7006620a42d085db00d20d1c11f863703c21efc42d45db92720b0447c45a1806620a4039825b00ee0b8c01f803d0b4237fc6ba819d11591686039803304b601dc1718287007e01042d089091d0a37fc18083551d551686453803300d220a41a3807304b601dc17180411da90d1e039825b00ee0b8c322803f007a01044d0890312660b047428dff1aea1bac1808eb11d560ecc46681911cd90a1e0348347072e0a1c3248870850f0a1c0348347072e01dc01980790c8a1c442fc86f11052229c32e825b00e6010417185a10bb6240c49987531d020e2c4664753868e01a4453865d10521bc403b803300f2191438885f9072e0a1c039825b05c616842ed893312063ac4375c03f007a09941818d448bb700f402086d10c56173c7418a051ae63abc17e8bd48b4300cc034839710521682143c069068e0e5c0198829057a20d414385a19272241c0348645006626840f0803f007a0104469838b1bea06746b1428780d20af441a8347072e01dc01980790c8a1c442fc8829114e0a1c16085db11f216841d588e88b43173c36886f10082010c9788ed305fa3a421a3c077006601e403486450e2217e43788829114e0a1c01f80410b420d1c15e82c1106a176c47d88f90da2173c1d387c325de0bf417f8df88b431bc401988a7129624e43e1838111a50d1e03486450de220a445382870b420e7c1a38bc312661f0c1c088cc868f01dc019807900d2191438885f90de2229c32e803f0da218ac2e791a30cfe28141d38863124e1ffc1a3858c8b4300cc453828704b601cc03b82e30b42176ca0d88fa8b4301dc019807900d2191438885f9114e0a1c2d08bc312660e9c0e245a18082173c8d18e83074e0784493406990520a1c49f85a100d200cc12d8073008201dc37582e31d091bae14386eb1372168401989b5114e1974020804310ba231426489a7112a191c420859d0b82220c33f46eb80d200fc02086eb0ea637ea375c8a700e600cc12d80770dd60b8c42e8287136a472c4a7889b90d221867c788992821217614388c08ea70bfc134c35504d11bae2d0806900823a122d0c287006626d4453803f00860af4160890b265a0df41ca88a880d30a1c01989b5114e00fc0218069057a22ca131c1851ca101a61438263050e229c2d0890b00d2090c45e4069850e00cc4da80690b42242c12e89a70c5600fc02186eb0ea6217c2cc85891c1e0c0c1808ed907623b1a3a9c8a70cba0a1c1aa91cb129e0e9c3a982fd04d11bae1438033136a01a42d0890b04ba269c31588a70cba00fc02080431bfe4cb4a0f8303072a19fc4a7885f074e1d4a2d0c069050e00cc4da88a70cba1cd412d8073007a010c03b8259047e18c40f082e3134e3ad46ba8cf90dba2174430896508823c4a034c287006626d4453865d007e010402189b90de216846ff889b00d2242c414893f0da60c040f08a05134e17049704069850e26e499688b700d116861438033136a229c12d807300ee0b8c2d088c5134d1686039803304b601dc17186f1050e26d445380410086191c37585a10b3a24fc36685c12396253c1d387c305fa4bba462c287234623061d388bda396253a459c2c112164cb41cd837d072a24fc454c94f116e1f0c4dc86f9245a260244dc287006626d4441c62f12c921760208043269a167c31492fa8f8b1bb47a34263905224fa034c395129d00ce1438069006620a449f826300660a1c46d803f007a01046fd819d1ad9098e0f087c4806700cc03488a7050e00f49f787bf04c6097c6bd83971106078442e8bc29107229c01e892710bb) (ReplayFast.packedGroup 6 0x2ec005800d0b6924a627692f6924f034480182f4921b052c91d40178966005a286c229268111ee16088ac841b23dc34a4017a1da3efc117820d07fa1c343359343121a140c286813302a623c400b847a924b0b0498e49238e6e4fca48fc127005607ba184c6d70611246e4378fb120b524662f2902c922b14a48604309807200dc1c18308922706c409e88d324563d92405c6fb07d2195c21b84ad1016114a488cbf7115230a200bc01716fd17ae00b85ea921f005c7a0490d802e423234cc0170d31242e00b90ba9213005c98d4907802e44ba482c0172011240e00b8b9485df005c1774177802e05da480c01724ad23fe00b8f4e91fb005c8f448fb802e449a25cc01709710b5600b82d491f3005c79b48f7802e2dea478c0171f8917c600b85f091db005c7b14031802e00c2043c017010d0d7600b835c91d31cfc0ba48e39af6097c746443d814210f246dc73d26b519c67c88fb127e119a633886690421235e86b943091ab3dfc0da81ad1c55234e09e812a919b04fc26d8451170d2326a4688c5896645123dfc1050f7d09fe31d827e87d705741f54033848200ca460c44728f50db637c836c85430e9415047a7874a1e9a45ec62b266122de39b9416916718dc81d48ad8482235a454c53d28e516160a781ce85e7161417948a78cb64b4a0ffc21503fd208632b88208fa70dfc3e947c98da21f22004c13900111876205861c808710ec02147b585521ed2451c2152519226e38492a8911b0ba4a1742f581a24ffa08ac2f50229220e376909890e31bb4848486b8dda471a18dc6ed063521a6376915090bb0b4c10282b090b71bb48f148578dda41c2425c24926290ad616882b4908719449ec48358e6a4f6a36cc6d9207920a61d593ba8fa71b643e9481f8e6e4d123fdc6d1234d1f8e37892ee8f931bc49784001827e000225ec03b2389046635a84bc8033005c21882391f4d002607e8118800b1114004877d0152001400780188f7f05547b390ab02e11ede376923e8ec739ec77581ad1bb11d7e1c8838d14411d4e3b38f2705ce467c2fe83648e4f19c486346fd895a138c85f880d103d1bbe44688948b173dbc280424ba73e092c2c540a38966147c05146eb8c16184423a466f8292051c38c4633835a06ac6ca45c39bb22e0471e427f84820e1ca15874284df09bc13f846988de11a4313431f8dda0c7a2cfc151021e455a22ac2e908a916762f18f8289c3005c5d344a397ee29ba22ac70f21e50fae7e4853487b335e46c487131b090d1e00e8aa1187a1504605401d803a152c185c53f14ed0bae3c487fb017a003c1f5429b878e102c1ec429384661b2c18591510b2617e492a866122590a4601a80d10ec90a1e9bd855884bb1cfc17591e084b701fc03e85f683031bd432883e90b92169c425845281930cc4866833481471b7c267407981b2060203bc6f50a22474a039c7010dbe1c9a034ce09032235ea021c2530186028a020c667007f0944159403d8c920a0c14481d503e50076523854317d9006e2f0868e803300ec222841320e9005e414803d0032096c034801b003a005c489401b8082010c2cf928f0b39005e034801b00ee096c00c881d042200fc00b4069803220741a3801b008601dc03c85f30bee0974148403f9dda0a74754401d80322074034803d12be170c4ae4017802e01cc12d82870192373400d807704b6006440e8211002e01cc14380c9003a00fc0208db31b5a362c14a8303060236e46e083b11b7901a601e834712c100f6143803d068e25cc03980790946006403b881d12e201a414989750bee17244cc4293868e006440e825d0036010c148c6fd176e47ca12ec041008601dc03c825d0c8e17dc2ce4069850e00f44b8834712e601cc03c84a300ee17cc4b785c3133100f60398079068e0a1c251825b007a010403b8291123e120403482e3286e23da034c25b068e0a4448f84810ca201a44918639086601cc03c82870946006400e801b008201dc22a8293110e203442084530cfa0f842e0829b10d6084448d85a51cfd11560218eee852718e436b874308920a4a14dc25b0082010c2e0858926790a46148834700d218cc4da429180e601e41a382870946005c12d80c900821204148845519c6339c6d58e8f0c5e0a6414d8fd726fe217a22ac03f1c2600741808ecb003a0c0c76e8069007a0ecc46d8d83032239e2148c4810c5e01cc03c8347050e128c00e803f0082010c39986d705221d0c14984491d2a0c0c7064293807e00f40208d490606359a148c4810c5e197c219807300f20d1c14384a30032005c12d80c9003601dc443887f101a2104340867d0b820a4c22a8c8b07c24dfc4358291042236c2149c4810c5e0a641498d0b26fd00660348019137a1bac00c8347136e00742708885107201a400c89bd0dae006401f80430fc6210c26689bb1306143c4d586f50e29138600c8347136e01a44de801d0dae439c47142878032096c285892509c225441218069137a00741c182e7068e26dc31688e3050e467a270c019068e142c4db84e10cdd1bae4ce854512cd138600c825b124a0af416084e1121919be00c850b12ce00641a3850b136e007433791cb00320d1c4db8069137a18b4399825b124a194c00e8073007a010c03b82e3121a0e3411f8f2f19ea3ab46b787b7110d19be0348019137a096c4928395121a))) (q (q (ReplayFast.packedGroup 6 0x19d42c0857f208e3c224fcca0513f22b6c29d8ad098db37fc33d8e1898d739e4709817d1cc131a64a28c6502fa384a633c5290046314a632cf611cd9314e2518c5295e3064c0cc81831bc923c694d88d102e623c45784c45988a396c0d18e34801704f400548a9833222a2630cadb0a862b4262dc9c90902271a176c46705da0c62629cbf728ee29ba0ebd1fd03ae0cca177c2ef08cd19a60e986689853054c6144bd5810a45da454c19703063542187c30f0a011c1639e85810e0a3d7c187c30f17a9128e45484a2989b28545428383145528765508a3307062872624c539138d31160d381ab1c4530de01381f298531cf409a87092325309e30890a8980b182c9bc4bf9980a2fe40cf81a11a8130160cc806897f3356c0ce8dee97cf173c2e48bf8934b19d44d2494f8cea253c4a884851471269690489a4880b108c2024ba782fa2e9a5eac15920cd2f16174831e83eb07540fa48738c561b4443991d2955f1ba48c14aa995520e0c5574bc3a4fe49f25d3c9ad1ef63de25cac143243d2dfe6268c5318912bce36b942c8387009c0e14a5194a22bca46ac8d51c9e06ac70d4a5181be2942579ca5101c6036c6ae4039806e00e401a8d4295e3026423b4aef95e62bc42e48aee940b2b4c5bf8ade852f0a5c5024af38b9e2bca5c0c6b718c92dfe29f8aec93f314e42a28ae6936b1c240644323a3fa4f8c191493d81c2106c7a9458981be27e220bc9f901c626d205fc045011600d43b880bf0efa0b0405342918072162420b893c817f0a443c180be96f701441158086965b36ec72881af1c592c8e87f8e50835339b46dd81a91c5923560d18e2c8ba323546e78e75035238da002c44524ee00143be85d10fea0f6a008c41300212ba63c9877f250103a602680e8931301440434297852e26240d681ab1b1d2b362698911258a021a562cac51dfa104477a4ac58836103477b4a7f846208dc18c4a5194a203640708d7094a3356406e8e6a940b392c6d481af1c5518d6381863493f737540d48e38924f04ec49349f99b4227ec6db49ed886214d24dec5671d7126ee31686cf1f5126e609e8dde936f398473c81a31c7126d606a8da49363014c20f8086935f159c77e49ad828206fa097c0fd025d0f4e84283ff07a6134a4d5ce3f0352376a493c1a9124d244e0808912935314ec2a48a7a934f068c68b49a38a6a135c4d0c867133f44548ae499d884613c40a98534933700ec83a46b98d861ae419a49998f3234624cbc413078e00423c5c45124a21e2c30e447f81ba1d943b887830efa49ac23f80a8932b23a441449939d42085c755499185fe0c0c743498fa2da0a6a4c6c70b0a11262e2e793869313387472281a91b310a5e14b81b3034e06c46c8429798b606940d18d9280170a5c005498782fe05f46a64985827e1e924c1c983088e110c6bf49839dde11246c149819b76114475b497f843e088c742426584ca238e82c88e284c7098c6ba497d834235824bdc1891be525e62e491d892ef056c07a84e092eb09244b9c57f0c8e189a4b8c5430a7e290234dc2410d3525be31d8c0492db12cc28e84d092cb04148894963827a03f417f811c862b110c20980dd091a205440987f51ff60c524b0c1d503dd25761e3926292b70094062409f8132027c15b48c581ce48cc236930e9053231497b4805829240023dec1d3055610ac2ca8f6b24b209b236dd19323b517ce04093aa8b43426c79493668aab05a4563452f8b762b32011c70323620e741aa86db203a008c86a852f0f7a1cec3a2860d1eee259426986c9066904664918894804746c41ce8a030db640a48e18119005a0d540118529281a133c37f84f9024d008e8d883972052470c99485a1100a25b41ce87bd14061b6c86a852f0e8a13148e180290166008c3d1896308560cc42f9822f1fca25744ad86eb0aaa257c4b78961138e292c51c882913f925be4e18a21141e20a44fc45a18db61d1430585a08bb7259c73240e981d2021a2abc5590bb6155a4b6c3d5015e1ef439d896521a9259e4b389cf27662b124b3c9671456059c5d9496782ca05ac53749658a5e1c6c09a45bf8c1616fa4b1c595108925864b0896312ca0c042238e1092cb111c7644963888e3a624b0cd4b1aee0c046b4495f92be352c0c48d5292bf06340ce8de892bb039c07483c092b74b048054959809e0144198495780a208bc043495381d20efa24bc4970926021a4a8c48b08fe295a4a7ca81147e1204528494d808e03f4830494b80fe0214171494795522c4c0b389e0928b3944730867b1ccd250e8fe81f705a60aca4a0d02917fd24fe59e83ab157924ee1c087c28be70cc453f822f0be523f67458ec1060238123f2d13b1ed60d3a34cc3a90fc90bb617681f08bd727b449d8b2c8a6307340e588fd0bd614c42b8869891fb07340e588fd0bd6126c8f5493b8a822c8a49cc37d236124de8e08832869f0ba41a7831e89b31bd47cb88391e7e169c26c871492671b443ff88390b1a1c5c0ed833d063521d69908894857719b4128820f1fde21d49888099057524c6041909c925f18bc24593ea925b17040fc880e92234f2c267490b8e1e1c3444746c781ce48ba251cbf717ce128c2a5891086f3037494042f986f2462436382f912151d4e1c187529257193c7d585b5a5e62252008d277088a45e2006c2e90635002e10b80110f0e) (ReplayFast.packedGroup 6 0xf7c3d18029005a00bc0598a51287233d4632875d18ba2b145db88c1008e03f49a78eb9044a3bf267ad0eb0bde08bc4844cf38bde43ac8b4822f1f7d33c63a280eb24dd33be46a8ceb89da32c2674c9070669339e2698935287112ee39b84ba924b18c4492461f86a2187a672c6fb260d338e09c918a98db0444636412f827204ba670c155193d19a61148668998f1b4489a485b8de6216a408c6d7102105b6369816c92131c2c4844cc59b0e097c74e4cb99a1e069c662436787520d9a2c4c5891dcd218665c817486cf21841b34c298eba268c2768c291c5926be2b389bd135e3bd406f8225198d337e8148c5299ab185c2dc430f8e7651741874c298eba32c44d184ed185133461cf80b4999319d44164cc780963f8a661c94f1df533063ae8cb3134638e265fc6e520521d1426992590c161e8c2384cbd81ea129a65ace17196a3b3a65cc73f21792b067798ac11d691ca636f8728996f159ca344cb586023a72659c75d128a2edc55e9153088e2ba606e8ae899633bec7818ebc9957382c0c48e5c995319cc9c592d8994f1d740ce8bb69807385c0ce8d868b1b46a42c645bda10e16f47b591ae97cf2f9c601488f9f4a16667ca85988bbb1e8c2ee888e994b182c30982b2955f050408d41eb83d62aba634cc690306065c6a94c699c9206346af4af1994a31a4578818f1bc132966348af11bdd328e6518e49031237c2651c183032637a2650cf4b211e0dea64ec23105d932669688bf88d0346743404c979ede0cd2176c2ed03ed31866308e7a992703ac8374c619cca068c71e4c0398062ff24fdc9fb18c132365db818d12890cde35b8336801702440054c8b991632346f94c8b8326322a638cbc107022e3a4c3c0d701c636ea25fc75d0312251203cc07922c9105e06d80dd1d7101a60348e6e8323064463242b9a036261c6388dea80f351243848079057212fc20b8acd90e205d2405d1e51cdd105e15c91f100f10ae64059191159a0ae403c880b0cea453c40e825a85730ae4649856b0ada158403c880b012620ac8fd841718ca1d740d4922718b930a66148e3e99270ae440e856d0ac201e44058acd1056324c2e88aef1bb639f471f8e1901a6489a649caaf04fa09d41df42b9959a0ae2648c7a324b211d215cc0790572453c4054c8fa1ae0842405c80b02ea01e20c8cbb703221d724fdc97f1da126ae71681ab1d65202e4d580790ada1544415850f103a27ec2e89439101527ee86b906893571d8462941a998ca26ac0d4867b13f532360cc8e089917067c7374c89889235d261bc647186d31e663c83bc959b408c03c87251599321e06e80e301ae34f2566c82b103a509c5664c81832235d217bc2f7006131e69fe83c098db024c1b7817093f727ec73c4c69833e2bc40c48e42958319ec777497b98f225ec0c18dea957b04e40a18e2e954f2b04553838715792f565ea8ebe82fb31944a28c6902fa31b263fc265137d31e60c9897b92f6392a63bc185030e35ea63ac81d159931c60c88d5698c33b4475f8efd1dee3bcc71f813d01c612f262ece3f1c5a30a633d8e3897ab3a7c2d28eb68b1319ec77644178b12105a005ceb91d4e3b2c71c8dd501aa002a502ce1303123982427c1af1cad02466ea8e61035e38e203cc0790e7a19d48d8884f140a15442b6852b0a4e2f5462283bf1852013c91e92f705aa23e4015810d0122438c384881d16164b9c26183bd22ce4b844d29052985331141de8c75052d2f5650285270a5615b403c8bd507a6484c47c8dec97ab01e41df4b9b98c2152c630854115cd281603c88a9a362314a427c079236214a4629470598ca060c4a243d3915225f47374079909e149c2b6855107a64bdc25f84c7098a01e40ac867518ce143c3b9870517362f545028c71052d2f5698292e1062e08c448f4a0590162bbca218183032e3552498c9cb1c9638ac0d88e74909f0f4c63381590a6a420c5ea92f700f20ec4566407987a619d46338931140a15842a8856d00f210c4427407998ca25140c192f7098a01e48a38297185101e66328945030601e47fd87ad11aa017203ccbb7130601e262dc4c7061d30a625f84c70a1e1c144054bb79aea362433d8d82940b0f4c33a8c6712622f5450284c70e7a1c241874acda1ae26d24e5c9cb1cba06ac71249cb834e41ea3aecc5b1bfd0f4e4e5867518ce143c04883b5159a15442938bb70dca40a44048c2907a6182c840875d0ee650e414b880a8ebb3fc4014875d0d7a4f5a5dbcacd0a4e14ac2a88091139631746388bb698bb013c08788f921f201d41d14bb793960ed43b9829728723112566cc5313a71b943a2860b21f5272e63389cb0dca40a43a2860b18ba274c15c8bd5176e1af4566815f0781274e04886751262143c2a8852707a630a484092cb128a31940c1894513a6202a5dbc9cb0dca2edc3a24c49939e31244e64c5d98ee10a462e875c91ab235463249cb8e12272a63bc56d22d524c6216856b126214d2427c81d109e0f0262dce190cf6384a0d2c1a51b9d272e633850f18a615442b6856b0a4e22044e54c45939a271c29f89d8939719d440e83c1109e251463281831395274e0d189a51c7d272e40581a7034a23544238dce9017272462d89cd1396202c4e948d5928a235462281a70cf63b9a63ac23701d131ce30693fb18a531c607482d3161531be21684a8940b)) (q (ReplayFast.packedGroup 6 0x221c442884d108220e499f85a70cfa432438a821707ca121c227814b0ede21443e08243048a07f205dc3e90cae1bec2be84ad086e33cc4198831101a21343ab845908a6210c43784df09c619e424185cb245222dc25d8787048e02ea687c2bd18a9343631c8bea9a170e245b445378da60b9c29b4669858226ea302c669063d14de30285369a0714fc5374d0181ae3c648984cff845a0cea67dc5cf21d10db6173836c8c0b1ce43024cf991264e7a679c169264533c6386820f27091786330870d0bc24b54210929899df199c168903299d74e8c2f54ce7a6da18867948cbe8c2f395c0c18e6e8be317c479a44778c2e188423b45898b123aca25ec75d097a2eda3d2c0d10f49337e38483bb066608ac46b4cdb8432088c74f41d583aa21a266bc2dd275d3326212924312ad08ce119833098e300dc01a8d4683d71e8c0f589b0989b08cc0f744a7810601ec25346198c322fcc0d88d9495531cec6138c051f0e431443d47e192ea09243f045e98bd2179c04348c1918239ea349c08d011e34fa30cc1b317e5184630886190d252a9e5548aa6815b038c11180ac97e7372c72c81af1c651cae266842721410cde38183370e552f0621589568e4704fc0a28ddc852b0a5410b82ca8e3b1c8c38e86ca971f392c6d481b31ce92b2e77581ab1c792aa6554837f071a2b2a576caed0a862b7a5b5cc250a822fca42bc5cf10ad1bbe2e786ee966f31346388c4d07120e3c5b54b158b822c2a0f3c34903ce003244bc703112d2c1e5838b37071a2c52583cb8f16d60e1c5834b37966e0dfc5e04c9d84ea32721e7c3cf1935330e8a68f2c89971af42654cbf874e3c8265cca35143e0dfc4fa495194622a741c389f0929f253c4a8497d833225f2584cb0914612db635792a6962f2c2458b838b16d932ce316863113e93206552875f13ed2dce5e68b7307122e725cbcb9714362a741c18a3098df03c48a74c6d80fe4fb2064c70301910c3e107833085e70c3c17945678ace158c2b28e7098931bb48ad4c2987563c7c8cc499993321eaa5e4c19501cb0ea41d580e496cb42cc35f8f3896972f3451045679dca159c7394b498d1a0f0a1a9c35306a2021a581c39116052d0e1c3838d14152aee55d8acb07562d2a55dc3a915752c2e3788f9b0e2d28265048b431695129632784a50a6d20be21b882f277d2be673d85651dfd2b1e6d381b51c51294630886190d2926be47a92a31945268e506853914252676523853914ed25464a88a448c8319043a244e58a7a151c5f5430f89ca0ea418749958cca093244ec6150c1a450434747e787521f9c79491068b6f18ec2db47d78cb649722dbc2410fad13be218842d0d2d13ae102833089cb2b1c1d38ab8861f0eac5a442f397922be41d28b648123314c048867505e6314c272889d0dca12cc28e8745197e182c308830f09de11c2272cc53012219d44ca82f38dca148428f851d09d213ac27684e50e760ec4814874525ca182c4ac82f3066216e416a85b6932b314c372889d01220ed43b989950e1e0c3a4cad43919851e16948878505e925161fb8030855b0ab458548d5898a260a460c1a71dd522760488675085a45d2430c6b706651c1679e8295053236d2362ce0b1afa061472e426384c637fa2dfc5bf0d8a06c40d98d968d8b367c0da8e248b7f373c71b81af1cb90fbe1e3840b07dd14066408dfe897b06144a241bd90ce0bac3cf41a99972335a048c675012216042bf81a91e12147c2f741a9812219d4216851f257e5174057857f0b0219d467d8cdb2736089400a896915de2dfc0de85451a6e12f42748d24832f360c0ce8e12812319d4048851f032e10c46299029214a17e20cbc0910cea06a428f80910a4212cc33a85bf0a3e02440cb85210a0210c433a870518a640a47a4839d0d8a17e2382cc6112f6268a280c0910a3e19d425985210a0216fe279899d0b7e314a280c091032e19d428081a9896606a41e0870b22cd1406a208c61189106a643083c10dd245820cbc51f032e13b42758c530dca0c3c46041978cea147c0488cdf19e50246048819701da33320cbc197012206a46754197832e32c404881a98a3a33220cbc0910a42147428f84eb09d23324632819718da23a48c8850103521d740c98c28832f1c1446a889d135d02460488521032e134c7ec8ca7132a3232269d441132a50e20cbc09109da14840cb8fd91961065e04884ed1962065c28e867501d612a20cbc09109da1d8c6244091832e333407384d30766148428e851f0122294465394211ecd294628f851d0a42065c1d984d3199a039c04888e91962317426b84eb18b633dc3ae409198ba32344a28091098a260c4e381af0362373a269c1970a423f620e4cd571a9e06c46be419789a632c42698bb714a213a42758c65032e00d45628c5d027626bc4748c5b0eba45fc8ae878f0f5a07242b38efd044a26f24d7cc6518ba04ec56288d5135e32ca4d1ce17134638f2269c67519ce314c25990290dca31bc3d184ef061e134a673c4b309d6339c4748c5b18a640a41cb86e52652326c2694ce798a613ac259851d0cea1b9418792bb19ce0a5c62445bf8e7640a43728745232648042df85ee9983042c8894cb38e0a33bc4e74c6f8dca127c6788c6e81233304659809099ef457467ac78d025f1e6409748c1a05219d428e84b30dca1d14269860b0c92) (ReplayFast.packedGroup 6 0x2be00a80af0c2a183403085710b061a3c3e784788b071acc2c0857f0bde00542b884311139005600a945d18a5005603080150ad634da23cc6b308f24e6a00ac0610b02160c4898871015e1854306801519b2334c221868f08f31acc2c0857f17ce2feca318c00802b005443880af0f9e158430a860d0d1e02bc1ea8ced0d6615fc2c08d3b1a5e2f9c35980af0afe1604221890f17f6300440a94630fea11e469148718d6621c403049138a365022438c6150afe18342c0945b10e1243e221849082ef1acca2940f781ee10b40bb48d7945e27bc1c38a9690e31a542f747cf888634ba35dc22312191ace3598c72863708d418d46b38a521aec3598ffc8e0f0d0ca0c800a801b3dc400683310e1a4d4a375c175229a3dd2371c3490019169e4b485490b4d0c7e1748f71063e0cc2362c70f189213dc7b8468992fe48ea12fcd7d1d26097c75946859cc638ec7748ecd12263aea284c4ff09ee21c227ac07f0be9139634286888687002c1ce84a2863f1c349a0831e82fb31b40be42cd84460b343e78342897b332c0c18cdc87fb336c4c943c3971e06b40d38d9e80170f0c1fe8f1700150ff61fe800b23964c0a1fec3fd00160f0c78b42e381e60b8a23acc050506309c7b481f288c733fc19a40a1814205ca21cc33123f208421fec3c319920f0c1e9c97d274d0f0e005839709450dc60b48ac885e73b7c2b18edc822b2dcc08a8a088573053c68f42b78096011c70f4287a36648020f7c02703dd04561d38abb071e24fa077c78f12c5010e372902920f1002e0ba800b00860edc1d883d30016010c1d883b701de04540ba8af0822b311c836802b020e0452077c00b01de010c1d883b702ea0a1c7ac802520da2bc2143c5590ab6002c02183b1076e05d45788c4720da055c259802111f21c3c28e83f10a1109e668e8ac8808709e400583b50086348213cc04302ea0ae41de800b01de09e466840438016010c127c0f300a9010e1de800b1a4a09e4586400b82ea30dc00580431a26010c61b8c4a822b0d44143870f11ae0cea021c00b00860ecc69a40438016010c9d480e72362311c0ba85bf15d9010e61b817507a5002e61b817506e2002c4c68043057203d440e825b02ea12f427240439a5a30dc1b8800b131a0f0c1d184f501ea039c2ac855b0e7601ac0ba86c50086096c636944f0cd60ff43718475087210ec259890e808712f423182f300860adc654824f022a251227acc37001634ca1e1c175078603d427a8c6d06be2c3a27ac4bd162e2dc2005c37100f601f403f8d2d186e05d4623891f024e00b401584b7020e263427a83a30dca34ac7af825b191e3e841ef83c101ea039c86b870722d6100c2df800b0dd62b045db8aef13f51bae54d8c1f157113d61b8807b024e041c01583c301ea039c66f855b0ab2128c39d874b0dca183427a86ea931b34b468d83710786198c07a869714a2039c03e807f0ab6156424c93e10c7e320a1b8cd3d0b0a429463a837089530e2c1c08b1886e334a461b8d3d214a3f242c28ccd132a12a42ad855906e205d42df898d02ea17dc25e8aea932b30dc6968d290ab634f46668d410b0a15644ca845f09664a7a6a0c17507462c3a69ecd29186e34ca69acc371a492bae575853d15c534b661b8d2d094534ce0ba82b89a5b0e7c01e90a50785118e3398463097a0bca695c559188e34a4035807b024e00b40128ce89a5330dc02a8d2582ea5102668ccd1074534760b48ae491b703b49d447078e0e4fd446d4c37986e34742514d2182ea30fa61bcc37161a05d44bd4c3782ea25ec1df839f188e46440ba829715d90a2e14582830fc2031461b887a992f325c4da4d1f826a00ac0869196992f020464b437188da0dc24c6c4b313190dc63878371066926361fe898c95db2bb429e854915cd347637290f122391c6637890b10e3119ee33d8ef89a37280c1d14d1387660ae255ec19f16e100f61af803c93732af44dc4ce98e1e33a2679ce03033a35e2664d3f91897312c0cfc1a1033e353261fcc3f031e067c6f54c4b9af606747044c3f9cae0624704496d8966108421385030d5e25b233dc67b1e0127ee22289fa983f1c148284c1d96620b045ab41939bfe064c7364b9d8e0a3acc74f829d1b752c3e25d8b7091f7184c81846c98cca4b6c34a46b5873e2c320ecc1d926910a462d994568443088414845058d6a427a1a2c71306890dc6364850885031cfc1b8427184e20a0431340538a0a014c47d46b58d5e1ad4283496b827625aa581ccc90b66096a25dc4bb161e2c0a4c8c9911bee0bf47004b6b8832016a272c4e516d52dc65b88e5696ff05548334b7198ee3822135c1e10c6e09aa377c6ef273d2c0e1c48b02967b1b94a0047878f0e2eea59dc53d183d2826504838f07122cf258dcb0d12f512ee58784bb16e12c3e1c58381071e2c6a4ddc56118a521ce4dd8b348ebf21cc3af838f161d1636315858c894b12b42524b0d81664fdc05a49bb814a2fc232cc57d0cb2248a45bc02f080517c636f85f090e72e741c58b3a90df0e441c78b04908750e48f894408f0f15045d547338b9e21ca38ac541181119e660e854117c118d66068541187d172e6be819d1c15169e5bf8c4a89770e041c28b0c890f1b3c38a448383f244ea1f2c5c10c69091e378910c848b021c47b859c83fb15f4399862d0d9e1724379942d1376))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc83794070061226e0858e511133069c759488d9d66069c728888b90563af2439ccfd0292051c09d81411d763aac7168ab91bfd215e8c88dba826f04dc75c827d8ade3af209bc081029e05740aa815b026e03b475d8dff0832261c7558e2d06723a140f7878d0f32453c5968d1883df338c4b182fb1d623d7413e81ee867303f419c83012599214e180890c909704e407e87db0236084c3c9879711da26c43fe88191d7e3ad41ed85d31fbd1fae0b981750222424a2a8c17d0aa23e242ba85730d7a45bc0aa8493024e00b402147e7839a072c0434531892a4f1a19bc5310a520d540278051066d1ea6223877a85b706d416d92528f4f12ec44e452b8a56149c47b476188be4ad2296cb930a5a23da1ccc9b31599027e7e9906b059e027c5b042a386fe1f0a06fc76101be09443d38f2b17c5037e51d8b9f01be2f9456783a907322f843d38be305462dd484d8f8f113213245018bde8ec32d341518b750f4e2f8c0118be10ec21d245cf476181be2f94378893b14750a8e3d386e717c5037e51d87a717c61d845cf82a317b22b3c4aa888d21ae502c5ba8b4d179e0e0406f460591361c2487d938505d20d2497b86048f4f310c51d479d8d9e1bc49a844af8de2215c2644399922a0a8a1c5d4451fb6117450442a394762f6c1518b3a870b0b9c120942285470a8c7a48b1e854712bc5ef802317c228ec12c82a3219e0e749f4860b17ba173c1cc8b9f070a1b8c7719429281e44b42f742a385462f942578bdf0c9e008c5f086f114762dd4005838b159e3cec7708397173d12be0118be105462f949f78b75159e1b947dc90f1173e1f9c58f42a394760a86011888d042f002c8b241b987520e0c3ce875310fe224478d40df886e197c05c90f704860e940b582a10f4e1fa43f5885301be3e0440687a9095e0a8c9db90a70372085c206896a8fdb0e941d58a36841b241410647d98af6173c5c647cf93fe1f64500853913f91dce66584548e6f35f40c58e5c8e2b0d24006439187221f3a1adc35b16e514de31d874282fb14dc37287450c92182c799837d2052280c294851b0a1e1d241ce90fb0e2a1cdc0be8ad117422c845f48bed16ee2fc41d4898a82fb143c28d852920521b94799837d0e8a192429b8749073a280c30590fb0e2a05d40be87370ee621cc3f647738a1e146c29490290dca3ccc1be87450c9214dc3a4839d1406182c87d871502ea05f439b8773014a1fb66ab9441031215c446a8d4c8ee72ab45898b310bd60ea444547378e6e15045d28baf22462eaa0bed2e30ee62c3405a911d02f91cde2a087370d462b648918ad48e6f1cdc5be8be5181a2ffc17384ad0dea331a38ac7ed0e2a15045d447158e2a150456b47158d461c523f6cc3b15c62ee45f58b2f170a212c61745378dca1d1430590fb0a3614a462d86e51e660df4501853718c22a6c4eb864f0e9228cc3f68a7698c314dc3728f3306fa40a4501850f0e9231ec6308a7498f7448c639ca7113a21a8c51645378a3614a462d86e51e660df45518a4b0e920e745108a3714da29ec25684350a6e16ec51b4c61953e27543518a3098b7185453686f51545313e6348f6711e931264c380dd243a35d2282c155029e141261bcf2f202633ea358c6b10d82133a60fc64f18f5227644e8cb885d7035c22882ea8a5f16ec51b852f177d30069338eda918323047324bfb85ae3f6c1078ca497eb4a8c6504b7f96fe3182480d1911f3d179e31f902d0bb23f542f38900937333bc4dc845d16dd2f9e31d863916412f2e8b18a72976f18bc31e89f08aab059c2aa437182ce0dc25c7d35510bd2dfe83785c296e70b741dc4b7181d6413a284c3b106e5005600a85088d8b005436244e5802a1392143c015050d2d0e00a934a850300541404271802a09c258cc01516fd2c3e00a90668be300542f8458b802a162a38ec0150e392bb600a8c5a95d700549c64acd802a49a2269c01509a52b2600a931e9583005456646db802a1b6a3dec0150f7920a600a88288b3f00542cf426f802a09ba22ac01508a9232600a88c888d30054234426d802a09b2149c01505252aee00a9296812b005404a4ab9802a497a528c01517e9282600a8fd093f7005496149ef802a4ada4dcc0152579027600a809c932b00548794993802a464a4c6c015240101d600a80748e37005438d44c3802a130a4bec015223d21ee00a887a92db00547be4627802a189a365c0150d9525a631693de928b0054627435986ae0d6448249438576466249fc3e9276d014e0998052901f07e438790188907120c40749138c5a18e4522490f8cba23367f791988d1f184c30d868e87230e241c88b1891070e4c441489d968627841c189de90e3289c1c18a1090970ea401947cf97960e1459c464d8de61932359c105222114be0b3852e861b00540ab830d0e3916662cc8ff28d3722048cc464d8c9a4e820ecc1d90421186630990b68c2b1bc488c460d8cd614322d3c64f0cb6295a13dc27b1bd916864ac8ce88b07058c30c4581885a25b223fc33d1371079e1cd81e6808b011423f4005882600120fac1f512850be639f82f88aff035c4664479994a212a18acc9915e105de31d869a815f067418a40618752168200ac06102ee00540ae80af1fb105de23c8177292911e6a2e8177015e1acc2bf85811a76169c64a4177815e018400a81771999) (ReplayFast.packedGroup 6 0x135c3dd8d7523b600ac1948e9f0092017c90f9467042a3afc4348e8480bf3a7c67e805f1892261c1478ca5228e4a1c451820108d23a140ea8bd480bb15bc75c80051c5a001c610805d0a9a047a003c0051c5a02bc96b8e51000e523475e856f0a9a017475c811fa556261a063c4b30e5501760028e2d291a135c0a7810b0ac215bc94a854d1d724aac4c08b87088e0172003c0af1d56045c01b850f000a38b42b08e6d0aea15e40c98003155e0a4c041811f000e031c91a87af067e209a057c1170a1e15843c787ad015e39b42ba81930526031a057ceab015e35d42b0879710324a2c75f87930f720014716814f01da04dc0f5842f1206255c10982351d3e3a14024830103ca27140f185871d6a096497441eb826e00147168eab015e35d42b0879710324a2c75f8793006e33f475c84190a2a135c8ed919100ae3f841fe897f0f6e0cbc4b641379d5602bc6ba827d1d7246444c340af8ac21e5c40c928b0f1e1eb43ca87df015202bc06c827d1cd902be75f819d000a38b42b080c7015e39b2063c003038102be2178903046a0a3474240a98f2e20643c9877f0a1e001471685611d7215e420c8447029e14541bc808989ae2c8a004c10b222100160028008801f26640e0400584fa3ae40028987082e031a002c56104fa003c0ef8ebb0ae604dc6ff80051d72106409f8e51020204a48088b2d0112111c0634089883214544128ffb170e11348a393631aea022401dc18d0151001675c8419027e394426b84db1d6e00ec6ba8417031a023422380a90ef21e043c1881703d612342488eb5089a004400283c525623afa01dc4db1d6e135c0aa8e51025203b49438dbb130e2cb401d8443016a02bc75a403b89b63adc26e84d7083204fc0aa80471a0211348428eb5096a23b475f82211d0a00ec113821b1d563a7c18983228077011c09f8221007610649148067172220543f9871309221fec1ed44e1805202c225ac08504260ffc1e2899a826f003c72881890272040413e8eb90ac2046c3c687930f061dfc0ef8ebb0ae6106480684d709b63adc0f58eb508860de46ba80ed250e261c09b884a83d7488c8428dbb130e113492741df8ada3af2057c9b10bba07aa007c27d1d7202bc6dd800f1d6a15840ef8dff098a130475d84e112ca35d4223857f12163ada0efc27d1d7202bc6dd813901fa12d2057c27d1d7215848c891ef255602646ba844d0f7e105c6ff813901fa02bc75b840d03bb111c0ce848d268e046a057d2ab08da3af2007c1dd1bfe03f409c827d1d72158427c800f232202bc6ba400f84fa3ae40ee8dff027203f427c84e7082600ec0238561130e123472088151026084c3c887f519c60f6c1eb82fb0b0e077c0078e8522fa07cc6ba802b222513e622692ab1b7612d602e81f1833a442494941dd84fa3ae427383d5008e15840aa810527f21bb475e856d22e63aec83e8965253612d409f91111aea36ec4c3857f1d6e07742268407103a157a0eec4130076123472088151026084c3fa8ffb07b602ac2c381dd04b207c474244e7888a01769ca8d748013139c73683990ac201746dd80d3001248e4728405d89f215ac75d8e6d25ba394402e80c689f315d40ab857689cf39b40df8e6d07323ae407085612471138656093f8837f0024728405d8292000c2b2839901b207043d6805d1d6a1e3c3d5879925ae37fc0df8e2d02023ffc92284d71d6e123e22f9084837f000c04192f709ae201204bc5650732000c4e7405d882a4652004d37d001201741cc809682af15ac75e40978006270c0df80971bfe055c92391171c5906fe0dd83be82af1bb467e84d7229238b427384f305d21b2a004c1bf1c5a3aec2b2814900ba4df41cc80030376227c4e785750af24b746dd80d303821eb43d88ffb0f1e00246ff8157012e20fc742910b1d7e13840788d7504ca51aa0dfcebb0aca01749be8399000606ec67e89c30dda273c2cf857480bb4df41cc800305f613ec6ff8141037e3aec2b2805d0f5a1ebc3c7900522ba38b461084d7099a427c3748515081e1e8c75b41bf837e11d606c80d310ae35d20dfc47509ae4df417d84fb1bfe05041cc8003037e1eac3cc8867111638b223ad2471c5a4df417d84fb1bfe000c68c8dff133e0e660dd81930332060c7588e51012e0f02001c003135506b675882fb060611d46268e84818f46446ba40039d7a223475d88991ca2000c2b48eb925ba031a001c88d1d76000c26b84fd1d6e0abc6ff80370526103c0258873035a016a149c0e101b2034c75c8d751ba236ea0d6c00309ee2264728889b19fa06b475583fd044e25fc75f87b7026226320d6c00309fe13dc27e81bb19fa167c19483270dda3acc74f81ad042a086c6dd8e851d7e1c742c98293077e479c03f826f209d0abe67e88288007000c75c80c708ca456486b855e810710542078eb51d6e00be1e591328007226c09a888d000600a40178083018f36ec0d68eb281073aec20c856901c2054475592f71bfe00dc03d8081010621cc67e9025018a031c339844d08da3adc783804b091e0abc197846909f2089c4bf8ebf0f6e16441cc85f489f303846ff80371ea64644280448f9d6e012c783828f1d761064040808319fa3a7c1fe876f091e1f0433a820111462f5474284f90bee16542c88975220647ca001c89b026a01ec0278eb3034e06b47288dbb0132)) (q (ReplayFast.packedGroup 6 0x1504477406f8e7e1152036c65103f901ae0da8e2080a3193c340404f90ea1322026c6f10bf5008611f8658803f008400f81e500a205e4026804f052e227a028c06b00e201b403781e503be237c4e98959069222c447388b500a201341db83b305620d7c3e788cf074e0c1c7a488a483cb077c3a488de83c7013402788d10b7d077e463853f1175077631d877723a905c68b7909f099a140c37487a28223044417b817083ab1bc48e684c8837f2b8c57285cf15c106b632e9366834b1944219848108ad06567c58b9907e620220c9c5491505062e3f488950d4905be3398f9c82af435c3e74151854229ba0a3c223044e19fa0a0ca750a72291209bce75034a3972099c13314c2008c4e98a83150e28fc09b83971f720d7c540892b14f904de09989d30ab205d42ed4133815e1cec01189d3150e294422a8a150dca43c44f58a2b150604cc0e28641150104ce4e98a8707522944515411f85022baa03ac4b300e9045e28f807881df1b841a790b30fba2bb2057cad3139e150456f40a98e1e3fdc1078f070cda082c12983fb1212241c0999100812f10d4252408f83063ffa044c6af099501ee4c7811a808b24d4332871e800b11ac8424003800639b40228e2d00f6001472881b11d65001675e80031cda011471680971d6e00140448dbb009a039c8c892ab25ba02648f78d75089a3ae420b87bf081a111c6ff8139033a07748c287db0ac63ad41098ebb02ba49b2044c07b000639b402280891c59001603d80031cda0114716800501fa37fc02a80e7011d025e03d80031cda011471686c7011f36ec044c1b51d6501ee0018e6d008a38b40448ebb027e011c002807b1bfe055467080551fb235d406780e71d7200d46dd8419011e3ac41d98eab012e4fe40938e51005a03ec3d288d3068a11344c0879f1d7e10041fe872c812f0bec18b8688811f00140018e6d00f637fc6708d75011e062ca448e50811f00140018e6d00f637fc0448ebb02aa3f6475c8563139d01ee0018e6d000a42940448ebb008a38b403d8eb1011e35d40cd89cf012e02a417d82ff1d564ea47ab80cf01ce36ec04582db1d3e074c8fe81ad180a4abc87d81948153045c4e1914916ca14444eb408f80f63ac40018e6d000a011471688db1d5603f446980ef0f3501ee0018e6d008a38b407e8037000a42940448ebb07663aac1a288d312b23afc3d0879b0f3e1f7c3c7828d1d0a023c03d81ef006e000c7368005076601144ac80891d7638b407e8eab068a3afc469879f0f421f7c1468e85011e3f248528d7501523ae408f80af1b75047e0018e6d008a38b407e8eab1d66234c3cf8789022e001404580d105b649ac17a8e9f089a0a3c0e984a70a1a1a0c2d89381063e47da054c0031cda0ecc0228eab1c5a03f475988d30f421f7c1468e850f3e1e243cd878f0fe2022475d83451d7e00dc09f8047083203747f083fd03a602a46dd91531ca247bc14783ad06c205d2054c08b24920bd475b828f0521023e3c480031cda00147e490a5008a38b40448ebb027e011c7ec81cf1f1a3ae406780e71aea10646dd8fe10116492417a83fd1d6e0a3c0e982908113000c736815d000a023c0448003076639b2044c0031cda05740028089011f3ac47ec81cf1d7203b46ba81a1088e271a044c0031cda00147e48089000639b40ae8045000a2564043928301ce03d46ba8dbb1d72111c75e8c75011e452c226898109d21572047c0031cda0114002818d033a0d0c7288dff23424fe2044c0031cda00148524003837e11d400180050732273c0448ebb0152131475a8003000a26f40478ebd085a51fc2ac811f00f212ac4168c8915ad047e001800513f1023e75e80891d7602a42628eb50732047c6dd808f10e6000c26b84ed09d238b475b8101025a05bc1e3840b0f3614e4831411f8152047c75c80891d7621cc0018399137a1ea46ba84c5228e3ad4226841308861eca08fc0891d76001421680afa5763af2054cdff00062e9a04bc28318fd02260028096810716b4235917080bf1e3c3d689ac80bb109414885b3116d011600280451d7203d42c24045800a16141578dff01060ecc75581431d66017c728847d006e053c002807f01ce03b402e8dbb0d2635d413181b32296273c4e484450916122475a89d5008a1264332897f0b2e3242041c05f1ca23ac4759836307760abc6ff81871e2e0c9c195814f19fa0c844c98abb1d79017e1578dff029e001464f8d750b0a039c6dd805f1d560ca41d98f571d3e0ac4758829d03361f3a02fc14f000a327c6ba858501ce429406e9077291a0abc6ff833d00ae00dc67e8ebd1056017c75d8e8512fe1064429405f82ea1b148e581d680bb11344c08ebd252a13f462b40078506301461387e0800b001c0028ebb028a01746ff4005800e077c73681471d56001471681411bfe33f455c400780be39b40df80071d76055c02f8e6d0006001c75d80051c5a158475c85770f5213b46ba8083089a054c09a9147005a499c4c0408380be39b41cc80031d7232dc3d587830ac21ea46ba80e12262215a02fc00703be3aea003c0051c5a001c1578dfe80bb00141578e2c800f143c0028e2d0ac2045c003815100ba39b42ba85790326000c1498083244a490407f808880bb3af40028e2d000e00dc2b08cfd0ade167c75c841900ba39440c492d701fe48dc3c6878f0152) (ReplayFast.packedGroup 6 0xaa426d8dc30b7e1e2a055c0191dbe052c19e8415004a00b40e982ab0462342414691fd03e6096413a826d0b0e35ec0898edd08920f6c3fa877d015611746e141139af638243db8d09088a03c472b811302ea3c7c8d9404980920edc0018265052a3b5a078cae922a502562598170808b03c42138045126a1ac404a41fd847207f20f6c2a9259d055e2e087ca826704cc62941178dfe177c394404f8412013c0c5811702ae07b412282d18a7e29ea122c209009e062c08b815703da14fc53b82450f9e0b444b485c10b922f2a168c2d114ed091602782090316045c0ab81ed0a7e29dc12282d190be3c2c93042458a7e18bc45e8969205e29c42e089e9065a472c50987cd145107b621986510c5e2a945508a790de24dcc0288895101a210422b867d03b61f3c14c887d1a22207a0edc5c10b92076a0c0c6dd2809055e48a818b18a5045e0ab81172181055e0ab818b06162a820abd165009e10cc104867502ae127c2a781ed0a7e297c0c0881d14e5055e0ab9165009e082414781ed0a8a340c2a780a3017209120f6d1650316013c219820907ca07b42a7881d05a10f960c589ba85a32a5c0c08a6a831746c41be8023009e10cc328820913a60e5c1cf839d205208540c589e1141611ac516418b8866194431782d1014619441d487210bfe33ac0c542d18e7227dc5108a91048215ec3ba8cfa842b28cc4f9819515462a3439c82411e1a1fa49c880a2809f306452d82d11832296c10483fb14ba102c512804f13ca08543e783a70e423e4c5294215809e27941fd8a5d1832296c104862f07ca4f7c4318f97073e0b3c9b483fd08f1013e1fd840b144a297410a82090c5e013c3e783e5190a4f7a027c3a70582013a205cc190e92296a1fec1f9267e29521fdcc1913a6296a10acc1914b6193c10a43e58b8217248b18a54841308242408c1885a3008c52c42098902296c5278209141e0b443a48a251e9227941bf835b8d46028a168c481042b274c52e420989021b9c52d41ed82662a120edd163152d0696279870328f901c60d28a6700e2198c53641a583da1f3c0ed8a6100e229b40d2940b149907b603890d714d9076e1fe846900e301c45338a0314d601c45338a2701be07b4531857b0daa076c3e7820913ce0e1c29b8887109a0b5c10a83551eaa0eec53283a307ca120a10ac2d704820e1c29b8887106a2934442883914d2185420b865514ca46341298214841301c453380df03b61f3c16886430cce07b49e28b6f262608141049191073607cc1fd41db8c7201c45338a2712de1f344f38a1103b629a41ad83370a8a29820edc639144e1f34508896f13ce0e9c0f68a630daa091c435889503b6405c9ea843f0b1d07b60388a6703da197432a87cf21a629920f6c63900e2299c513840b0b8217942ec8a690c2a299423a87cf12de1f344f381ed142111d631c841713ce4e949e28a1103f2467c8eb85a8882f18e41c3925c881718fc205901f0f9d102e4b787cd13ce0cb4508407180e22844513840b0f9e105c53589390f86008c30a441780e2102c3e78a270c5a21c43bb440b882e102c53444178c9e1bc423a8a27082e122450886d301460ea440881c50fc629ac4f3833d073e4ab2244c47500e3289c32786e700e229ac4f384018802028a23ac4752396279a23ad0ab14221d24535862d183d11ae36985cf03c21632234c9d314d9069605180b9144e0e942348a6b13a6008c5368a690992225440681a501bd11a651380a30c5a297c216c3a5086e05ac7a886a70d3a1a84354932e882f17042e4916314c901c62058a690e9e316c1cd82e92392298c31584170b9e01c2205c40b122a298220bc6e714d618b417d864f0e9e22fc4618a6918b6173c43589690cfe076c07187330ff6106435d440b81be14e452f4401875205da1feca6b0a76297a1fdc2d104924dd209ad1630e1a4bfc1878fc726664cdc4b68134813f0e5404f43f9a0ee0cca1f9cb470f9e15045a243ad8a861f3a1ccc2e70fa10c36310830c86f319248c88aa8846715342814229845208ca18ec2e90dda4bdc18e8acc86bb514466b42459baa446c4239069136d08361a4938506621c3c97b41fb8dee0e9c88688951082213431687cd0d9e1724326933f18aa07543f181fb058a103c486401b80361984122807d0419006e330849b00350d66300860486a723ec16d8690869f29244e98a4a868b1b4c3788af48657186c30980eb10f50c9e1aa87030e520c9c44b873f2182147c38d8134864f0d543818b9286470b5c7ed8697125a3292051c0a318890c3632e8fca842b3c1c8da83f90429028e01180a314062752051c9d7014640a44e840a3863e276c37389c31e921bbc4df40738e02028c03941118222271a051c4b30dbe2d0418680a2863f271c4e989d9022314fc4e6401f803e0442054c01f01510c1e00f852c85f3007c29542f7803e1f9a17ac01f0bcd0bbe00f8358841b007c10640f7803e03da16dc01f12ed0b5600f85f0848b007c12242af803e17a2150c01f27590a4e00f8352851b007c177427d803e125a131c01f05f1006600f80188443007c8214215803e241a107c01f1209082e00f8f8c8403007c47f41fd803e3f920f7c01f097107ae00f82d483cb007c47c41e3803e23da018c01f0061021e00f808683bf007c1ae417993f605ca038c93310c5007e0f1801f11e6))) (q (q (ReplayFast.packedGroup 6 0x257490f8ed9042610a4043408fa8de370a034c011187e017c0ae807b1dba073c07380cf011e370a02fc07b1dba012471880111c1203f409c8e6f01c201a44058c8b00bd033e0ba90a30ab101a60248e310022382473780e101fa04e4034805f017b06ac76b406980224644034405f80be046a055caf1134d029e01b921f1fc2002c3c99284811f012471880111c1203f409c84d709d204b476d879f081a0baa03dc07b290639ba03dc07b1cae069c0088c3e811b0124718801119ee382203dc01100f6520c645407b9dc24b74024948b1016018e0088e090092345c718403b885e0912008c06300223b746578ee0802300ec03180491c6201ec72b808d019e03cc07380ed0006370c6bd81af00223b7c09f8419014e11342288edb210a3b64047879b0f3e3fec3c4872d24420afc4e0408f80f6395c046806301ce370c0088edf009238c409f808e814f01244c28e30802301ec72b8063011a039c07686931af6370c23e803b009238c42628ed91306463c0c6844d08a2004476d83c524cd0236046806302aa3b842b681ce811f04040d7812a811b3b7c20c80491c6204fc03d8e5708fa018c0aa804705e602346bd8035031a111c06e92750efa1e048028771102e084c24880870a2a146426d85d51db61094771408d80f646c472b80491c6246446e181af1736028a03dc10500c61bac9fc403b80c601ec053803b27f21bb483e403b9dc2395c03d8ed9014e3b7c20a80491c6204fc26b8063011a158428a808f104a35ec7fd803a811b395c0248e31020201ec76c80a71dbe105426b806302aa023414e9010814f131c799851b18a501ee2628ee1009238c476f813f09ae018c023807b1af600d405385610ade3b7420c80dd16d614540a48825076e3fec001803b043a395c41f8e8c814f01ec6bd84d700c602ac05380ae81573b7c0248e31015602f472b80d383623b5a05ec035009238c409f8063008e4fe46578edd049e03745b58003029208741898e8c8157018c053ccaf05e5023603180491c6206bc02a80e71b8500ee046856f1dba111c06e803a80f73b7c03d80a7011f023c26b80491c622f5c8088e5701f6444a053c06302aa158414e408f809238c48c88dc312ca213a03dc06301da05542048419083a103c08180871dba3b8c76d87610ade178c49a406391523b840248e311cde04ec2b0804b00c635ec1e9807b098a15ac76c8edd08264654932407b9cde012c2b080491c6204ec76f857908fa01ec96e8e570346023c3bd84d709b6112476d808b891e3b6203dc0491c6239bc09d8d071a0a370c4058927011607043d587ad0f063fec05e9291014e10cc32f844b047e18243ad8453081e136c40240639cde012c2b080491c6204ec0318edd0af2131428d8ed90826110c4b28e570c2e068c3d9807b089a0f141e38c0080f7104c1eb87f90f5a071a031c06318de395a031ce6f009615840248e31030648e2025c0d901a608246bd40499dc23424031814f021e0124761829b052a01ec2b68929247a382401680fb021a050c8af8edb009605c476e840d015606946bd80ed0b0902ae76182190446089c10f81491d463ac47718e8d01563b620d2c0dd243d05c6276947d034a1c6c394407b80c601ec0b88d7b01a2037406d8dc31dba3ac423282ad0ade333a0b8c07b05360a54031814f055646442b78dc301ae3b7203dcedf1a1205c46bd88290536395c70480ff00923b0c0a5829503e63b6c025840f243e088c10f81491d623a3476c8c9d0b0e01ea0f9c29b1cae03fc03180ed00923b0c0a58295029e4a1c1328057243e084c11388ed1dc505c60248ec31dbe052c14d82951cae018c0a781f31db613f4132929525ee00b407d8e0922663b7407884451db205c40a4921e83e701247618edf0296103c01a804b03e63f843c9829b1cae34248a988291c1107ce14d8e57011a0a540248ec300c6053c111822702923ac477181f304023b72155c133053b3f64179429b8216330c0ba40499a12167c35b8049052a042c0ba914d06e50a566848829187d01260248dc300c63b5c1948ea3053a1f3c1db82b08093018c68480e7232216144148d7b18e215bc2b68e09076e3b7476f8419088e051402480f10a9a523472b41f3932e3b62024c0031af6036c03180e71a12167c37680cb26c6001c0138c4d0652012475141a7834e028a031ce6f00c60ef46108e57034e0a5405141a7834e3b5a0a4cec3043e07cc7464063852a39bc14d84d709da13f476d804b1dbe103c1558e09006e39bc76f81490aca018c02d42ab9a1220a214dc0e101b2034c76e8d7b1ba2370a14acd0910522bc46608bf8851b1c4417d800a84cb106408191331db9091609f84db1db23b8c2088035008e0914758828d0536481c3fb87f310020fbc30e85a30b4a17342268ea304ca019a146c0471dc63b6426d813f048a3ac42878411006a0a3440088230a2e4d742e9876501b20edc737428d848a3ac4208803507de18742d185a50b8a171c2268ea3220a099690780d11b850916208803501b608943b68765220a1fe4400829b0b8a0fba104d1911b8507ce7618d090432088c1138ea31d621ef477141718096015c9118eda822709dc2c894288207103c20a8edb07963b62055c10301560edc761410380323b7c07987b7046234240aa8103020a04247f482011c62395c8d98edb1dba) (ReplayFast.packedGroup 6 0x37600680f3076e023c1da805521c2429406c800f09760b3c0ba806881b347d478f843881a74f9c55140bd87520eac1f9408f81e600342c2408d876a0d7c01192e480cb0ed4878874705c501167628ee90e263bb200dc6e907ba49f4970400d808a03741da91b1011a006c006806502ea0044034c1150179011606e83b52362023448a801b001a01941db80a30f9e1fb4069823100d20bdc0eb840905ba09d413b808f1a2a47bc88d89ef0c1a0112069c08d003601943e780a30fda03741da83b701a6036206ec00d00ca072c1db8c47024e187c5b686b9066204248d940d9811a006c03287cf01461fb41da91b1122a003415e88ab032a287c4578a0b1442091c121865d112a003c74981771f021e9c14f82dd03fe07ec50d40d3932223f2068ca1b032a28848d18a16811b01940e583b70e7a1804384808d0456187c05586da819f1e9c00840bd9cba061c705408d8e120232055c6af10c1006e03281cb076a0edc7da82f106ea006c171936107f2187a00dc3b51e5a184c178837523ea01940e583b705be006c055936b066502ae83b870d2611029e6be819b1c15023e05187cf0fda003c7628d7d1c16373c02b8a1d172e2d2c01a82ff028603442648653143e48ec44a862d1082051a046c601103a347c63a4069801a01940e583b5076e1c3c38687090a1a0cc483b91db1e2e00ac9738275157a011605187cf0fda003c7628ea51cba35f4705821905fe0112006c3b7076a003403486ed00ca072c07986e3041a08c44c481d30a4e1c5483e92f6811709e41b88165177501a65c08466801b0ed41db90e101e6072c0fe83b700d2079420f82d9076a019426086ed03ce08340068211050e0cbc66a406981e6072c034808b16f60832045c069076a0f743718f6b041901a61da83b7063229fc17683dd05ed0196167808b076a01a497c82d7011e0194046800f12a2517c0e581eb0a4e1bb416980f3076e029c83e84cd01124bdc95440a799660af40fe89b107ba16f446b89a50b31023e1ac806880cb072c0f5852701160ed403492f9059e0edc0468065072206840c7808f24e24a941ec408f8a4e4be437680f303fa41f4266817517364bdc88e81c8811b072c0f5852701e60edca06872f03fa0222045c3b5236101a61da91b100d1020e58b8b0880f712a40ca4069859e0ed40328f1f0f4d01961da801080c70e7435a405d8aaa4f345dc404b928e05a40b28aac80931c04398404581fe06148c3403b8432074417e83ed09a9004601d800f009639ba007c03b001e00440248dc301ae034476e8d7b1dc215bc02284cc8093464401d8d7b01ba3b7477084650ade3f2495c403b80ba15840248e310022382407e81390076046c08e82fb1dc2002c03184d70aad00ee0078edf009238c403184db1db6135c01d8edd1dc210640088e09027200dc0238d090f263f840328ec30672086411182271d1a3a8c7588ee303a616cc148808302263c14152862680cb012471880470022382401b8139001e3b7c01d8edd08321e4c7f0821300c6136c76d84d700ba3b84034904080c7012471880111c1233d40248e310022382409c80fd001e3b7c02e856100763b7420c8ee10236047417d800b0e22018c28b403b8076012471880111c1201944058c8b1a2d019602e856100ca01ec76d842124b501ee032803b00ba15840078edf009238c426d807b01ea3f24250407b802238240248e311016322c4d04065807601240078edf1c6201ec76d84db089a370c0088e09011606f440580f51dc201742b080fd0272011c04680651db2187440188010f1e208c08d811d051a145a046c037220a1c44053408b801e3b7c2078edb00f7117c770403b80763b82032c427011900ee02e8561001e3b7c01d840908324aec76e403b80ba003c0458edb00763b748208065013247bc0ba8fb3003e41aa032c0e7001e3b7c0248e3109b600447048139006e395c8c88d7b00ca023c2158ee3129a01ec0a4408f80ca004470480491c62023407e8139008e061490f408d842605240ad80868077003c76f80491c6215842329147257635ec213803a811701742b0808b08424aea045c05d001e0bca032c0491c62004470481391db21114078405d802201740558c3f272a312a031c12f10450176046800f1dbe012471880111c1203f409c804709ae3b8426d8edb02361e4c02e924d138a022c76e405d809238c40088e0901fa04e408d87971032003c76f84db1db63b8426b8d0900ca146438880631cde023c761935d044608642128eb11d460f4402e8b03054a1392047c21300d301a4771807b844a0edc758406982b6012471880111c1203f409c82db084a3b74462820b011d018e0248e310022382407e80692449003e0248e310022382409c805f0ac2018c737804b00f6003c03180ab8022322a03dc0631cde01a602480bd1c61018e02f856d1dc1017e770807b1dba012471880111c1203f409c805f00d2018c0ae91ef193e023e6e181f11af5018e0248e311cde02f40088c8b00c501a60248e310022382472b8069015639ba034ce57002238240ae806900c6327c63b40698092034c718405f809238c402f815d00d2033c72b81af011d033e02f815d0022327c6bd8c4b009238c40088e0901fa04e408d87930ffa01ec76e80dd02ba011c0f880ce80d301a405140cf9b86039c3638edb081a)) (q (ReplayFast.packedGroup 6 0x417402a882920da4fe42df80252322001c062405586920ecc065814700220d5400681cd06a205240a88a1d1a2a000c149840901460cf470583050276001c0348d7d180a1f3c5cb807b173a19741618dcf06521c6405c872300a904ee051800d232205d409d415186a2028c1bc803d229e04ea0a4d1b1019d051e00883510692472c796810312c2050e70583031d2503961a480a3076600340ad80110286472c78f874901ca03420a1c0110692032c1a8835501460cf43f687cf028646c43d38b9720ba2874089936904920ea4369801320e628ba0a1c20f056a199c12680ce827716fc194813985622e743e74137878604da097c82912f504b6096803315b104b62a18afa822b056c08a412b9a9a0c046b64123831a06246a641218e1e449419a41158766016408a811da54a024c3f5411580b24fe41d98c4a80b301641d9811480270ac400982b2822b03b40588025024e30fa02cc3b300b20042034c3b3180a4ebc16d92fc80b30ecc78b806900b20d44006811d180a00f487d81150e6d04761d98f1702390166006811300b21d2c3d3406987663c5c006811700d2044c08ed1b10f4d01a607381cf023a045c1d980c5004a049c78b91b100d1047686b87091f12446a08bc3b30021044e12482890c1e001a087c91719622a6a086ca671836150c6114109879e1332083c9a51e8a2a6a081c4fb20da041c1ba4085a3ea070a007c00f001a0214084810f02060214006810d02b231a4a108c4e821b0434087c2dd1bd9042617c87068207021400682dd062a05640f191dd0a4e314a042c2dd05c2003c00681030e0e15e424d92e3021a0a841de82df001a003c08187070af2083c16e868b25c61a1c086810902420e4c0429440821b0034a1c4109801a003c08187070af2126c17082a1077a0b7c006800f02061c1c2bc820f0246280c34382dd25c61a2c1d1873f02f25102081c00d0aea2be416b82dd05c2040c0848393135e02bc0ba8b7f035220a2084caf90aea02bc5bf8c47135d040e00685751151040608288f081fb148428e81e281e739940c48e1681e305d41ca92a481df38540ce81891b0a4a9473140e1866e15e424e849b03bd014e012802b0e1e014a06dc0e301b6360a06ed43d152103564d181328197284c0648a0d009e286c29f80ca8193032450580d50e92287a064c9a3141a04cc0708a1f01ba286c3178a13086a0324510864f0e6a008c7a49029032a277c50b824112561f64508847d2791038629f8a1281bb280c50f80d5942614fc50640cb9406287a064c7090cc6286c4e98a1f0c5a142c0518a0f0e9e22043e78a13085a282c1938195144203242e4881d1431032651081950e1243ec976869b0c960df43a491cb143e19a44ef40b39492013c54e40618396073400682af0d2d00ce7a486e7006606ec03080330376026e04d944080871b94373873b161e010c213808880c34c0c58d40338dce40a42a385410046280c8d8837d072e00cc059806102a230aa059caad157e2b0c57081bf014a0904874903504d5018637287450c1605f403080b3236200cc50185410dce40a406490fb166903261cb817506fa008c05280c9170606545b48b8b0b9e05946aa881d0bdd03260528175019230cc5da85510e7209040658165181e1fa462f86512649032605280b517762efc2e790d727320fca05ac24101961dac13540b380661b943a2860b1406150487d8c3a806746c41cb8a0300461b9c814817500664b8c05a8b0d016603b46f18c6b00fe31b40148f6108860f7c02e8e46806700cc37287450c1646c41cb837d1406008c2a086e7205203245568abf15c206fc05281e11b1221146b640c98de215040648b2f16262c1432783988193150405280c901aa30bc5c181c517690356052817501aa01746ab40d58de2193c2da8fa481930ea405e8bb516d207d46164033a3620e5c01185410dce40a40ca8bbb166230c401983a915c9026e8d8839702e9010e3738127005a12dc0214061a5c602d407685788093430406a809b0092003c331832706aa1c0c077864301c23f0c1f987cf01ba147c03085331a3e0322030c0af16ba2cfc5ad8b510caa0182077c0d5064e03c206ac09b0dda473c06a409b8fba4bac19383550e06008c077808d0746440c04d87e480930d54024811701e501262b0800f0c863f0c1aa8049078103ce19380d501e3008c067c3a3019d035617480d50a1a2162024c643001e0d5406e804881df1f744dc40e186aa003c14786431f8603740708337009303240a787031a3e073c02480ed03b202aa070c00f204d03761aa87030bda1ca206cc3550119035638180ee81a31d7c640403d874200f2042c8e915d5006e042801a81970dfc1c240bf92320bd2053c15d0a09026e0ac858a811f188c195408d877600341de407b984e0a2a032c709192d015606a80be801f0d543818306801b003c00680f3076e073c852814f18e9003e1da800f001a03cc1db82bd011e01ec30f8b6d0d720cc406c8ccd00aa028ca0290e1014e16fc15480cb2462031403287cf0cd610ec04d87a70fda09b44b982dd011a0342053c3b7076a023c30f80d902e9023676282fd1d2501ee079800d00aa33348528fc9011e0ed400783b716da0cc487080d9280a03741af874d0e8e43d4032808d04f6020c3da807b061e0f64053819b1b1a38646ef81b515dd) (ReplayFast.packedGroup 6 0x2d6442e870f03ae04ac0528bee80e7008c02381750a9a0074609854f188202240b190b9072642ac61e801116b21bc40cc81b6803b011c4748455008e23a4039801d0a9a0404084804702ea0324008839517ce4972084c0230cb62f42080c54b0a9e2fc2064d1cb10dd011e0118b9b0192153426b8561020251042b7856d0212016c6ab8035008d016e0c681c8808f510405a8155001a000c06d8e631c4a39846ab8d9f0832011c09f81a126c60044012812707660c5c729897f00b5042605b85be8203451c2df40c98a9a158427e808b0ade022406488290e7e34c46658d270136059c0b29147201e2ec2064c08b001a000c27684d7140a30fc1d98cab016a451c064818903663632064c05701c6398c6f58e53006e05141118b6a816b048c6f5819d1aad026e665818d18f9022e25e812e8113008c5cd406382020252019cd871bb21d8c3c240238066008a010c63d004101660058eea80973efc0ab90ec808b15f432a892280871b4c50390e880672024324804302fa15e405a86e72052012c2f58749019200cc0228ad507522e92025c73b0dce05f437280430af2018c1ea8a03016a022c3a480c90496012c02c4063899a022458c405980662de2025c0591012192405a80c902ea012c0198e5d16220ea45554059940602d40a8808b01921bbc0ba80330aaa397456b83a91751010e372902902fa010c08484ce80871d1432486e7161a010c2b7809a808b03240e5817500b202340458045108a0034064825f00c632aa0b6c64f171e19f20a8ca0320521b9c04587491e9203240198beb17d22ddc5688b2102a22e82096c0a3025a2b920b4c16b06d9056e96f857882b30d240464149874a0fa405c8dc6828f52342314135959639ea08dc42f01ea021a07fcb4f16be10dc1f4893723d9020687f808110ed01ae2c18bf300d63672069d2f721c5026e04d80c8808705f42b9857502aa010a057c15f0e4a27b2011c7490dce02bc06481750046002c1cf8e650096034c6518e7b161a05fc6c340d3801a429488e800312be33140aa891e815f034c064853d015d034e06480af01a6151c5d040d3815e1b9c06480d307020042069c54716ed02be37380af17662e8c2a080c8815f03240ba8967016a02bc1d4802300163962064c0d30f9e032404580b50de203fc9f780cb0236278c3a482a31445046e59e80ff819203fc7a489e281ff0324522808b01fe173c52080d30f9e02d43a48a23074e07149f48a0c81ff022c05a80c9148a034c3e786f11e92278c1608631111e0e9c3a48a2281a71b9c06480d31fd6288a069c0a31e9240a404580cb01a6032405a83a9148a29044c589e281a7032405a93c10b823fac51190291e9229044f180a307524e1a064c6e5205203243a490f10c8202d40c5808b0b4e295c5458a31176e27c421980d2819302d404580230e761d2437391b11012280c06490f106fa18a407f8c730dde27841ad89e881ff2a2c4f88a75146210d4069865d0caa1f3c09a8a9281a709042bd86f10e6a3c5205ad0290e9205644e98a3701161b9c065815b0292062c011873b016a3d244fb40b5952215ec06982e70da61ce4472867506fe262c67d88ad028e02d423d88b30db220f416382c90f9e03fc1a0881b172a046c3c681350fde2a641d786f30c9a0f8c0b586ad07ce12c20adc6e50c8205644e98a9e82b300cc0a4c9d312821d240a489d3175d05264e9814882a305940a341499406022c3a0834f18121b9c5be8add02ca051c7a48b26828f0b9c67d824106fe4e2205ac7c7202e15ec120837f1e3a43a4133826b0cee11049e7408b80461d2437391b1205206541be81490066051c0458bab17fa2b643e9819d016905260118a03153640a437387490dca43c44e98a471546193c53b84350429051e0118f4900662c9209dc94f0265045e8fe8cb481cb009493c4083801a000a03dc08d05de22a2034c559092a157a02ac23b063500f61a5834d010d009e8c882968037006c1d991dd003600341a480cb0da60ecc1af8003067a0d4402a864f004e00f488e88e30bd6173c585403d8e76192401e92c701da2b22013c3b306be07dc2eb803d004e49ea02ac01b06920ecc00887491e62020a00dc35102b6003419e807b07660d248e5801101961b4c0348b9700360a4c10580f50146044c05e8116803701ec8e583b300220d24006835100d22e5c32780cb0da60cf458a86f100f6472c02a8a35076600441a4800d06a201a45cb80cb0da60cf400d80e5151e191c89b81db0f9e0e9c2c4842720bd03962e787fb0606386200dc07b2396015451a83b300220d24006835100d22e5c19e906d27f200ac00d924b0f92173c1b18e6680ab015403d91cb076600441a4800d06a201a45cb80cb0da604cc19e80e5028e0a4c836813b0056006c0a440698766000c0ad83530c8601a4142820b06ba178433286670a1a1f3c84b8704828f1bc402a807b23960d2406583b300220e0c19086d3001a04cc19e80e5052604ec0a38427241605260b6924a828f032c1c183210eba0c0c3fd924b07ba482a09dc64f1629045e2c485c10fc5039632780cb0da603b407a80a3022602f477385630e3101ee08b800d00060d441be834901961e9c0a38f2d1e2e040c78f896123de1f3ca1f8299060636ba02ac74f000f03941a480cb014607341d9800d002234540a3814902a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc444780818752028a03fc37d02b101e63a9889107061a947fc8f1a80b727a40ce853f13c5015e8e5800513e606942a18c1c800b096433a80570582016c002812d00f20054001800d0be601fc2e892cf126101fe87f808a80f304b402b82c100060034460802da59e1d8a002c05b000a00b40c98164805b016c02b82590c6200b40f080790eee04b4351817e80f3016c3c3802d80b6015c60a812d0756016402b805b182a04b41d58079005a00547754079825a0eac0ca865326ce3e6444a87c72772068a02dc057000a2a8c09681a712de3e640ca8c151465015e0b387cf0a862d5a002c005038d00b633c8a688047435c002c663005a008c5718023005a2074300940b00ae306c5aa8c3507d202e487d916500b6446c2b780b10009016e02d840502b5016e6e98e77108e41a44e54057804600b4a058c10804700b440e86012816015c384805b00fe008c03c812e8047008c08d8543152501fe1d6812a8047008c05c86fb07d2339437e81f9025209a202dc02d02ae150c18f4057805a2074300940b00ae016c2a1811080b7502c300881d005a015c02d80798a7e2f4a02dd40b0c0220740168057086e016c1f98b5f123a2d4c490816b0cae208437d84ad01fe0fa467290cb0836086c4198831106e1da440687571f1e222422c84df09c609fc05b80d7027e04a416580830ba1016ea058601103a00b402b80b900b614fc03f405b874a05ac6e790691cb9015e0ab812f02a204ac08d8123086e24fc7f690ca800b2ee45718b551822015c1d280b9000a37246e2844317d5015e5dc8c1b15c62d546088149186900de5dc82e7170900b6016860100f20c7c02b80370aea0204a204037a1f200b40068003063e016ca05860100f200dc40e80bb012a50fc0c48e5d0532367a05dc3f315662adc55a88eb01762ac202dc02d00b60c7a02bc0df00ad02063008079010215e406480df816205d2064c60100f202042bc80c901be009404ac81d0c024bdc04a806481bf00a461f40c9805a028a040c02d0ade015c2b7831f005225ea02bc60100f200b402b81750af20c7c645943906de436498c40578c0200b440e92f712ca05d4384930d063e0f4c1b78462805b180403c940b006e00b409b85d102ea18046108709103a02041b5402d8c0201e405891650ade1c24a05803700ae207439e8175001a16fc00188290db6476c35b802d005603ec20380c907660ccc15c9457042612fc3ae8ac50cf61f3c0a282c5243d032661f808d045a04e2058c709103a180498682f1028e43e2056ca75030a14fc52240a783ce41a41bd407f974203242a18a2280d70be42bc4039807201fc0aa8c67039a14d201cc1c70a52071c2b8856d0072131400692f700d6260c001818701be291c45c86cf0dea029c4898a4500f2001c5258ecf0c9e3bc477d8d871c7a477c2098261027a02b2053c4c5038e15c40358983001a15b401c815509de1a5c47d8087046a50ec9ba89e280d700e40e380a325ee15c42b689650162029c8a3806a8163108c270840307fe464423b92db0cd62b22053d19108e502264d48170807300e402dc08d0692045201cc03925ee029c666856d2322022402d8e64812b0c4408a4025816a25ec07680b1004a46440e0809523b6029a04ac029002a146c04a402980524bdc8c880a78b7e0222014c51b002a04342ba80f525c644fc05380b10052009409386ed20fa109c64d8087065a08e41cd91ac83e702d404d882883e32db41988bc109a107a608a800683cf094406641e58862057c043410d802a15ca011c0230219033e01180ce8167008c05941e180460e420efc0230f4d076e01188d681a3008c06841d9804641720e9c023154d07460118cb2839f008c58341c78046314a0e2c0231439070e0118b368383008c25141bf80460d1a0dec02317ed06ee0118bcc836f008c58e41af80464caa0d4c02311b1069e0118aa0834b008c59c41a38046302a0cfc02314f1067601189f48337008c5354199804628d20cbc023152d062e0118a5a830f008c524418580462a720c1c02311b905fe0118c3c82fb008c573417980462ef20b8c0231549059e0118b6682cb008c62c415780462bda0a8c023184504be0118c168257008c5b1412380462f1a08ec0231871046e0118c508213008c1d1410180462e22078c023180d03be0118ada8193008c5d640ab80462c02052c0231655024e0118a8e80e70e6c87180730c360e6c1898b7302aa3384868937080e70e6c0f490e300e6055497e811b19ad01ce16e83490771011e0828172807350849fc4037a00e446c2bc401d85e20cd200ac54d0ac2011c4748089003a01cc2b7856d002a00dc66088c9189500de00a807300224aac0ba8541034204740cf8d3f1a9e360c6c293f902aa15fc259825d22e616bc6c0401580e63ecc00a809319820ecc2d0401582ea0dbc03992ab00ae23a426b803709ee13fc46480150d96045400680ab19e60e5400191fd01de036c111803902962dac0cb4037a556015c0ba84d7014a065c1c9811519e611fc00683950006321c077822316d600dc01a8d4c814b23a422a93f880e7029426994390d66174200ec089008e1534039801d014a134c42185d125ba15e2052d1471982174200ec023003a01cc2a78c410112011c2a692ab022a0234011811527f22e240ba839501e22ccc2e58cf30756) (ReplayFast.packedGroup 6 0x284140400f815e071c16f800d05f215e410784950d0e1a2c16e800f05ae00bc092814d02121cfc04e8297014500be16b800f001a02bc0e382f90af21a1c16f820f0aea1a341d88161099a45bc7e6802f0b72033c0358255288d033e0988160815f003407b80fd021a043c067902b02b20b7416b8f170022073c0e98137118202bc8ac8566821f126c2bc410d821a078c09880f6821b033c007800d1262028a067c0f7205600341de815905ba003c16b80cb0f9e13ec00880cf01a247d497380e30756028a07bc2e1001a03dc4548579011a126c14940f7801e01ac00683bd05be0b840f280f70d1e3cb2083d0ff026d039e01181c681ab1a5c397810e817b039c9ab80c4810b174482a893080bf1b5c92e91df0dee0aec54a403d8ba220ac09b40398032071a00dceeb1bb206d471e4019803215b40ba851b007203cc03540198a3600348e581cd0ada006401c8883003600f4198948d23b63fbc4ad8138807b045c065401ba39607341788bf5007215b46014019803207341d9802303d2001c1ab803d03ca148c21480391a42472c84591f50c321f1200cd48306aa0fac00d83b300320574868869706a21c3c1a481151f920a4c10580e701aa028c3e780bd00be04e419483250b7e47c44748085287e130c5e1830302763a6a05ed0ed02724dac2868283019d02be05e81b680370ecc0ae90d106923c7c46d8113019d006611d84310e4a02bc259801922ce17e440e86e9076600441a4811501aa25f40dd801b0389006611d815d08620064105835307664dc41a48f2d019d040e08181de81ff18d4551408b811624c207ac3870b6d03be86d839300f60182076c08d03d20efa071c14300210386380940c81a7034c07780a30a8205f2069c0a30a86152c56840b988b60f3421e40ab95fe02ac29d8afc80e319bc49e406b80d601c204bd4410116443c14b408180d642d4038407780d601c429781750ee501ce0278a4a80d702e407d80bb0102135c03980bb00ee01e4065809700d501de05d80770196028c1d48169033d01de03b806a812f0e6c06991a080e701ac03b80730df202ec04b87cf074e19747d188911e4e01ac05c80cb0f86437c1be81c500ca061416e80d7811a001c1df407787360562039c133014601cc4ce86f90176025c3e783a70cba3e8c449883900d601dc06581b90f8601940c24077a392050403b80930a7629c2039c6f90176025c3e783a70cba3e8c448806b01ae1d4c065807310d5035e05186f90176025c3e783a70cba3e8c4488f2700d606bc051824306d241241be80cb00e61b8a04bc06b059e025c071936901c2065c9e281f90ce2062c9e980d681c702ec0358097059e01e4a0a80ca81c30614033c067034d025e04080ba80d702ec04b804900d6038c1c3863b01c222443b387430d9e06fa070c06b01fe02ec071896f0f9e0384067905b19e2295405183a91f81038e083806a81c301ac08381c7012e125403580cf05f619d407f86f9017625bc1c387cf05ae038400186970d9e170429b88851072121c38b850f0a2615e4166911d01b501ae04b81c701fe02ec0ce824101da062c24a819f01c6003403540ed833a02ec07f8097030e18f412087390cb6416c0768433112a11f407a8850812f04340c3810d030a02ec07f819f012e05ac051410d80b602b407f80bb0c9e1002083c9e30a7e27a207fc0b901f729ec0b8853f149503b632d86f901761ce40ce8187048203b431e8433112a2034992933908a615ec0cb83e10126198438693b081eb4ce42bd819713ba024a076c0bb114e028a071c4950cca1a54314863f030e024c21a857b01c620cc86580a281c710d402293d1032e2fec3e740e18092037e53b853f148d02e605c856109ae4dea06bc13300ff01fc0cf40c98a52038205dc273033102e6011813281630b44525409f80762a62032c065070609ca032c19905f6077c032819705ce027c9b487cf02e24e4c4488f27197e06bc051409f833e008c04ac13300ff14e40c3406585f6077c1be85a30b9201fc03381bb012a0cf417e82ff00ca0b3c08991910e4d01962d182fb0f9e01946238199014605d41d281af1bcd02562d1807f00ce06ec36990c910f221042e48023026624bc0c3407f870601fc011846080cb26d40328331045208bc6fc407f8da606ec03f837d067a023203fc5c9226d019e0cb85c90de201fc0338199012a062c9b9891b112a066c89b884d067a203c99f409580ce06642e486f10c9e1d4444a884d10824cfc0fc80950f9e24948e5819c812b19cc04f803f03a2343a03fc6d30196028c60a807f0752066203fc6f11f4a224479381970b9250cc0fc86d101261b4c065869f239230540ce819904820d941be820d21c5019e2e4857d030606a4378864f0e6a01fc05183a9111e3e9443287e302da075411188951126224420780e302963c9c486806727220b9c40382cb1e7e13649e883c9089e49ca03fc6f10bfa18ac0e880932392032c05183a91f4a224479381af209100ee37886750c5a1b3c01d807f012a02049a8409586c21c441be838303b6032c8e482e9020e24cc544407f8c5a1b3c442929d0e8601fc065403b99f21724316864f0de21b3c3ff8f9710724cfc99d85ab090e432410c840f02960cf404a80810f3a05dc0b6837d070600ec07180cb25ea243417488a120ca232a04ac5c90c5a)) (q (ReplayFast.packedGroup 6 0x286193804b82e2028402580d2814305c4033870b000202ec37682e901a605d44ca81af0141012e0d3939f112a210403386f10c9e472c0e8819d009602a43e74005800a27ca05fd1c9095e29c2025d0e5075622540258f8121fa062a05ec1d114f6067c53b8c1f13d102be1608043a6ee27da00fc0690af2146c03580230006007c35f80d3105600f496782a70a12030200fcfb300d215e428d80230006034c415803d013207b400f833a80470af403480af017217042bc806b2396008c62d850f0782436c0af80cb037e016c2af8043017e29c44b88092815f01ac06991cb00d215e415e882b0782016c16087cf04a2463408b8c6518ba06ac2c44069815e034c03482bd25ba15bc1e0813906521742034c0690ad64302034c8e900d220a406992dd0ade1742034c023015e05d406992dd0ade11f47d980690ba2042c8a6908b017a0df479640bd8196472c02d80fb2396074402886f1034e017c00240698ad6008c0638068815f15bc05e8c8b0ade4b7405740bda5ba15bc0129319016750e4057c8e901a620a42e8409f815e1d0a04dc01b01a501d603a8000812305d4014408f86f6184c30d8251168500a604d8d39105203cc77581c70046022473280d30122023c01440918122034a04dce6501a63bac0d88e3c812302ec1d485ba811f3fbc05e40899182034a040cc1500d501f60a9906f21fe41a40858c93259e13c4040817b02a643fc278801700fa3cb428f851b012250f40a490af0281020630d8625019a023c238407f89f64fe41e0407985ee0f02036c00f01ad017e327862d00bd00961cd802480cb18cc563402781020002012c3950001001e04c906902260312000c175000e00040128c47004e034a003c0012882001a014ceeb03663762000c007005200048c88e65031a361a014c02501a6311c2df4025804a001a000c00701a600042df8c470049000600380650052008c0268109039a15bc2b6811501a64094000919103e500062378083000209c46658d15036232b2000c46d089a026c0e480db04de06347128e5f1c9a394c731821f00010196003800b0092001c08a800b00721cbc7e490a500ca0604631406580721bfc792402980520042026c55b002a157a014c0290386001c29e804d1a160402026c38f070205e2014c00706fa30fc0c781a10052355a003c0d30176032c17380070092019403686d7070601e453b804d14f501e606980bb019601b41c180650a7e1a8c525406d80ca05d400380490176032c17380d3035e069c0b8800f07521bc467387cf197601fc09980d702ba0422032c007024501361d4804c800f01e406580bb00d6034c0ba800700da06bc0cf81a700ca1a8c0b8802302663f2409880890aa6062c0a284851ca901b606580bb00d6034c32287cf00da04cc0dc853b270629ea036c0cb000e02ec069806b004606e4387838315e622143ea830910fe3d3441c88871082213432287cf0c5a1b5c17380ff14f62394861823d0c0612cc7fb809f12f201b42a68a5c800f01ac03c81c70046001c0704079838e01ac07a8525019602ec0698575004615340278a4b075201e405940f5838e02ec06582e700d6034c0b2854f0a9a059c3e7816902e2076407f88e111ca16ec52e86d700da03d454c936913ed05a605d82e7075201e40d781a700ca0d9a0b3c2e70c8a06bc186817082cb071c9e1806a8263034c05d8175035e3992044c1330176032c035837d0112154c059804f0a7628f2044c0d301120b9c0dc81af06cd030619882a90ba1021e3e782c10339014e193800a806319cc029870f0466141c1f883f7026207ac043803104a65202043c1eb2616080c060808681df170405c402f81de00ba0b0d021005d05764dc802e82b70d4c01740c9819200ba03dc07b005d01a6034802e80930124017406180c200ba059c6750165055e1ae802e82ab0c8c0174151871600ba0a6c531005d02fe05f802e82970bbc017400f801e00ba0a4d41d005d051e364802e828b19d465e41438cea2c0a0a0c611005d04fea22802e827b2d24017413ba75e00ba09bc6750be504be33a894a825b0cdc017412b84c600ba094c59d005d0106020802e824f19d412d41258cea1ed2091c663005d047e2cd802e823b083c017411ba5fa00ba08bc67522cd044e24c802e82231764017410f8cce00ba086c665005d03f6330802e81ef190c01740f18c7e00ba067c495005d02e634b802e815f1b3c36b8194815b1d3c5e4407b872601ea051c3ab0359017611d81e4806f0e1c0ee402f806e00bc2a180ac806f00dc259802f014630ec02e8bb9128a50f4037897d23962a6c6178b850d9a2cbc378838d0a6e221c43f90171e1643a49b793730b824ef202ec02f00ba115453a8549184a005469c405d987600bc5c281b915c500de051803714ea00bc60a8bb9071230ec571805d0d3100de0178b850dae00dc8e58b2f071a02e461d80af10fe3c2c57190dd1fe62d5415d8c34817302e4011821714e900de01b80a38046028a01bc02f170a2ee41c18037183602e454d86f50dae30ec2fd83a915c502e648a80a381463092057c02f1a1a1d0a051c02f0a8a2faa050c6c10d86332c365409d807a1d8a017c185023a1504078400f85ba0b7c00680af0762071c17c85790d161a1c107800f0af215d40178161099a1ac408580b9023d00be09281050212) (ReplayFast.packedGroup 6 0x1400a856f261a472c0698005039a003400880e70e7e0bc460a81e900263284047801d83e616fa009d3f9254a523421c8331045e329c05c401181ce42ac1788fef000a071c0098015002200340f493f9291a13ac19a802f00f1004e0e38fef239642ac00e870f1f9e008c00980208047007438781c704a242ac7e78fef001a073498b820505ee16040e380190ae500760e38fef01a642ac0738023001a072c00c81cd03d24fe4a4684eb0036007417b904f0d7a124c0f880d480473fbc8e580d300424b440198762804300147f791cb0e7e008c01988f510520082019c099000a011c47a403180160012017c6bd16da2442013c13501a5008e002910f19820082009c0130009004600880051fde25940828173013202ca008c0051fde472c0088013a5a250e2008c32704a2001415d8fef002201041588013262e03ac0938190802300140088021000a4644a1c402181a6039c0b7804d00c9004619483c0800b00440028027034d0016008819f037a00440cf8021031610dc01981710de21c440698735005e06740028031277e2254448880d1f6e008c01b87cf214e252423e80930a3601842bc40238022067c0c584370066066c2af802323d900de008819f0042062c3888031006600440b886f1086e4efc44a9017006e00440198171005e0674002800f215604fc0a880cb016e03c43ac809308fa03bc8744031806e034c008803302e200141d587cf001e04fc0a8810f04a20acc7f782e5209e2dc405c80f1040a13d2010c03701a600440198171005e0674002802107561f3c00790ab05ca032c0cb81c7019e05540a88849017203c441d85c121d2024a010c1c7000a00c40b180290022067c01b80d3006605c4017819d019e15340cd803b007a184c12887cf0cba028c44a8f81007e024c02181970042061a021c011006605c43e7865d000a04440b0403f802200bc0ce857b0c6e248c0c3403d802200cc0b886f10eaa0044017819d006e00140c3863d033e00c40b1803b019e00cc0b888950f8e01140cb803d012615ec4878922807b043407886e9022204ac1be811e8077004401b802f033a08fc4664031800a0434008803302e21bc40cf80310c06181c7d181c71122033c7db91ed0336153428d8063005100c601d8031038e0014007851b0a9a033c2bc802923de051a018c005007600dc09f80c3261a07bc0e3851b0a9a00c201dc011006605c40cf8037005e0674002800f00761f3c1728197030e15f432a8fc10c7a046201dc0110336034c0198171033e028c4488fb723da10d40c3403781a600440198171005e06740028049017601ac0ba81a7048206bc0cf80290de200dc0c5854d012900de1d493bf105e2244355886c80670014091402fa39600940ac80008023071c017806b23960042011c163005100460028023025a00cc31d803b06fa00dc06f925d0caa0044539853f1485008e017806b00760e4c002800f01a600f43e7810f02a204fc01f80f123220f040fa80c900660ca4001943b004624c201ec005006e00bc035803b0726032c00780d30cba0eac1e080c900660d1406f403b800a00dc3a7806c8023034c017806b006e00441c980cb1f32250a019c02f00d6472c02d402f805e00cc0698175006e02ec1d4816b1cb900be8e58033006e034c002800f227214fc024805b0a36053401d87cf1f32032c37682e9072601ec12e802f20fa02e402a9458807718ec01b90ab019606fc51c838d0fad00ce01b800501a651d4099891514ee00ec00080bb01520ea452791070cb60ba40bb89e9004a00cc8e48a7310b629c201dd4750266001448a91cb13d200dc53b86f101a601bc0658f2f110e21fc4268f0b21ca4dcc3e78a4f0576033c0aa8a72806f001409180b0806703f400780f7004a472c08d813b02ae04a4000814b05ee04f2013c0050091007e01e8578800b071c01d801f004e01ac8e58033008604dc0978005011a08dc069827d01d202742bc400581ce03ec013806b01ce034c01b803b239600141c980cb0da6010c1d8837d057a00cc0e88c5b0f9e194c2b08751075601443ce88931cea3b144478183035220e419f8070808700dc01d802700d6472c00281d10f9e039c00180d70582021c1be8042806700dc01d80e7001a000c06b837d006500ee013806b064e009c0358f1f06fa009c03591cb03a2039c07d802700d6039c62d90ab0c9e1d444488767013e0aec033401f804e01ac073803718b6472c0e8803b00960df400f800300660944027864f0ea222443b3809f231a019a027c0e700e500ce013806b2396074407387cf000a02bc043401f81a6009c03591cb001a0bc4042801f014e04dc083401f851e003402583b1004e01ac01b804f1fde415463c801f0065012e01d80cb004e01ac07380d323960044068808d23ea040c6268c2901c500ee0138080806f009c193806a804f00dc0138327006f012c3168037239601d4069803b0a7e017c3e780050756091c9bb889506fa278c4208f990582032c62a82211485017e01d803700963c7c1be805f00de032a01dc0370076472c07389f70096032c5518c3701b901d601b80e7239600ec05e80ca807701bc01bc04b0c5a000405d807500ee028453b803b05d233c43e780ad006e1ddc4f4837d017d02a62a680908143000405d80d302ea05ac3b9404b81ce012c05090b50001))) (q (q (ReplayFast.packedGroup 4 0xc200bc013000e02341c980530009004e60a8013022a0012009c0110052034c8f7801b001a472c0468029254a0dbc00891ef000e42940a7948d02163dcc0eb83332876034c0028877002e008442a80aa800f00440098023000e007c0e5801900524c34016836f076600bc0858f73064e0ccca2b8083122e015a017c01f0026004401491ef013500b600680e7182a03b200fc0130aea004c0148007004600440168117003d00b6069876301a6324c03e92cf18ca06ac62e40078046004c008800f005200bc012839300fe00cc1e08575000e02e498c802c800f057c01480d3047601748bd811d000e170c66080f88067004c01480d30022072c8f7803321fe006a019c0e7005e0e4c0f480190396003c009802900fe0dbc7d9930d00460044019810b1ee60ccca2b80c7017100ce073802f072607a40098019024100be00780e7011a0efc076815b2115008e0178023002600440198377039a254a019c03301a6039c39f81cb03d2088418e801a80671d8c069402f8046004c1d980d300521d8c06983b3001204d2016c8f50009008e009802901a6004400f91ef0036023400980290022007c00c81cb06de523483b8333040e0bdc25983f4804302942a18b28803f034c01683c08027004c00890db000a034c04580690af2007c90e88428027) (ReplayFast.packedGroup 3 0x1c0ba400f804a034c0038175012d002e000800981a6001e0038fad04ae001417891cb0116001439f808f24f20072003c009112e3054003800500b2002460a80e7001607a427d8005000e24042e8400b8012472c198800b001e174409283c0801f003c1e0400b800a30549fc91cb254a001c2e54009982a472c0038009254a4fe42e580048013330439f8829000a3e7c003c0d3064e00240098763182a001c018400980123cb43098fe700221cfc4f78013077d00260098007000a0c9c1a18027000a001c193834301a6004c3b18009000a001c1c9801304aa3eb4044825705aa002a009c0070026005c1d980d9182a)) (q (ReplayFast.packedGroup 2 0x72c0e6856f002a4304069800700020bec0098003002e0cc42df8685221e02d464681c901b60c5c0a18957006a06347268409056e394c10e890c802f476c07281f28027034c0038001001e00e400a856f039a072c1d9800d004a02e4030801325ee476c5e2802b2851004e37683311ee22f04265401181a6) (ReplayFast.packedGroup 1 0x1400581590002000c1c980908007009400481088003003c01c800121820d0a000c011001e0ecc01c800d004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27564 : (runProg 6 (evenMask 217) (s27564,get4 s27564 0) p27564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27564 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),(R Z4777 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1814,(R Z5698 u102 102),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z7119 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R Z4885 u78 78),Z1122,Z1122⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z7502,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4158 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z5071,Z1302,Z1302⟩,⟨Z2235,Z6514,Z2235,Z2235⟩,⟨(R u121 Z3028 121),(R (R Z7848 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z655,Z4614,Z655,Z655⟩,⟨Z1506,Z5387,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4798 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z5811,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7185 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3977 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,(R Z4901 u78 78),Z1153,Z1153⟩,⟨(R Z2078 u102 102),Z6178,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2920 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z469,Z4239,Z469,Z469⟩,⟨Z1339,(R (R Z5130 u102 102) u109 109),Z1339,Z1339⟩,⟨(R u106 Z2272 106),(R Z6642 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3092⟩,⟨⟨(R u46 Z672 46),Z4678,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1544,(R (R Z5524 u102 102) u109 109),Z1544,Z1544⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4843 u78 78) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,(R Z5837 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2781 117),Z7295,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z317,(R Z4014 u78 78),Z317,Z317⟩,⟨Z1186,(R Z4950 u79 79),Z1186,Z1186⟩,⟨(R u106 Z2171 106),Z6274,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2940 121),(R Z7688 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4310,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,Z5205,Z1410,Z1410⟩,⟨(R u46 Z2357 46),Z6733,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3158⟩,⟨⟨Z780,(R (R Z4734 u78 78) u79 79),Z780,Z780⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5570,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2666,Z6999,Z2666,Z2666⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z4869 u78 78),Z1090,Z1090⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u117 Z2833 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4045 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),(R (R Z5030 u79 79) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2212 u47 47),Z6374,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2976 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z595,(R Z4498 u102 102),Z595,Z595⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨Z2454,(R (R Z6792 u64 64) u128 128),Z2454,Z2454⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z882,(R Z4754 u78 78),Z882,Z882⟩,⟨Z1765,(R Z5677 u102 102),Z1765,Z1765⟩,⟨Z2698,Z7053,Z2698,Z2698⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z4782 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,(R Z5704 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z1126,(R Z4889 u78 78),Z1126,Z1126⟩,⟨Z2041,Z6074,Z2041,Z2041⟩,⟨Z2898,(R (R Z7521 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z422 65),Z4178,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z5084,Z1313,Z1313⟩,⟨Z2239,(R (R Z6568 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u46 Z659 46),(R Z4628 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1510,(R Z5395 u109 109),Z1510,Z1510⟩,⟨Z2576,(R (R Z6883 u64 64) u128 128),Z2576,Z2576⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4818 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5821 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7199 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z250,(R Z3984 u78 78),Z250,Z250⟩,⟨Z1161,(R Z4907 u79 79),Z1161,Z1161⟩,⟨(R Z2082 u102 102),Z6226,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2927 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,(R Z4266 u102 102),Z493,Z493⟩,⟨(R u91 Z1375 91),(R Z5140 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2280 106),Z6654,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3100 u128 128)⟩,⟨⟨Z710,Z4690,Z710,Z710⟩,⟨Z1569,(R Z5528 u102 102),Z1569,Z1569⟩,⟨Z2635,(R (R Z6945 u64 64) u128 128),Z2635,Z2635⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4847 u78 78) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1942 46),Z5855,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2788 117),(R Z7304 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z330,(R Z4022 u78 78),Z330,Z330⟩,⟨Z1198,(R Z4976 u79 79),Z1198,Z1198⟩,⟨(R u106 Z2182 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),(R Z7720 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4402,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5231,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u46 Z2364 46),Z6742,(R u46 Z2364 46),(R u46 Z2364 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z784 u32 32),(R (R Z4740 u78 78) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1674 1),Z5583,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2671,(R Z7003 u95 95),Z2671,Z2671⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1100,(R Z4873 u78 78),Z1100,Z1100⟩,⟨Z2018,Z5982,Z2018,Z2018⟩,⟨(R u117 Z2843 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4050 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5035 u79 79) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z609,Z4520,Z609,Z609⟩,⟨Z1471,(R Z5332 u109 109),Z1471,Z1471⟩,⟨Z2472,(R Z6803 u47 47),Z2472,Z2472⟩,Z3337⟩,⟨⟨Z901,(R (R Z4760 u78 78) u109 109),Z901,Z901⟩,⟨Z1782,(R (R Z5681 u102 102) u109 109),Z1782,Z1782⟩,⟨Z2705,(R Z7065 u47 47),Z2705,Z2705⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R Z4790 u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z5728 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z7160 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R Z4893 u78 78),Z1130,Z1130⟩,⟨Z2056,Z6094,Z2056,Z2056⟩,⟨(R Z2907 u128 128),(R Z7537 u95 95),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4198,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,(R Z5103 u102 102),Z1326,Z1326⟩,⟨Z2248,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2248,Z2248⟩,Z3052⟩,⟨⟨Z663,(R Z4642 u109 109),Z663,Z663⟩,⟨Z1520,Z5405,Z1520,Z1520⟩,⟨Z2599,Z6902,Z2599,Z2599⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4822 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z5825 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z3988 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1176 u95 95),(R Z4926 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2105 u42 42),Z6238,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2931 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4286,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5169 u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2285,(R (R Z6672 u64 64) u128 128),Z2285,Z2285⟩,(R Z3104 u128 128)⟩,⟨⟨Z717,Z4702,Z717,Z717⟩,⟨(R u96 Z1643 96),(R Z5534 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2648,Z6965,Z2648,Z2648⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4852 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z5864,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4030 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,(R (R (R Z4994 u79 79) u102 102) u109 109),Z1212,Z1212⟩,⟨(R u106 Z2186 106),Z6322,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4418,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5278,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2435,Z6769,Z2435,Z2435⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z4745 u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5655 u102 102) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,(R (R Z7015 u64 64) u128 128),Z2679,Z2679⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R Z4877 u78 78) u109 109),Z1110,Z1110⟩,⟨Z2024,Z6002,Z2024,Z2024⟩,⟨(R u117 Z2847 117),(R Z7455 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4090 u79 79) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5044 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,(R Z6438 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4534,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,Z5338,Z1481,Z1481⟩,⟨Z2498,Z6823,Z2498,Z2498⟩,Z3353⟩,⟨⟨Z913,(R Z4764 u78 78),Z913,Z913⟩,⟨Z1796,(R (R Z5686 u102 102) u109 109),Z1796,Z1796⟩,⟨Z2714,(R Z7079 u47 47),Z2714,Z2714⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4794 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5789 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R Z4897 u78 78),Z1137,Z1137⟩,⟨Z2066,Z6150,Z2066,Z2066⟩,⟨(R Z2911 u128 128),(R Z7554 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z461,Z4230,Z461,Z461⟩,⟨Z1335,Z5112,Z1335,Z1335⟩,⟨(R Z2268 u42 42),Z6622,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u46 Z668 46),Z4658,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1533,Z5415,Z1533,Z1533⟩,⟨Z2607,(R Z6923 u95 95),Z2607,Z2607⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R Z5833 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z301,(R (R Z4003 u78 78) u102 102),Z301,Z301⟩,⟨(R Z1180 u95 95),(R Z4933 u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2123 121),Z6254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5190,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u46 Z2350 46),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z731 u47 47),Z4722,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5562 u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2660,Z6980,Z2660,Z2660⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,(R Z4856 u78 78),Z1076,Z1076⟩,⟨(R Z2003 u47 47),Z5872,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2819 53),(R (R Z7367 u47 47) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4041 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R (R Z4999 u79 79) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2191,Z6342,Z2191,Z2191⟩,⟨(R u57 Z2955 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4482 u102 102) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),(R Z5290 u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6781,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z849 65),(R (R Z4749 u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R (R Z5672 u102 102) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2693,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2693,Z2693⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R (R Z4881 u78 78) u109 109),Z1116,Z1116⟩,⟨Z2028,Z6022,Z2028,Z2028⟩,⟨Z2871,(R (R Z7478 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨Z384,Z4126,Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5053 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R (R Z6489 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z3011 57),(R (R Z7836 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4598,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1498,(R Z5359 u102 102),Z1498,Z1498⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3372⟩,⟨⟨Z917,(R Z4768 u78 78),Z917,Z917⟩,⟨Z1803,(R Z5693 u102 102),Z1803,Z1803⟩,⟨Z2718,Z7093,Z2718,Z2718⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z945 91),(R Z4778 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1815,(R Z5699 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z4886 u78 78),Z1123,Z1123⟩,⟨Z2036,Z6046,Z2036,Z2036⟩,⟨Z2891,Z7510,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z415 65),Z4166,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z5074,Z1305,Z1305⟩,⟨Z2236,Z6546,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4618,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1507,(R Z5391 u109 109),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4814 u78 78) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5812,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z7186,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R Z3978 u78 78),Z225,Z225⟩,⟨Z1155,(R Z4902 u78 78),Z1155,Z1155⟩,⟨(R Z2079 u102 102),Z6206,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4246,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1340,(R Z5132 u102 102),Z1340,Z1340⟩,⟨Z2273,Z6646,Z2273,Z2273⟩,Z3093⟩,⟨⟨Z706,Z4682,Z706,Z706⟩,⟨(R Z1551 u78 78),(R Z5525 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2613,(R Z6937 u95 95),Z2613,Z2613⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4844 u78 78) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1935 46),Z5838,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2783 117),Z7297,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z323,(R Z4015 u78 78),Z323,Z323⟩,⟨Z1189,(R (R Z4971 u79 79) u109 109),Z1189,Z1189⟩,⟨(R u106 Z2176 106),(R Z6282 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4374 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5206,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2358 46),Z6734,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z781 u32 32),(R (R Z4735 u78 78) u79 79),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5572,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2667,(R (R Z7000 u64 64) u128 128),Z2667,Z2667⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1092,(R Z4870 u78 78),Z1092,Z1092⟩,⟨Z2011,Z5970,Z2011,Z2011⟩,⟨(R u117 Z2834 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4046 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1231,(R (R Z5032 u79 79) u109 109),Z1231,Z1231⟩,⟨(R Z2215 u47 47),Z6377,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,(R Z4502 u102 102),Z599,Z599⟩,⟨Z1450,Z5308,Z1450,Z1450⟩,⟨(R u46 Z2465 46),Z6796,(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R Z3263 u95 95)⟩,⟨⟨Z885,(R (R Z4756 u78 78) u102 102),Z885,Z885⟩,⟨Z1768,(R Z5678 u102 102),Z1768,Z1768⟩,⟨Z2699,Z7056,Z2699,Z2699⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R Z4785 u78 78),Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5705 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R Z4890 u78 78),Z1127,Z1127⟩,⟨Z2044,Z6077,Z2044,Z2044⟩,⟨Z2901,(R Z7522 u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),Z4182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z5085,Z1316,Z1316⟩,⟨Z2240,(R Z6577 u95 95),Z2240,Z2240⟩,(R u121 Z3039 121)⟩,⟨⟨Z660,(R Z4630 u109 109),Z660,Z660⟩,⟨Z1517,(R Z5396 u109 109),Z1517,Z1517⟩,⟨Z2581,Z6899,Z2581,Z2581⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4819 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5822 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R Z3985 u78 78),Z251,Z251⟩,⟨Z1162,(R (R Z4909 u79 79) u102 102),Z1162,Z1162⟩,⟨Z2083,(R (R Z6230 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4270,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1377 91),Z5146,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2281 106),Z6666,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3101 u128 128)⟩,⟨⟨Z711,Z4692,Z711,Z711⟩,⟨Z1573,(R Z5529 u102 102),Z1573,Z1573⟩,⟨Z2639,Z6953,Z2639,Z2639⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4848 u78 78) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1944 46),Z5858,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2806,(R (R Z7306 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z332 u79 79),(R Z4025 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1203 u32 32),(R Z4977 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6292 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2945 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1422 91),Z5233,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2368 46),(R Z6745 u47 47),(R u46 Z2368 46),(R u46 Z2368 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u96 Z803 96),(R (R Z4742 u78 78) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R (R Z7006 u47 47) u95 95),Z2673,Z2673⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R Z4874 u78 78),Z1101,Z1101⟩,⟨Z2020,Z5986,Z2020,Z2020⟩,⟨(R u117 Z2844 117),Z7428,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4053 u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5038 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R Z6390 u47 47),Z2221,Z2221⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z615,(R Z4522 u109 109),Z615,Z615⟩,⟨Z1472,Z5333,Z1472,Z1472⟩,⟨Z2485,Z6804,Z2485,Z2485⟩,Z3341⟩,⟨⟨Z903,(R Z4761 u78 78),Z903,Z903⟩,⟨Z1787,(R (R Z5683 u102 102) u109 109),Z1787,Z1787⟩,⟨Z2709,(R (R Z7067 u64 64) u128 128),Z2709,Z2709⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R (R Z4791 u78 78) u109 109),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z5730 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,(R Z4894 u78 78),Z1132,Z1132⟩,⟨Z2061,(R (R Z6098 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2908,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z431 65),(R Z4206 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5107 u109 109),Z1328,Z1328⟩,⟨Z2252,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2252,Z2252⟩,Z3072⟩,⟨⟨(R u46 Z665 46),(R Z4646 u109 109),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u96 Z1527 96),Z5409,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2601,(R Z6908 u95 95),Z2601,Z2601⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u68 Z1010 68),(R Z4823 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z5827 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R (R Z7262 u47 47) u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z3994 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1177 u95 95),(R Z4928 u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6242,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4290,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5170 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2287,Z6682,Z2287,Z2287⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z719,Z4706,Z719,Z719⟩,⟨(R u96 Z1644 96),(R Z5559 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,Z6969,Z2649,Z2649⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4853 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1998 u47 47),Z5866,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2810 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4034 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R (R Z4995 u79 79) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6326,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2950 57),(R Z7733 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4470 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5281,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2444,(R Z6776 u47 47),Z2444,Z2444⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z4746 u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5659 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R (R Z7021 u64 64) u128 128),Z2681,Z2681⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R (R Z4878 u78 78) u109 109),Z1113,Z1113⟩,⟨Z2025,Z6006,Z2025,Z2025⟩,⟨(R u117 Z2848 117),(R Z7456 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4092 u79 79) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5048 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z6442,Z2225,Z2225⟩,⟨(R u57 Z3001 57),(R (R Z7817 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4538,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1495 u95 95),Z5339,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6827,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3355⟩,⟨⟨Z914,(R Z4765 u78 78),Z914,Z914⟩,⟨Z1797,(R Z5689 u102 102),Z1797,Z1797⟩,⟨Z2715,(R (R Z7081 u64 64) u128 128),Z2715,Z2715⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4795 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5792 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z7176,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3967,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,(R Z4898 u78 78),Z1143,Z1143⟩,⟨Z2073,Z6162,Z2073,Z2073⟩,⟨(R u57 Z2914 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4234,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1336,Z5113,Z1336,Z1336⟩,⟨(R u106 Z2269 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3086⟩,⟨⟨Z669,Z4666,Z669,Z669⟩,⟨(R u96 Z1537 96),Z5416,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2608,Z6925,Z2608,Z2608⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R Z5834 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z302,(R (R Z4004 u78 78) u102 102),Z302,Z302⟩,⟨(R Z1181 u95 95),(R Z4935 u79 79),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2125 121),(R Z6260 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4302,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5192,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u46 Z2351 46),(R (R Z6710 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5563 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2661,(R (R Z6981 u64 64) u128 128),Z2661,Z2661⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3808,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1082,(R Z4857 u78 78),Z1082,Z1082⟩,⟨Z2005,Z5954,Z2005,Z2005⟩,⟨(R u53 Z2820 53),(R Z7368 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4042 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R (R Z5000 u79 79) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,(R (R Z6346 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4486 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1433 96),Z5293,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6783,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z864,(R (R Z4750 u78 78) u79 79),Z864,Z864⟩,⟨(R Z1738 u42 42),(R Z5673 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,(R (R Z7036 u64 64) u128 128),Z2694,Z2694⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,(R (R Z4882 u78 78) u109 109),Z1118,Z1118⟩,⟨Z2029,(R (R Z6026 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2878,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,⟨Z1288,(R Z5054 u79 79),Z1288,Z1288⟩,⟨Z2232,(R (R Z6490 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u57 Z3013 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4602,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1499 u95 95),(R Z5360 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3373⟩,⟨⟨Z924,(R Z4770 u78 78),Z924,Z924⟩,⟨Z1805,(R Z5694 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R Z4780 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,(R Z5702 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R Z7128 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z4887 u78 78),Z1124,Z1124⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨Z2892,(R (R Z7511 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z418 65),Z4170,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1307,(R Z5080 u109 109),Z1307,Z1307⟩,⟨Z2237,(R (R Z6565 u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z3036 121)⟩,⟨⟨Z657,(R Z4622 u109 109),Z657,Z657⟩,⟨Z1508,(R Z5393 u109 109),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4815 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5819 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,(R Z3980 u78 78),Z248,Z248⟩,⟨Z1156,(R Z4903 u78 78),Z1156,Z1156⟩,⟨(R Z2080 u102 102),Z6210,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2922 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4250,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1369 91),(R Z5135 u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2274,(R (R Z6650 u64 64) u128 128),Z2274,Z2274⟩,Z3098⟩,⟨⟨Z707,Z4683,Z707,Z707⟩,⟨Z1567,(R Z5526 u102 102),Z1567,Z1567⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3783,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4845 u78 78) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z5839,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z7298 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4018 u78 78) u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1192,(R Z4972 u79 79),Z1192,Z1192⟩,⟨(R u106 Z2177 106),(R Z6284 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4390 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5223 u102 102),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2362 46),Z6736,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z782 u32 32),(R (R Z4737 u78 78) u79 79),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1659,Z5581,Z1659,Z1659⟩,⟨Z2668,(R Z7001 u95 95),Z2668,Z2668⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z4871 u78 78),Z1093,Z1093⟩,⟨Z2012,Z5974,Z2012,Z2012⟩,⟨(R u117 Z2835 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4047 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5033 u79 79) u109 109),Z1235,Z1235⟩,⟨Z2216,Z6378,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7782 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z602,(R Z4506 u102 102),Z602,Z602⟩,⟨Z1469,Z5309,Z1469,Z1469⟩,⟨(R u46 Z2467 46),Z6798,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3319⟩,⟨⟨Z888,(R Z4757 u78 78),Z888,Z888⟩,⟨Z1771,(R Z5679 u102 102),Z1771,Z1771⟩,⟨Z2703,Z7058,Z2703,Z2703⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R Z4787 u78 78) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),(R Z5706 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z7146,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R Z4891 u78 78),Z1128,Z1128⟩,⟨Z2052,Z6078,Z2052,Z2052⟩,⟨Z2904,(R (R Z7530 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z427 65),Z4186,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5086,Z1317,Z1317⟩,⟨Z2241,(R Z6578 u95 95),Z2241,Z2241⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u46 Z661 46),(R Z4634 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1518,Z5400,Z1518,Z1518⟩,⟨Z2582,(R (R Z6900 u64 64) u128 128),Z2582,Z2582⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4820 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5823 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z254,(R Z3986 u78 78),Z254,Z254⟩,⟨Z1165,(R (R Z4913 u79 79) u109 109),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z7644,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z515,Z4278,Z515,Z515⟩,⟨(R u91 Z1381 91),(R Z5166 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2282 106),(R (R Z6669 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3102⟩,⟨⟨Z713,Z4694,Z713,Z713⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5530 u102 102),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2645,Z6957,Z2645,Z2645⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4850 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4026 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1207 u32 32),(R Z4978 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6306,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2946,(R (R Z7726 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),Z4410,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1423 91),(R Z5249 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,(R (R Z6747 u64 64) u128 128),Z2432,Z2432⟩,(R Z3209 u110 110)⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,(R Z7007 u95 95),Z2675,Z2675⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R Z4875 u78 78),Z1103,Z1103⟩,⟨Z2021,Z5990,Z2021,Z2021⟩,⟨(R u117 Z2845 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4058 u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z5040 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z619,Z4526,Z619,Z619⟩,⟨Z1473,Z5336,Z1473,Z1473⟩,⟨Z2487,(R (R Z6805 u64 64) u128 128),Z2487,Z2487⟩,Z3351⟩,⟨⟨Z908,(R Z4762 u78 78),Z908,Z908⟩,⟨Z1788,(R (R Z5684 u102 102) u109 109),Z1788,Z1788⟩,⟨Z2710,Z7070,Z2710,Z2710⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4792 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5747,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z4895 u78 78),Z1134,Z1134⟩,⟨Z2064,(R (R Z6100 u64 64) u128 128),Z2064,Z2064⟩,⟨(R Z2909 u128 128),Z7540,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z436,(R Z4222 u109 109),Z436,Z436⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨(R Z2264 u42 42),(R (R (R Z6600 u64 64) u95 95) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3073 u64 64)⟩,⟨⟨Z666,Z4650,Z666,Z666⟩,⟨(R u96 Z1528 96),Z5412,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2602,(R Z6914 u47 47),Z2602,Z2602⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4824 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5828 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7263 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z3996 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1178,(R (R Z4929 u79 79) u109 109),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6246,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4291,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5171 u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2293,(R Z6702 u47 47),Z2293,Z2293⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z722,Z4714,Z722,Z722⟩,⟨(R u96 Z1646 96),(R Z5560 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2658,(R (R Z6970 u64 64) u128 128),Z2658,Z2658⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4854 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z5869,Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z7356,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4038 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R (R Z4996 u79 79) u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6330,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2951 57),(R Z7739 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4477 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5288 u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2448 u109 109),Z6777,(R Z2448 u109 109),(R Z2448 u109 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z4747 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5660 u102 102),Z1712,Z1712⟩,⟨Z2684,(R (R Z7026 u64 64) u128 128),Z2684,Z2684⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R Z4879 u78 78) u109 109),Z1114,Z1114⟩,⟨Z2026,Z6010,Z2026,Z2026⟩,⟨Z2859,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4118 u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5051 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z6453,Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R (R Z7822 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4542,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1496 u95 95),(R Z5354 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3357⟩,⟨⟨Z915,(R Z4766 u78 78),Z915,Z915⟩,⟨Z1799,(R Z5690 u102 102),Z1799,Z1799⟩,⟨Z2716,Z7085,Z2716,Z2716⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z4796 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5793 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7179 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3973 u78 78) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z4899 u78 78),Z1146,Z1146⟩,⟨Z2076,Z6170,Z2076,Z2076⟩,⟨(R u57 Z2916 57),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4237,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1337,Z5114,Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z6630,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3087⟩,⟨⟨(R u46 Z670 46),Z4670,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u96 Z1539 96),Z5417,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2609,(R Z6929 u47 47),Z2609,Z2609⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R (R Z4841 u78 78) u102 102) u109 109),Z1023,Z1023⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5835 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2763 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z303,(R Z4008 u78 78),Z303,Z303⟩,⟨Z1182,(R Z4938 u79 79),Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z6266,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2937 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4303,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨(R u46 Z2352 46),Z6719,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z765,Z4730,Z765,Z765⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5564 u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2662,Z6990,Z2662,Z2662⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z4858 u78 78),Z1087,Z1087⟩,⟨Z2007,Z5962,Z2007,Z2007⟩,⟨(R u53 Z2821 53),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4043 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),(R (R Z5001 u79 79) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2199,(R (R Z6348 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u121 Z2974 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4490 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),Z5297,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2452 u79 79),Z6787,(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z877,(R Z4751 u78 78),Z877,Z877⟩,⟨(R u106 Z1752 106),(R Z5674 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2696,(R Z7044 u95 95),Z2696,Z2696⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R Z4883 u78 78),Z1119,Z1119⟩,⟨Z2030,(R (R Z6028 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4142 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5065 u109 109),Z1299,Z1299⟩,⟨Z2233,(R (R Z6492 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z3026 121),(R (R Z7842 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z653,Z4606,Z653,Z653⟩,⟨Z1500,(R Z5362 u102 102),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3375⟩,⟨⟨(R Z938 u27 27),(R (R Z4772 u78 78) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,(R Z5695 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z7116,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R Z4781 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z5703 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7135,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R Z4888 u78 78),Z1125,Z1125⟩,⟨Z2040,Z6054,Z2040,Z2040⟩,⟨Z2895,(R Z7513 u95 95),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z421 65),Z4174,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5081,Z1310,Z1310⟩,⟨Z2238,(R (R Z6567 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z3037 121)⟩,⟨⟨Z658,(R Z4626 u109 109),Z658,Z658⟩,⟨Z1509,(R Z5394 u109 109),Z1509,Z1509⟩,⟨Z2560,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2560,Z2560⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4817 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R Z5820 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z7193 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,(R Z3982 u78 78),Z249,Z249⟩,⟨Z1158,(R Z4905 u79 79),Z1158,Z1158⟩,⟨Z2081,Z6214,Z2081,Z2081⟩,⟨(R u57 Z2926 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4258,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1370 91),(R Z5137 u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2279 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3099 u128 128)⟩,⟨⟨Z708,Z4686,Z708,Z708⟩,⟨Z1568,(R Z5527 u102 102),Z1568,Z1568⟩,⟨Z2634,(R Z6943 u47 47),Z2634,Z2634⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4846 u78 78) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u46 Z1939 46),Z5843,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2786 117),Z7299,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4020 u78 78) u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1195,(R Z4975 u79 79),Z1195,Z1195⟩,⟨(R u106 Z2178 106),Z6286,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4398,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z5227 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2363 46),Z6738,(R u46 Z2363 46),(R u46 Z2363 46)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4739 u78 78) u79 79) u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1663 1),Z5582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z7002 u95 95),Z2670,Z2670⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R Z4872 u78 78),Z1098,Z1098⟩,⟨Z2014,Z5978,Z2014,Z2014⟩,⟨(R u117 Z2836 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4048 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R (R Z5034 u79 79) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6379,Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z603,(R Z4510 u102 102),Z603,Z603⟩,⟨Z1470,Z5310,Z1470,Z1470⟩,⟨(R u46 Z2469 46),Z6800,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3331⟩,⟨⟨Z895,(R Z4759 u78 78),Z895,Z895⟩,⟨Z1773,(R (R Z5680 u102 102) u109 109),Z1773,Z1773⟩,⟨Z2704,(R Z7059 u95 95),Z2704,Z2704⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R Z4788 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),(R Z5726 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3881,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R Z4892 u78 78),Z1129,Z1129⟩,⟨Z2055,Z6082,Z2055,Z2055⟩,⟨(R Z2906 u128 128),(R Z7533 u95 95),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,Z5087,Z1320,Z1320⟩,⟨Z2242,(R (R Z6592 u47 47) u95 95),Z2242,Z2242⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u46 Z662 46),(R Z4638 u109 109),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1519,Z5401,Z1519,Z1519⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4821 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z5824 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3987 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1167,(R Z4919 u79 79),Z1167,Z1167⟩,⟨(R u57 Z2102 57),Z6234,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),Z7650,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4282 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1387 91),(R Z5168 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2284 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3103 u128 128)⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5531 u102 102),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2646,(R (R Z6958 u64 64) u128 128),Z2646,Z2646⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3791,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,Z5863,Z1978,Z1978⟩,⟨(R u53 Z2808 53),(R Z7334 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),Z334,Z334⟩,⟨(R u96 Z1210 96),(R (R Z4993 u79 79) u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6310,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2947 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4414,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1424 91),Z5264,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,(R (R Z6763 u64 64) u128 128),Z2433,Z2433⟩,Z3211⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4744 u78 78) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5654 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2677,Z2677⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,(R (R Z4876 u78 78) u109 109),Z1107,Z1107⟩,⟨Z2023,(R Z5994 u95 95),Z2023,Z2023⟩,⟨(R u117 Z2846 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4076 u79 79) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5042 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6426,Z2223,Z2223⟩,⟨Z2999,(R (R Z7807 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨Z1479,Z5337,Z1479,Z1479⟩,⟨Z2489,Z6819,Z2489,Z2489⟩,Z3352⟩,⟨⟨Z911,(R Z4763 u78 78),Z911,Z911⟩,⟨Z1789,(R (R Z5685 u102 102) u109 109),Z1789,Z1789⟩,⟨Z2713,Z7072,Z2713,Z2713⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4793 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5748,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R Z4896 u78 78),Z1135,Z1135⟩,⟨Z2065,Z6146,Z2065,Z2065⟩,⟨(R Z2910 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨Z1331,Z5111,Z1331,Z1331⟩,⟨(R Z2266 u42 42),Z6606,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u46 Z667 46),Z4654,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u96 Z1530 96),Z5413,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2605,(R (R Z6916 u64 64) u128 128),Z2605,Z2605⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4825 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5832 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R (R Z4002 u78 78) u102 102),Z281,Z281⟩,⟨(R Z1179 u95 95),(R Z4932 u79 79),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6250,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4294,Z546,Z546⟩,⟨(R u91 Z1391 91),Z5176,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2321 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z729 u47 47),Z4718,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u96 Z1649 96),(R Z5561 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2659,Z6976,Z2659,Z2659⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3805,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4855 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z5870,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4039 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R (R Z4998 u79 79) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,(R Z6340 u47 47),Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4478 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z5289 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6778 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z845 65),(R (R Z4748 u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),(R Z5661 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2690,(R (R Z7030 u64 64) u128 128),Z2690,Z2690⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R (R Z4880 u78 78) u109 109),Z1115,Z1115⟩,⟨Z2027,(R Z6018 u47 47),Z2027,Z2027⟩,⟨Z2866,(R (R Z7473 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z379 68),Z4122,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5052 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6486,Z2228,Z2228⟩,⟨(R u57 Z3010 57),(R (R Z7832 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4594,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1497 u95 95),(R (R Z5355 u102 102) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6836 u47 47),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3359⟩,⟨⟨Z916,(R Z4767 u78 78),Z916,Z916⟩,⟨Z1802,(R Z5691 u102 102),Z1802,Z1802⟩,⟨Z2717,(R Z7086 u95 95),Z2717,Z2717⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4797 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5794 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z7181,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3976 u78 78) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R Z4900 u78 78),Z1151,Z1151⟩,⟨(R Z2077 u102 102),Z6174,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2918 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4238,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1338,(R Z5129 u102 102),Z1338,Z1338⟩,⟨(R u106 Z2271 106),Z6634,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3088⟩,⟨⟨(R u46 Z671 46),Z4674,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u96 Z1541 96),(R Z5523 u102 102),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2610,(R (R Z6931 u64 64) u128 128),Z2610,Z2610⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3776,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4842 u78 78) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1929 46),(R Z5836 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2780 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z304,(R Z4013 u78 78),Z304,Z304⟩,⟨Z1183,(R (R Z4944 u79 79) u109 109),Z1183,Z1183⟩,⟨(R u106 Z2166 106),Z6270,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2938 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4306,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,Z5201,Z1409,Z1409⟩,⟨(R u46 Z2356 46),(R (R Z6730 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z779 u32 32),(R (R Z4733 u78 78) u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5565 u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2665,(R (R Z6991 u64 64) u128 128),Z2665,Z2665⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4868 u78 78) u109 109),Z1088,Z1088⟩,⟨Z2008,Z5965,Z2008,Z2008⟩,⟨(R u53 Z2822 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4044 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R (R Z5029 u79 79) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2210 u47 47),Z6350,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4494 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),Z5303,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6790 u47 47),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z879,(R Z4752 u78 78),Z879,Z879⟩,⟨(R Z1761 u102 102),(R Z5676 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2697,(R (R Z7052 u64 64) u128 128),Z2697,Z2697⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1120,(R Z4884 u78 78),Z1120,Z1120⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z7495,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4154,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,Z5066,Z1300,Z1300⟩,⟨Z2234,Z6510,Z2234,Z2234⟩,⟨(R u121 Z3027 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z654,Z4610,Z654,Z654⟩,⟨Z1505,Z5370,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3376⟩,⟨⟨(R Z941 u27 27),(R (R Z4776 u78 78) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1813,(R Z5697 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27564 ok27564)
