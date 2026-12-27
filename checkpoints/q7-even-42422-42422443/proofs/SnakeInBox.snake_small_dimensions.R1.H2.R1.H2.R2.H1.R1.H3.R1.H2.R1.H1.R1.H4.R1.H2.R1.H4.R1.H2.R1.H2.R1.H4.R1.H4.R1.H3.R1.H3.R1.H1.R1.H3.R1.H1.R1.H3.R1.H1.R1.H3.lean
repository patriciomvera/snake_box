import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 7674539170375017906196) (lf 90117)) (node (lf 1368103) (lf 16643981317) (lf 15571058792) (lf 1368103)) (node (lf 8486430125394151096454) (lf 112161863598126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 1022413882503069718) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3490133) (lf 990879889018322966) (lf 1646745)) (node (lf 97318390243469) (lf 112155286552604) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 12482936890) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 936849884207251512) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3473791) (lf 7231862355198526914592) (lf 14027071633)) (node (lf 1532083) (lf 136347495596060) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 139653412798566) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091))) (node (node (lf 12550627467) (lf 1035922481221517356) (lf 14765309990) (lf 12550627467)) (node (lf 855787295844221082) (lf 1026932871938015262) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305037) (lf 9372081014206750490710) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 6493929531958414721038) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3457327) (lf 6493992585651732906004) (lf 1597575)) (node (lf 3288670245) (lf 1035940073541779532) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 9371873826633658515502) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 1022431474957811738) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3514795) (lf 7969876227838769135638) (lf 13624369291)) (node (lf 26941189349391) (lf 11677319196) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 9150548933142830039098) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007367613317292) (lf 936853182742134846) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 1089564) (lf 990895282852429856) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1080990361923141660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 1135019264605585484) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 6125039685380314759180) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454295) (lf 112159112134708) (lf 127555160834096) (lf 18144022454295)) (node (lf 12685099180) (lf 138546787287070) (lf 12685099180) (lf 12685099180)) (node (lf 53332287299617) (lf 1022407284762116108) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141422) (lf 7010483402019495477262) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1613957) (lf 3473723) (lf 7231979442191768993812) (lf 1613957)) (node (lf 1400875) (lf 125353251864660) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 12482723892) (lf 1679563) (lf 1679563)) (node (lf 9150666052579048063176) (lf 1044959918857977888) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891648401540) (lf 3285391) (lf 7969714100451206758426) (lf 918828891648401540)) (node (lf 105015105904783) (lf 13690830876) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192783) (lf 126457662455886) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 1044959922079203408) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 131950455947292) (lf 990906277968871456) (lf 84023517438318590189256710)) (node (lf 855785096216887446) (lf 918829986595848222) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777753) (lf 9372081008709192351820) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 6936768482219049484300) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528777241) (lf 136347495333895) (lf 107764890763326) (lf 53328528777241)) (node (lf 1597507) (lf 1144039658134208542) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1022401787338113038) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 990888684574605326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3391821) (lf 6493947550754970746902) (lf 335897)) (node (lf 26941055131661) (lf 1135030260460388448) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 963883575726948404) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3424633) (lf 990896381961420826) (lf 3288473615)) (node (lf 97318524526737) (lf 1080976068271767580) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085573265) (lf 136353804124246) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856689) (lf 7674485122781442850828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5973155865) (lf 125353386082334) (lf 990899681167441956) (lf 5973155865)) (node (lf 34638710399019) (lf 1144016568389681182) (lf 34638710399019) (lf 34638710399019)) (node (lf 136903762043033) (lf 1035953265466703956) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 990906276626694156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013838499) (lf 1089620) (lf 8560262135479863541828) (lf 12013838499)) (node (lf 918844288368394372) (lf 123156845821996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 1022418280415428628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 990910674807488526) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 84672327663636) (lf 286731)) (node (lf 10847144904496058220550) (lf 16912539772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022435872735952918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3424599) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 130304007577741) (lf 123151745007644) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 126456320278586) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 1044959920468590648) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 8925904903) (lf 91270202834976) (lf 1543675923)) (node (lf 12550824083) (lf 1035945568885194780) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 82472767504396) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 11677319173) (lf 990895283926171696) (lf 33537319477275)) (node (lf 1548349) (lf 1144026463994478622) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 8855473106447699329120) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756220) (lf 990874390923231246) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1335443) (lf 3309873) (lf 990882087907393556) (lf 1335443)) (node (lf 7046832169) (lf 1008919575289135182) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1080959575597416494) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 15234973722) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 3457381) (lf 990906277297782806) (lf 42334217805837)) (node (lf 34637770711055) (lf 5637570588) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 13690896460) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 1022431477776384068) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 112159246352412) (lf 7969849211738563002400) (lf 46731190542357)) (node (lf 12819308711) (lf 1117024657037197340) (lf 12819308711) (lf 12819308711)) (node (lf 14564384979) (lf 9298122895628379537484) (lf 14564384979) (lf 14564384979)) (node (lf 8389566549) (lf 7231844329804901122060) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121431) (lf 8926167092) (lf 14765457464) (lf 34636831121431)) (node (lf 138551150198956) (lf 1117010363385823262) (lf 138551150198956) (lf 138551150198956)) (node (lf 193520556703776) (lf 1022420478901846028) (lf 193520556703776) (lf 193520556703776)) (node (lf 14093884496544902529086) (lf 990879888481452046) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3547567) (lf 990899680093700116) (lf 319495)) (node (lf 3959775243) (lf 136347495596039) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 688180) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 1022418281489170468) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 6789140494130157486106) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 15033171996) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192777) (lf 139651802185806) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 120960775577688) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429642899) (lf 138547525812252) (lf 1044956070567280672) (lf 14429642899)) (node (lf 1107989974287171734) (lf 1135002771930857502) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106603545) (lf 8412724217184495861838) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114800375) (lf 96766418878476) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756950164884619280) (lf 1008908580038639674) (lf 114361960628286) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1144046255204073502) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1022420479036063758) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 990895281644470286) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3359055) (lf 7305604289999667413014) (lf 1187975)) (node (lf 59926672416781) (lf 1080990363332509798) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 125351037141044) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 1044959919260631078) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 3219847) (lf 107762474844186) (lf 5435957261)) (node (lf 132503030833297) (lf 113255335444508) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 126458870415456) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 5903624713299868942348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877015) (lf 136348502523934) (lf 127554355527716) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 14362001438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 1117019159478976596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 1044956069225103372) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528894308389) (lf 15033475168) (lf 127556503011396) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 138550008840236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1022424877485293588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 5682272796012252938260) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 6936696429023057936404) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 17046757502) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 138550143057966) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022405086678351898) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3227993) (lf 990893083158052886) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 136347495153692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551566) (lf 139650460008506) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177933) (lf 1022431477239513148) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 9059942428) (lf 7674638256163890004000) (lf 10134659219)) (node (lf 29140480991253) (lf 1144031961552699420) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 7896134317226884448332) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 6936669403027247153164) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 1008901982968873006) (lf 990899681972748336) (lf 18143888187405)) (node (lf 33539064438813) (lf 1117005965339246622) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101255887) (lf 9372081021903331885156) (lf 15101255887) (lf 15101255887)) (node (lf 139104664395965) (lf 7010456380421731205134) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3473717) (lf 990888684977258516) (lf 1089541)) (node (lf 12416524455) (lf 1035941173053407310) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 9298122879135705120814) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1022418281220735008) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017453136398098436) (lf 3424615) (lf 127553416003606) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 136347495333916) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 126457528238156) (lf 16040714383) (lf 16040714383)) (node (lf 7449927727) (lf 1022431477910601798) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 8926167068) (lf 7969876233336327274528) (lf 83418980840614172431630340)) (node (lf 16577405079) (lf 1144050653250650140) (lf 16577405079) (lf 16577405079)) (node (lf 14564384919) (lf 8486529206778466173004) (lf 14564384919) (lf 14564384919)) (node (lf 7852433461) (lf 8560009903114404757516) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870927) (lf 123154362794036) (lf 990900782289698876) (lf 34636696870927)) (node (lf 69823216705583) (lf 1035951066443415582) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 1022431474018287628) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3260741) (lf 990906277163565076) (lf 1368199)) (node (lf 11611234443) (lf 1035945571099918422) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 15435874356) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007725) (lf 1022425978070679588) (lf 1007725) (lf 1007725))) (node (node (lf 783705509597364358) (lf 3391859) (lf 990888685379911706) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 16643981340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 15435874388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 127558584336488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 1089566) (lf 7674638258362913259556) (lf 2214797335)) (node (lf 1405154423310975000) (lf 125351036878878) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287332377) (lf 9371981930616901648462) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783975) (lf 7231979437793722482700) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033704600) (lf 13690830853) (lf 7674737355146901635140) (lf 15033704600)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022435872199081998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 104463134605326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3490127) (lf 6493974572352735019030) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1135039056553410672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 139646433132596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1022425978875985968) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3441021) (lf 114359544709146) (lf 9731956877)) (node (lf 1080961229026328720) (lf 1080977167783411740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 139653010145376) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 6789068428839538032652) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416458905) (lf 94566925893676) (lf 101166210285606) (lf 12416458905)) (node (lf 105016045559963) (lf 16107044894) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 1144050653250650196) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933528) (lf 5682263785514463297550) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 15301640199) (lf 127556637229126) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 9371873825534146887724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 972858890016981012) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 7969669061156398088212) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 7969714097152671875092) (lf 1597573)) (node (lf 2751782949) (lf 963882479503720524) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 8265069182209072152622) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1022418280818081818) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3408225) (lf 103364159832086) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 8265069188806141919290) (lf 14027448523) (lf 14027448523)) (node (lf 15906676909) (lf 12617277500) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 8925904924) (lf 7969822190140798730272) (lf 10403111059)) (node (lf 33538661720085) (lf 1080989262411497500) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 963882476215369804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 990876589812301836) (lf 1728691) (lf 1728691))) (node (node (lf 10478020867438799962132) (lf 102263507337268) (lf 114361021104176) (lf 10478020867438799962132)) (node (lf 68723570810925) (lf 123151745450014) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089175) (lf 1022398488668962828) (lf 2089175) (lf 2089175)) (node (lf 139104597278908) (lf 990876589946519566) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 565253) (lf 3309881) (lf 7010609506107596963860) (lf 565253)) (node (lf 15637749925) (lf 1144027564110495822) (lf 15637749925) (lf 15637749925)) (node (lf 5167996995) (lf 9298167915131978907694) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899593) (lf 1022425977802244128) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774698310208405636) (lf 3359083) (lf 7010483408616565243930) (lf 774698310208405636)) (node (lf 131404458762415) (lf 963872580610506780) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 139651667968076) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 15235334214) (lf 16175194343) (lf 16175194343))) (node (node (lf 10000416900) (lf 123154362794012) (lf 7969885240535582031904) (lf 10000416900)) (node (lf 12819161239) (lf 1080958476085461022) (lf 12819161239) (lf 12819161239)) (node (lf 14430036119) (lf 9150621000632472748108) (lf 14430036119) (lf 14430036119)) (node (lf 138555110105316) (lf 7231862344203410636812) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1318945) (lf 126452897726516) (lf 118759872987196) (lf 1318945)) (node (lf 17114325179) (lf 1035953265466703902) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 15234859020) (lf 123709890961569) (lf 123709890961569)) (node (lf 3449251) (lf 91268994875406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 335879) (lf 3260743) (lf 1044956069761974292) (lf 335879)) (node (lf 12550758563) (lf 1026943869403299936) (lf 12550758563) (lf 12550758563)) (node (lf 12248998395249496195084) (lf 17046683700) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 124809335046180) (lf 909355) (lf 909355))) (node (node (lf 927837190347636870) (lf 3539315) (lf 7674692296060883664922) (lf 927837190347636870)) (node (lf 62125695672361) (lf 112155823800348) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 17046683732) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 5903597691702104670220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 113258757996574) (lf 990893084097576996) (lf 3825410069)) (node (lf 16711622825) (lf 918836583665713182) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 1035945568885194836) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023639) (lf 990899679556829196) (lf 2023639) (lf 2023639))) (node (node (lf 2617548835) (lf 13825515598) (lf 7969930296323065118788) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 112161729380396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1022401787740766228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 990900779202691086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3375445) (lf 7231844335302459260950) (lf 1253521)) (node (lf 103915460059301) (lf 95660598870044) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 1144050653250650164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 1044959919931719728) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3359103) (lf 127553684439066) (lf 10805715085)) (node (lf 3959857203) (lf 123151745450012) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 139653278580836) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958515) (lf 7674512144379207122956) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 918828890909671468) (lf 104464745218086) (lf 32437673631771)) (node (lf 105015911276715) (lf 927853678659469342) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 9371972927815693402198) (lf 1728667) (lf 1728667)) (node (lf 1121531562716496056) (lf 81373390077966) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8412490009117514285188) (lf 15436144742) (lf 127557308317776) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 1080959575597154350) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 15234924564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522845) (lf 6789095454835348815892) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 7969687075554907602964) (lf 90119)) (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 113261375242286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1022420479572934678) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3539285) (lf 87970996813846) (lf 1646761)) (node (lf 130304007577765) (lf 113254932398108) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 117660227125306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 1022431476971077688) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 3506559) (lf 90170691190816) (lf 14027202705)) (node (lf 1466531) (lf 138546787287068) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 136355548954736) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 5682272791614206427148) (lf 811059) (lf 811059))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 127554489745446) (lf 102264984453258)) (node (lf 855787295844155546) (lf 1080976068271767582) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980386013) (lf 8486529217773582450784) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7010438366023221690382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3178801) (lf 6789140490831622602772) (lf 1204363)) (node (lf 3825541157) (lf 1080976069815566412) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1008901980485746734) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022435873004388378) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 107762206408726) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1116988373152940060) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730831) (lf 9150611983537613340730) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 1022431477373730878) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 229383) (lf 103364830920736) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 1117019159478976540) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419557713788998) (lf 1144026463994544204) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131093) (lf 6493974566855176880140) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 112159246352436) (lf 103366441533496) (lf 18144022454287)) (node (lf 138551150198956) (lf 139646433132574) (lf 138551150198956) (lf 138551150198956)) (node (lf 193520556769360) (lf 1022408384273760268) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 7231844330904412749838) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3506491) (lf 990896381558767636) (lf 1105927)) (node (lf 3154485291) (lf 126452763508820) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1080966172666970164) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 15235022880) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3375473) (lf 990879889286758426) (lf 1171471)) (node (lf 105015105872015) (lf 13825064988) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 131955220676686) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 15235416144) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 136348368306204) (lf 114359947362336) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 927837185984806942) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348821) (lf 1080977167783460942) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 7231916387398939181068) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528777233) (lf 12483338298) (lf 990900782423916606) (lf 53328528777233)) (node (lf 4765294659) (lf 1080990361923141662) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 1022405085873045518) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 96766553096206) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3440973) (lf 6936669408524805292054) (lf 598057)) (node (lf 33538393350181) (lf 1035953267547095140) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 1008919572671742004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 936839988602601510) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3449251) (lf 104463939911706) (lf 5435957263)) (node (lf 132503030849709) (lf 1117004865827602460) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 138552827412566) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 990869992742436876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 126452897726494) (lf 990906278237306916) (lf 10268893333)) (node (lf 34638710399003) (lf 13690830878) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 1080989262411497556) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 114358605185036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476983971) (lf 1106004) (lf 118760409858116) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 125355869110316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1022420479438716948) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 118756785979406) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 6125039689778361270292) (lf 548875)) (node (lf 10847144907794660253702) (lf 17046683653) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528773) (lf 126455514972206) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 124809334931478) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 3473751) (lf 990883187553255446) (lf 1812045835)) (node (lf 103915460010125) (lf 125351036698652) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 131953878499386) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315497005) (lf 15235219512) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 1105925) (lf 6789194540624220913696) (lf 1812111379)) (node (lf 31339638579237) (lf 1080981565829988380) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 139654620758136) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 5903651734897633214476) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 11678031918) (lf 103365904662576) (lf 15944730714125)) (node (lf 33539064504365) (lf 113255335444510) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843415) (lf 9298240000213807661152) (lf 1843415) (lf 1843415)) (node (lf 1711436586065690684) (lf 82472901722126) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597587) (lf 3195187) (lf 90169885884436) (lf 1597587)) (node (lf 7046897705) (lf 1026933973664432206) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1144009971320127534) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1022407286104293408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 114359276273686) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 117653515960348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 117661435084876) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 1022435875822960708) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 113258623778844) (lf 990896382364074016) (lf 46732801187861)) (node (lf 12819308695) (lf 1135039055815114780) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 9371909871923351961676) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7674566187574735667212) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 5637570567) (lf 127555697705016) (lf 34636831121423)) (node (lf 16912982188) (lf 1135024762163740702) (lf 16912982188) (lf 16912982188)) (node (lf 15101305049) (lf 1022421578413490188) (lf 15101305049) (lf 15101305049)) (node (lf 17114783983) (lf 87970459942926) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 581639) (lf 3178821) (lf 107762072190996) (lf 581639)) (node (lf 11745468587) (lf 138547391594580) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 14362001460) (lf 1663171) (lf 1663171)) (node (lf 9150666052578913616040) (lf 1022420480512458788) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 90170288537626) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 15301640220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 14362001492) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 1044959922616074328) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 8925904926) (lf 14765260832) (lf 963853893275631750)) (node (lf 1107989973884518550) (lf 102258474123294) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769431) (lf 8855446074954330406990) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 101164465455116) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164750401552) (lf 1008908580172857402) (lf 118760007204926) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 1135043453861691422) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1022425976594284558) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 103363622961166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3408207) (lf 7674539171474529533974) (lf 1253511)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 131948912214068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 15235072038) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3375485) (lf 990900780007997466) (lf 3288604689)) (node (lf 797232803100295312) (lf 963883575726948380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556881) (lf 131956428636256) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 6051198665889813790732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780629) (lf 138547391594526) (lf 990888686185218086) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 15033171998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570648) (lf 1135033558256894036) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 14765096972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 15033491552) (lf 114362497499206) (lf 55528894341157)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1022425976996937748) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 7010483405318030360596) (lf 1138821)) (node (lf 15503581351) (lf 927853682484691020) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 139649654702126) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1022407285701640218) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3277145) (lf 101165136543766) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 138546786844700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758518798) (lf 7600977394952135344186) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177901) (lf 1022435875286089788) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 94566925828124) (lf 7969786161343779700768) (lf 10403094675)) (node (lf 33538930286629) (lf 1026943867054456860) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544182333624451366932) (lf 8412643151291691417676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 1008901983103090734) (lf 107763951239216) (lf 33537319477269)) (node (lf 68723570860077) (lf 1135020364117164062) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603735) (lf 9372063008604333998182) (lf 17114603735) (lf 17114603735)) (node (lf 139104127525053) (lf 7231817309306648477710) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106501) (lf 3522869) (lf 96766955749396) (lf 106501)) (node (lf 15637749927) (lf 1117005966212005966) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 8412724199592309817390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 1022420480244023328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95117487743115) (lf 3457383) (lf 6125039693076896153626) (lf 95117487743115)) (node (lf 97318524477583) (lf 139646432870428) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 131955086458956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 1022435875957178438) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840616371656237060) (lf 5637373959) (lf 990899680899006496) (lf 83418980840616371656237060)) (node (lf 12819259559) (lf 1144052852273938460) (lf 12819259559) (lf 12819259559)) (node (lf 119311441649815) (lf 8855464088253328293964) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 87970325725196) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696838159) (lf 125353251864628) (lf 108864268189756) (lf 34636696838159)) (node (lf 69823216705567) (lf 1080987063388209182) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272225) (lf 1022435872064864268) (lf 15101272225) (lf 15101272225)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3342661) (lf 114359142055956) (lf 1630343)) (node (lf 11745452195) (lf 1135024762768031830) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 16107044916) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 936838889090973732) (lf 893003) (lf 893003))) (node (node (lf 927820697673220230) (lf 3424627) (lf 96767358402586) (lf 927820697673220230)) (node (lf 1450033) (lf 16912449564) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 16107044948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 1859804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 245767) (lf 990888686051000356) (lf 3825410071)) (node (lf 1405189058262892568) (lf 138546787024926) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66526426865737) (lf 9372062995410194464846) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089207) (lf 990896381021896716) (lf 2089207) (lf 2089207))) (node (node (lf 15033704592) (lf 13691297868) (lf 7969885260326791331908) (lf 15033704592)) (node (lf 46734412161093) (lf 11543150636) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 124809334865934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 7969876223440722624526) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3211601) (lf 6789122477532624715798) (lf 1253509)) (node (lf 97318390292645) (lf 1135043454465704056) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 1080989262411497524) (lf 130306960629957) (lf 130306960629957)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3473789) (lf 118757591285786) (lf 10805715087)) (node (lf 1080961229026295952) (lf 1135020364117164060) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 126459138850916) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974965) (lf 6936642381429482881036) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 94567060111404) (lf 990895283255083046) (lf 14563942553)) (node (lf 103916399648939) (lf 16643981342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 1144052852273938516) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933496) (lf 5903624714399380570126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044227608580) (lf 15301927012) (lf 8560262142076933308496) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 9298167914032467279916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 1022435872601735188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244315) (lf 82473304375316) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 990879888884105236) (lf 1138823)) (node (lf 3288670247) (lf 1008918475777507404) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 8412643134799017001006) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 1022420479841370138) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3440993) (lf 7674701301061115166742) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1008900880973791260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 9150512904345811009594) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 15235252284) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 9060122652) (lf 101165807632416) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1117018059967332380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 1008918473160163404) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1108019663920054450) (lf 8559982881516640485388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478020867438799962124) (lf 425989) (lf 990910677089189936) (lf 10478020867438799962124)) (node (lf 68723570810909) (lf 125351037141022) (lf 68723570810909) (lf 68723570810909)) (node (lf 2089167) (lf 1022399588180606988) (lf 2089167) (lf 2089167)) (node (lf 139104060407996) (lf 84671925010446) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1155205) (lf 3359035) (lf 7674692292762348781588) (lf 1155205)) (node (lf 12416589993) (lf 117656804573268) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 9298185929530488422446) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899561) (lf 1022431475360464928) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3391851) (lf 7231844337501482516506) (lf 918813498284261508)) (node (lf 131403519221903) (lf 1026922976333217820) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 13825114190) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 1022435876628267088) (lf 17114734831) (lf 17114734831))) (node (node (lf 10201768068) (lf 125353251864604) (lf 990900780410650656) (lf 10201768068)) (node (lf 16577454247) (lf 1116987273641295902) (lf 16577454247) (lf 16577454247)) (node (lf 16577650839) (lf 9298194953222417596492) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 53328528793629) (lf 131950321729588) (lf 14765490236) (lf 53328528793629)) (node (lf 140200551866543) (lf 1080989262411497502) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 666610816820346894) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 6936768483318561112078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3293511) (lf 14765162516) (lf 204817)) (node (lf 12550758539) (lf 1035951068658057312) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 1035940071326974004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 1044959919126413348) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3252619) (lf 103364428267546) (lf 1187857)) (node (lf 11215841098488869093392) (lf 963882476215304220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573321) (lf 123159664394326) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 6051171644292049518604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 9060384798) (lf 101166076067876) (lf 5972893717)) (node (lf 16711622809) (lf 927843783054671902) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 1080981565829988436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 3422855203) (lf 13825064967) (lf 990906280384790596) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 113261241024556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132933) (lf 1022405086275698708) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 108861181181966) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384593) (lf 3391829) (lf 7305631311597431685142) (lf 1384593)) (node (lf 95119232770189) (lf 3489906716) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1144052852273938484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 15235153968) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3383707) (lf 6493992592248802672672) (lf 11879456909)) (node (lf 3959840803) (lf 125351037141020) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906933904) (lf 131956831289446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 10404098780955983101962) (lf 1008900883457245228) (lf 108862791794726) (lf 10404098780955983101962)) (node (lf 105015911276699) (lf 112155823800350) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 9298194958719975735382) (lf 1663131) (lf 1663131)) (node (lf 1121530463204868280) (lf 5682272792713718054926) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1026913085091496068) (lf 16107044869) (lf 1044956074325377112) (lf 1026913085091496068)) (node (lf 127008023044291) (lf 102266258800686) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 1022401787874983958) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408159) (lf 6936669407425293664276) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 990876590349172756) (lf 548871)) (node (lf 10846892702916925472774) (lf 16912449541) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489772093574) (lf 11677630510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1022425977131155478) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 90170020102166) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 5637390364) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1022435875017654328) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 6789149504627947126816) (lf 7674638256168252850316)) (node (lf 1466515) (lf 139646433132572) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 138554572243056) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 5903633720499123699724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 1135001673023848492) (lf 990893084902883376) (lf 18143888236565)) (node (lf 846779546229620890) (lf 1117004865827602462) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980353229) (lf 8855464099248444571744) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 7231799294908138962958) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3211569) (lf 7010501419716539875348) (lf 1335435)) (node (lf 7046766629) (lf 1117004866700378188) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1026916379263664174) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 124809334964250) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3391845) (lf 990900779739562006) (lf 1155085)) (node (lf 26941189316623) (lf 426012) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 9298239979323086733370) (lf 14027448463) (lf 14027448463)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 1105948) (lf 7231979448788838760480) (lf 1220629)) (node (lf 12416606375) (lf 1135033558256893980) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713788950) (lf 8486466156383682871372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 6936696424625011425292) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 113258623778868) (lf 114361557975096) (lf 34636831121435)) (node (lf 16912982202) (lf 1008923970718318622) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401054597152) (lf 1022413881831981068) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832141374) (lf 7674566188674247294990) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 122887) (lf 3522875) (lf 8560145015501272629268) (lf 122887)) (node (lf 3959791659) (lf 126452897726548) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 13690830900) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 1022408385884373028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863553039) (lf 3408241) (lf 8560009910810986151962) (lf 43433863553039)) (node (lf 131404458746023) (lf 688156) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 136353267253326) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 120960775381080) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044749778950) (lf 136347495137287) (lf 990910676015448096) (lf 10256777031044749778950)) (node (lf 1107989974287270038) (lf 1035923578652311582) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106603593) (lf 1144027563506171982) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 7674638245168773726220) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625473221738958618640) (lf 918836587491065914) (lf 108864402407486) (lf 10625473221738958618640)) (node (lf 13356277955) (lf 1117019159478976542) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022407284896333838) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 990893082621181966) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 7010456384819777716246) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1117018060839911524) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1080977167783411764) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941707) (lf 1022431475763118118) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3473785) (lf 7674728324857902694426) (lf 2214731789)) (node (lf 132503030849681) (lf 1135019264605519900) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085556937) (lf 139652339056726) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789224625) (lf 78074720927756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 131950455947294) (lf 1044956070835716132) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 13825064990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 1117018059967332436) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456473) (lf 990910674673270796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8338730055520019054755) (lf 14362001413) (lf 1044956072983199812) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 126455380754476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 855765299705135124) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 14765113358) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 6493974571253223391252) (lf 286739)) (node (lf 11745419427) (lf 17046741118) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 131953073193006) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1044959918186889238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3178841) (lf 990888685111476246) (lf 1812062219)) (node (lf 130304812884133) (lf 126450682544156) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920481182758551622) (lf 136351925076026) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177957) (lf 1022424880169648188) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 1089543) (lf 7231916398394055458848) (lf 3422724115)) (node (lf 31339638579221) (lf 1117010363385823260) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 139654889193596) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025429) (lf 927837189810274350) (lf 990896383437815856) (lf 33537051025429)) (node (lf 33539064504349) (lf 1008919572671741982) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843407) (lf 9298194966416557129828) (lf 1843407) (lf 1843407)) (node (lf 14020088513050675347516) (lf 5903651735997144842254) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597603) (lf 3375413) (lf 990883187419037716) (lf 1597603)) (node (lf 11342766245) (lf 1026933973798649934) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 8486466139891008454702) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 1022408385615937568) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 118757322850326) (lf 81000833945388945089052676)) (node (lf 105015240155307) (lf 125351036878876) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040714439) (lf 123158993305676) (lf 16040714439) (lf 16040714439)) (node (lf 8523735143) (lf 124809335308356) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 113258757996572) (lf 8560145022098342395936) (lf 83417800140907063963435012)) (node (lf 16577454265) (lf 1144046255204073500) (lf 16577454265) (lf 16577454265)) (node (lf 14564384967) (lf 8412724216084984234060) (lf 14564384967) (lf 14564384967)) (node (lf 7852564565) (lf 7969714092754625363980) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 9060384820) (lf 104466221613116) (lf 17044242358287)) (node (lf 1564735) (lf 1144031961552699422) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1022424876948422668) (lf 15101305041) (lf 15101305041)) (node (lf 17114718399) (lf 6125057700878335901710) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171591) (lf 3195205) (lf 990900779605344276) (lf 1171591)) (node (lf 11611234467) (lf 138547525812308) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 15033172020) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 1022421580024102948) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 3506545) (lf 990883187821690906) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 15435874332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 15033172052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 14496325720) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 9060122654) (lf 127554087092256) (lf 1253401)) (node (lf 1515577) (lf 426014) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 9298167932724164952142) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 990895281510252556) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805772432) (lf 1026922978548154426) (lf 14765506622) (lf 10805772432)) (node (lf 14161600707) (lf 1144050653250650142) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 936826794463068174) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 7969849201842958352398) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3440975) (lf 990876590483390486) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 136347495596084) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 1022418282294476848) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3391869) (lf 108861986488346) (lf 5436088337)) (node (lf 1080961229026328744) (lf 1008919572671741980) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579089) (lf 136354475212896) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 6124985642184786214924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393365) (lf 138547525812254) (lf 96768163708966) (lf 12416393365)) (node (lf 105016045559987) (lf 15301640222) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1144040757645852756) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 127552744914956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88253503491431971867082756) (lf 15301640197) (lf 118760544075846) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 9371864818334892130348) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 936830092997951508) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293463) (lf 6789077440436839301140) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7231844334202947633172) (lf 1204357)) (node (lf 8486285992611741450374) (lf 112159112200268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 7600977388355065577518) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1022408385213284378) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3318163) (lf 7010609507207108591638) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 139646432690204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 8265060181606887161914) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484325) (lf 124809335242812) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 95666437472284) (lf 990888685782564896) (lf 12013707411)) (node (lf 33538930286613) (lf 1080987063388209180) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 9298086866831360507980) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 1116988374025961518) (lf 108863462883376) (lf 33537319477261)) (node (lf 68723570860061) (lf 1144027563506122782) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114603727) (lf 9372081032898448162936) (lf 17114603727) (lf 17114603727)) (node (lf 139104597410012) (lf 7674539167076483022862) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 172037) (lf 3227961) (lf 7969822183543728963604) (lf 172037)) (node (lf 11879653541) (lf 1135020364721520718) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 8486511175887282241582) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1022421579755667488) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3506535) (lf 6493974574551758274586) (lf 112711552835723)) (node (lf 131403519221927) (lf 12482723868) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 124809335324742) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 9060384796) (lf 107762877497376) (lf 83572884127876)) (node (lf 12819259543) (lf 11543085086) (lf 12819259543) (lf 12819259543)) (node (lf 14430134423) (lf 9150611993433217990732) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 6493992581253686394892) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551816850933027127318) (lf 125351036878855) (lf 114361826410556) (lf 10551816850933027127318)) (node (lf 69823216607263) (lf 1135030259721961502) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101206689) (lf 124809334849548) (lf 15101206689) (lf 15101206689)) (node (lf 3326211) (lf 7674593210272011567118) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139271) (lf 3162439) (lf 990910675210141716) (lf 139271)) (node (lf 12550791339) (lf 1135024762902249558) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 16643981364) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 1022431475628900388) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3473779) (lf 101165404979226) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 17046683676) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 16643981396) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992432) (lf 15571116136) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 1105950) (lf 96768029491236) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 139646432870430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103971162662587912732344344) (lf 9372081009808703979598) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 8560145011103226118156) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108083344) (lf 13691314252) (lf 990900782826569796) (lf 123156108083344)) (node (lf 55530505183301) (lf 1080958476085526572) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 1044959917650018318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 990899679691046926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3244369) (lf 6936696430122569564182) (lf 1384581)) (node (lf 103915728511147) (lf 1135043454599921784) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 1117024657037197364) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986468854513834) (lf 1022435874480783408) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11879456911) (lf 3506557) (lf 1044956070164627482) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1144027563506122780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 131956697071716) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958563) (lf 7010429357724455305228) (lf 958563) (lf 958563))) (node (node (lf 14564139161) (lf 11543085061) (lf 103365233573926) (lf 14564139161)) (node (lf 103916399648923) (lf 16912449566) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 8855446079352376918102) (lf 1810635) (lf 1810635)) (node (lf 1121531563521802424) (lf 7010429358823966933006) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125905692565667) (lf 15435874309) (lf 118761215164496) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 9372080991117006307372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 124809334915092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391773) (lf 5903651739295679725588) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8560009907512451268628) (lf 1204359)) (node (lf 3825541159) (lf 1026932874152804428) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 8486430111093989425198) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1022421579353014298) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3473761) (lf 104463671476246) (lf 13624270987)) (node (lf 1433647) (lf 1080958476085461020) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 9371873833230728282170) (lf 14027448519) (lf 14027448519)) (node (lf 16980484269) (lf 12617474108) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 102263507337244) (lf 7010609512704666730528) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1135032458745249820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1026932871938080844) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 84671790792716) (lf 2007157) (lf 2007157))) (node (node (lf 10478020865789331144716) (lf 1089588) (lf 118759067680816) (lf 10478020865789331144716)) (node (lf 68723570745373) (lf 131948912214046) (lf 68723570745373) (lf 68723570745373)) (node (lf 139653010866382) (lf 1022401787203895308) (lf 139653010866382) (lf 139653010866382)) (node (lf 1139544861982818492) (lf 6051252710184853962766) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1220741) (lf 3391803) (lf 990895282047123476) (lf 1220741)) (node (lf 15637815465) (lf 123154228576340) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 9298194936729743179822) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 1022435873407041568) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 7305631313796454940698) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 1080966172666970140) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412361) (lf 117661569302606) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 120960238510160) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 125353386082332) (lf 108862389141536) (lf 1237015)) (node (lf 16577454231) (lf 1135001672419213342) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 9371981929517390020684) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 990883186882166796) (lf 8523817079) (lf 8523817079))) (node (node (lf 53328528793625) (lf 131950455947316) (lf 127555966140476) (lf 53328528793625)) (node (lf 17114325167) (lf 1117018059967332382) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 1022398488803180558) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 7674638246268285353998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3342663) (lf 127553281785876) (lf 335889)) (node (lf 6862972516324592599178) (lf 1080987064797626464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 1080976068271767604) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 15235055652) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3375481) (lf 7674701303260138422298) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 1008918473160097820) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595529) (lf 126458199326806) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 6493893502061884063756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825475609) (lf 123154362794014) (lf 103365099356196) (lf 3825475609)) (node (lf 136351858360472) (lf 1026922976333217822) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930391) (lf 1144031961552699476) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 990900779068473356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 13825531982) (lf 8560226106682844512324) (lf 11208532131)) (node (lf 125907571876035) (lf 11543412780) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 1022407285298987028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 990906276760911886) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3424597) (lf 7674566193072293806102) (lf 1646737)) (node (lf 103915460059277) (lf 102258473943068) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 112162668904506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1022420481854636088) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3408255) (lf 6789140497428692369440) (lf 14026940557)) (node (lf 3959840787) (lf 126450682986524) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609772716176) (lf 136354877866086) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 990873291277369356) (lf 974931) (lf 974931))) (node (node (lf 10404224881745549475850) (lf 1008900883591462956) (lf 114360350015526) (lf 10404224881745549475850)) (node (lf 105015911211163) (lf 963882476215304222) (lf 105015911211163) (lf 105015911211163)) (node (lf 14161633435) (lf 9150666042126304673878) (lf 14161633435) (lf 14161633435)) (node (lf 1024123) (lf 5903633721598635327502) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 16107217008) (lf 14765719640) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 1022405086409916438) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490079) (lf 7010456383720266088468) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155659) (lf 3326241) (lf 8559982885914686996500) (lf 155659)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 117659421818926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1022431474689376278) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3408215) (lf 6789149499130388987926) (lf 1138699)) (node (lf 130304812916909) (lf 117653515780124) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 125356808634426) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 124809335210040) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 9059926021) (lf 7969741125347505913888) (lf 1204243)) (node (lf 12550824099) (lf 1026938369496236060) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 139654083887216) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 990874390789013516) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 95666571739182) (lf 101166881374256) (lf 18143888236557)) (node (lf 855786745484361882) (lf 1135019264605519902) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218701) (lf 9298185957018279116896) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 7305586271203111387150) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3244337) (lf 7231862348601457147924) (lf 1597579)) (node (lf 3825606697) (lf 113258758045774) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1035923578652622894) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 1044959918455324698) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143965709) (lf 3424613) (lf 108861718052886) (lf 42333143965709)) (node (lf 34637904994319) (lf 112155286732828) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 113263388508236) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 1022425980218163268) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801122323) (lf 112159112134684) (lf 7674701306558673305632) (lf 46732801122323)) (node (lf 12416606359) (lf 1144040757645852700) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419007622332438) (lf 8855401037858544992332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 7010483400919983849484) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 113258757996596) (lf 1044956072177893432) (lf 18144022421519)) (node (lf 138551150198956) (lf 1080981565829988382) (lf 138551150198956) (lf 138551150198956)) (node (lf 193520556769312) (lf 1022418279878557708) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832075838) (lf 7969714093854136991758) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 188423) (lf 3350935) (lf 104463537258516) (lf 188423)) (node (lf 3959808043) (lf 136348368306260) (lf 3959808043) (lf 3959808043)) (node (lf 1695947) (lf 13825065012) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 1022413883442593828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 3441009) (lf 87971265249306) (lf 43433863667727)) (node (lf 131403384938639) (lf 14362001436) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 138552290541646) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 124809335472216) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429659287) (lf 138547391594524) (lf 118757993938976) (lf 14429659287)) (node (lf 1107986675349635222) (lf 1080959575597105182) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 9371909873022863589454) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 990888684440387596) (lf 7986798679) (lf 7986798679))) (node (node (lf 87046200935750735069642768) (lf 102263507550266) (lf 990906279982137406) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1135039055815114782) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1022413881966198798) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 101164599672846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3490125) (lf 7231817313704694988822) (lf 1106053)) (node (lf 33538393350157) (lf 1135032459349426276) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 1144027563506122804) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 124809335062566) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3187075) (lf 990899680496353306) (lf 3288473613)) (node (lf 132503030833321) (lf 1144026463994478620) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 125359358771296) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 5682263784414951669772) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393367) (lf 136348368306206) (lf 14765293604) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 688158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 1080990361923141716) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775456441) (lf 118756651761676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 15033171973) (lf 14765555780) (lf 1351717)) (node (lf 1026932878448541828) (lf 131952938975276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1022421578950361108) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 127552879132686) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 6789122476433113088020) (lf 548899)) (node (lf 127005338427555) (lf 17046683655) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 136351119769646) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 15234940950) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3211609) (lf 96767089967126) (lf 2885804043)) (node (lf 130304812884109) (lf 131948911771676) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 138550948364346) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 1022425979681292348) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 8925724700) (lf 7305703374689027883040) (lf 1812127763)) (node (lf 33538661834773) (lf 1135024762163740700) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 927853679062138956) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 6789095450437302304780) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 95666437783598) (lf 104465416306736) (lf 33537051025421)) (node (lf 68723570860085) (lf 1080977167783411742) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089185) (lf 9371981942711529554020) (lf 2089185) (lf 2089185)) (node (lf 1711436585663037500) (lf 6493947546356924235790) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 91269397528596) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1035941172919189582) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 9150548926545760272430) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 1022413883174158368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 14765178902) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 131948911951900) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 125358016593996) (lf 13893165199) (lf 13893165199)) (node (lf 7449927759) (lf 15235317828) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980732527781374738436) (lf 5637373957) (lf 104464342564896) (lf 83418980732527781374738436)) (node (lf 12416508055) (lf 1135043453861691420) (lf 12416508055) (lf 12416508055)) (node (lf 16577667287) (lf 8855446073854818779212) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 990879888347234316) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870935) (lf 123154228576308) (lf 107764756545596) (lf 34636696870935)) (node (lf 34638576082975) (lf 1026943867054456862) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101304993) (lf 1022425976460066828) (lf 15101304993) (lf 15101304993)) (node (lf 140204243271870) (lf 7305649321597894688782) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1237127) (lf 3227973) (lf 108861583835156) (lf 1237127)) (node (lf 12550774955) (lf 1026938371710943318) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 15301640244) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 1022424878559035428) (lf 893027) (lf 893027))) (node (node (lf 113811198697611) (lf 3359091) (lf 91269800181786) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 16107044892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 15301640276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 15235481688) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 245765) (lf 7231916400593078714404) (lf 1677910037)) (node (lf 66524279119913) (lf 112155286732830) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 9371972923417646891086) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 103363488743436) (lf 2040055) (lf 2040055))) (node (node (lf 123156108083344) (lf 1135009369605242938) (lf 127556100358206) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 1144052852273938462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022431474152505358) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 990896381156114446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3457359) (lf 84672461881366) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1135039056419192944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 138546787287092) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1022424879364341808) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3416479) (lf 990906277566218266) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 1035941170838618140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 138553498501216) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367650955440) (lf 6493920523659648335884) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563877013) (lf 139647037456414) (lf 990893084231794726) (lf 14563877013)) (node (lf 105016045559979) (lf 15435874334) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150593986187843141784) (lf 1117024657037197396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 5534689832924518449166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 14765572166) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8855364991469339918380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1022431474555158548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326231) (lf 7305586274501646270484) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7674566191972782178324) (lf 1335429)) (node (lf 1384489) (lf 112159246417996) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 927837186387722286) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1022413882771505178) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3375457) (lf 990895282181341206) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 11543085084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 9371864826031473524794) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676941) (lf 1044959920737026108) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 95666571690012) (lf 96767761055776) (lf 14161191059)) (node (lf 31339638464533) (lf 1035953265466703900) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 9371873843126332932172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 33537050976269) (lf 1116988373152940039) (lf 990906279042613296) (lf 33537050976269)) (node (lf 33538661785629) (lf 117653516222494) (lf 33538661785629) (lf 33538661785629)) (node (lf 1761487) (lf 1022395190134030348) (lf 1761487) (lf 1761487)) (node (lf 139104597409980) (lf 7969687072256372719630) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 303109) (lf 3277113) (lf 101165002326036) (lf 303109)) (node (lf 12416524453) (lf 1135020364855738446) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 8855446057362144362542) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1022424878290599968) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3309929) (lf 6936696432321592819738) (lf 112711552868493)) (node (lf 105015240155279) (lf 102260219002908) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 138552156323916) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 1044959921408114758) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 123154228576284) (lf 7674737335355692335136) (lf 83572884127876)) (node (lf 12013854871) (lf 918828887084204062) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 9371972922318135263308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 7010501415318493364236) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551816850933027127310) (lf 126452763508788) (lf 990910677894496316) (lf 10551816850933027127310)) (node (lf 12819325103) (lf 1144037459110920222) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 1044959917515800588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 990883187016384526) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3211591) (lf 118757188632596) (lf 204807)) (node (lf 11745452171) (lf 1026943869269082208) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 16912449588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 1022435873675477028) (lf 909411) (lf 909411))) (node (node (lf 927837190414786694) (lf 3506547) (lf 7010609509406131847194) (lf 927837190414786694)) (node (lf 62125695688745) (lf 927853678659469340) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 16912449620) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 5682236762817187397644) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 112159246352414) (lf 6936804524210208047140) (lf 2214797333)) (node (lf 1405189058262794264) (lf 12482723870) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048106303450790821912) (lf 1026938369496236116) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023655) (lf 104463000387596) (lf 2023655) (lf 2023655))) (node (node (lf 123156108083344) (lf 13825064965) (lf 108864805060676) (lf 123156108083344)) (node (lf 55531042086981) (lf 102266124582956) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 15234875406) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 107761669537806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3342673) (lf 7010483406417541988374) (lf 1646725)) (node (lf 97318390292621) (lf 1144050653250650119) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1135039055815114804) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 124809335144496) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3539325) (lf 14765211674) (lf 14026940559)) (node (lf 1466419) (lf 117653516222492) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 136354743648356) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 7231790286609372577804) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 11543814188) (lf 990896382766727206) (lf 1269787)) (node (lf 103916399583387) (lf 17046683678) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810587) (lf 8486529212276024311894) (lf 1810587) (lf 1810587)) (node (lf 9187586568371679461560) (lf 990873291411587086) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 774711505958748292) (lf 15436128358) (lf 14765654096) (lf 774711505958748292)) (node (lf 118211393167559) (lf 927837185984856110) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1044959918052671508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 6125012668180596998164) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 87970862596116) (lf 1335431)) (node (lf 7046766631) (lf 1035940073407561804) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 9298086850338686091310) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1022425977399590938) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 3490145) (lf 7674728322658879438870) (lf 11476885643)) (node (lf 26941189349415) (lf 1144008871808172060) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 1008908577555513402) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 1022425979815510078) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 229381) (lf 7674692299359418548256) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1144039658134208540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 1080976068271833164) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 6051252709085342334988) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799912972) (lf 1105972) (lf 14765391920) (lf 10478020867438799912972)) (node (lf 139100906021037) (lf 136347495596062) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 1022405085738827788) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 6493974567954688507918) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3440955) (lf 103364025614356) (lf 1351813)) (node (lf 15637881001) (lf 123154362794068) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 9372062977818008420398) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 124809335013408) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891447050372) (lf 3506539) (lf 7674566195271317061658) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1116994970222805020) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 123159127523406) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 124809335406672) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256524826167014998022) (lf 126452897726492) (lf 7969930276531855818784) (lf 10256524826167014998022)) (node (lf 16577257623) (lf 11677319198) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 9372062994310682837068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 91268860657676) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528793617) (lf 136348368306228) (lf 990899682912272446) (lf 53328528793617)) (node (lf 139650796044462) (lf 1135032458745249822) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013430876934635680) (lf 1022399588314824718) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 7969786151448175050766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3375437) (lf 5903651740395191353366) (lf 598033)) (node (lf 1417261) (lf 1080987064931844192) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 1144026463994478644) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 109412288176133264657432618) (lf 1022413883576811558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3408249) (lf 7969849208440028119066) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 1026932871938015260) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353743) (lf 131955757547606) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 6936615359831718608908) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972959257) (lf 125353251864606) (lf 990896382632509476) (lf 5972959257)) (node (lf 1531963) (lf 1135009369000722462) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1080987063388209236) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 108861046964236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 688133) (lf 114362363281476) (lf 11476967587)) (node (lf 125907840311491) (lf 117659287601196) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644037) (lf 1022413882368851988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 114358739402766) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3473749) (lf 7969714098252183502870) (lf 1384601)) (node (lf 103915728511141) (lf 245788) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 113262180548666) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 1022425979412856888) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3441023) (lf 7010501426313609642016) (lf 11879587985)) (node (lf 11289668610479358230546) (lf 131948912214044) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728595) (lf 138553901154406) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8559955859918876213260) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1026915281966759980) (lf 118758396592166) (lf 12550627475)) (node (lf 855787295844221098) (lf 1008918473160097822) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120960373571738) (lf 9372062999808240975958) (lf 120960373571738) (lf 120960373571738)) (node (lf 1040507) (lf 6124994650483552600078) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284316102788) (lf 16107233392) (lf 127557845188696) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 9371783754641110941742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1022407285433204758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178785) (lf 7231817312605183361044) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p34037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d0c0324f9d9f5a3ec42f98fae9e3f01949a180b089bf1af426f86e69db73c7c01d803f1db603947ce4f1f807600fc78f53638d761eba9b0c03d0076010477f85d11ded3c7e06f80dd1e3d4d7e35c8608a6bb1d342ae8770a6b3171c9ac48b19162238c436535b86020d0a9acc7350c66179a9abc8cb11514c6e35685f48f87236c3e18064900f21dc0e38847100d1346268931b00c94d5659f83b116ad4d4e45388e311e14d460b3808485630ac410a534f911a1f9647387e4a69b1594042532f82e24cba468c8ef11a21c129a5d34b17ae0e3c5e9534b87260e646205349838e4cd699a87e8a68b4d140979347911e1f7647487dca66f4cdc0e55345882a156a9a1d3330f814d0640181caa67f05749485285821205023e6d2850f994cf61d88c10a677013c028834a91a7238c46987049123236c44853398ffe1f5647387d4a66f224499ac8db1005222e3a38523111617d2439c873266723a43e6533182e64cbe07f8084a65b05a41a3532b809e01441a35329885a1dc2993c10101094c963b881750ee54c8e3e688e90fcd4c8643c8514a63f295c52c8084901701940f7880b0f814c762ad87c580ca1f14449531b8f86236c43a531981ee021298bc17501090b3e17186bf059d4c5628183cd07fd4c4e1a583430232059c0a55311a5e215fc33a850b0a120944126802ea61f06ec2d443bb8d920eea986c7510d821eba444c8e311114c2e4508870a61305d411d930782060212982c849108922ce46588b2a60723e441d87a38efe1e8c37f8364a60348fc47552ff8daa0b4c16552fd81060bd297dd2bf0ce94be6477889890d323ec43445f98b8a17e297bc7430d5a1e8297ac21305994bce07a80d2a5e319bc38a857ea5df0fb42fa52ed8d1602a491e52eb84760d72963c0a907ae1172904d207070a48241838309258d1fc647387f0a5d32014973c7c500c9481e339825904b6481a45dc803106b236c41a4839917623bc4354819912a20e23dec7bd10314b9634886e6a5c71a9c3d052e1917a197a96fc6930893111c22452dd8a1200ba3dbc7b711d94b6e25d86d6a5b3095433a47a78efe1e9a96bc25b03020e1244fc3fd03a51eee35987a68ad71af493b45678f76227a178c567010215aa176c2f100f60bb296ac6930755112635e8674888b1124222802ea5a71dfc3c292a325a31dfc3a186ad0f454b3e2e486c307fa1d5430652cd887a4aba636c72918d91e3e34387290f1d0eee1dd87ae877b0ef43d752cb8b92173410a48b98f7a22e432f52c7889a4b1a964c0a102fe4b1e225802ea58b110c21f802ea5870e7c34e8292a5834a8447f52bf8b96173401752bd86020e1a95dc7450f414ae647988659196219295bc5870d361e6a95ac6d5256723b447788c4a563483446152af8d3e49da956c6a725571dfc3d152a98b8e1cdc34a85e8a54f095416752a58b8e1a6493b52a3a52a23e2950c8e311614846908865e8bf30fb42fc488b9166232c445529f81f60bca94ec6550cba1b5c1508490a537140429147a18efe1e8294cc8f911f6217a94bc17506b94a5647d88ea9043232c410529381b2035c011807902954a461ab8065106e1f1646087c4a51f0c1438d811d06894a361e28400856b01442ff82b504294a2e01f822d03ba07ea944c0ff03ad02e601d828501714a1e3ee928591d22002941c0e50389045e08b81150e3544fe35f80c101721a4404b82570ce904ee01e813a83a71d5c0e951398a5214bc38d5137a26e44e4206913ea26f103c20c9136a50300f40b680848c0717243018674a4ff07740fc527d8472191a93dc0510496093410a44a98d2e1a4432242bd89520f2c1ff425d857a0df40f1825ca40b481493c8405080612741e28478a4f3107c2108478a40b12a49025277849e19d293ac6c324e710f433a527180a208c40424135822604d2937c18306fa15ec33a526d822605b409a526b84961a7c934c4410ce9499e0b881cca4cb45343689142a4c70a1417a52618516497292fd25d01761a7c149525d807602e2405c8e9101521560b881d48003002c001800100ca0fbc3df883d91ce21523fdc83d11de1fea92dc7bd11d61e3292cc3af018e06da92bc24f05320a4c1c2809301f602ea92ac1eb072e1ee2929c6950e6e1e5a928c42f0109493e394877f0e8a1404926d24b0f1a23ac3de883b119e0d9432d8704a497193c32a870506ca492646988e3107d491e08881388f730f5c39680a90b86176445387b91036218c90d865d08b9491603c8568a487219c32f87bb117d490628085430a4548fe47d883a89f348a42d144f389e601f427c523d897210dc22d521b8d16486a90ac5c30e5e1a1490a523b8a86168a91cc5c70bcd48de3f488db0fb148d63ac871aa46711042bf52318d3611043ce922f8e1615fa916c4290ee148ae180871aa453483444b52278e561a241cc8786a44b0c041bf521d8efe4872911c77f02f2487690e87bd11d61e2437986f90f4a0d9c910c8fd243f23bc41e521d8efe20ec47c83670dfe1e9290dc0a904e1486617c8364a42f0c0412a837ea42b07ac2ec52138972168a908c8ef1175483e1e2841f0e6a0f92906c8fb11f1482e3dd8902a41315fc38c8384a40f15fc284850b005d074e2e486c5042618320e8c1d100f2074a902c3cb080d480e21b83ed0919190e03c807f05e9190632080830c85) (ReplayFast.packedGroup 6 0x14c98a42cf84960b3a15ac22f056902e607d80b8a51b014c94652c3849e4b0a9cac6b325750af602982bca4ff08b493f425d813e0972936c03d24d904d601e8134a4c3024c930421580a20852201c0530805101e02984068803014c20043ff80a60ffa202c053080907e601f81f8a463161491840bf807602fa05dc03b017507962e681e4879f172c1e74139807a04e206ac04d01a9036602680d88c1b17243065247807a491a0a5c04f0295035e02680d681a3013406840d3809a034a05ec03b0179030601d80c0826f00f409b45e98b8e17a22f6c5c70bd9182e2e4860a8c13172430446078b92181a0fbc03f03ed07fe01f81fe83f700fc0fd41fd807e07f21f1c04107c50f8602083e087cf01041f343e580820f921f4c04107d1489e3be92268bd7171c2f545ef8b8e17ba9c0c04d27014d663469358a6d71a4c9b552cb80a24b2a907c041241d20e641c865e9e77099c1318f3aa6ef0ed49bb47b18f6200429c9c0ef09a31034268539181a2026c9c7c09d0ce94e368c186d122f94e2e7f381a321f120ee41d88fb11ba1d7a9c4cd0518220b545f453878806172c1e6871a9e0b3c147f5818b20bd482e38d812324154e162828507005d4e0e89191b50b4246e2905c67124154d160ad80392689482e33780a3257d21c635685f68f531dfc35984910f52482c438538181ee126c9be537f8e121c3c3b8537d813a034a9bdc04d00a20b32486c5c9042624329bcc7350c661dc2136c68503d609b29bbc6b10e861ea29bac5cd0ce207ec14a53718b8617146c6536f886e12e4248536d85d2138a6bdc7430e8a35ea8bccfd1054a45e2873c35b21cd4cb63a7835b265a1de29a6c35b028e0d1a2f3c735245a179a981d0d3030e3d223bdd037030a43523bcc7790e0e1dea97cd12d0b7d4a567a99043032244aa92dc17303ad48662118429079d44b62b1934c9e3306140c88f18a24b05a40b38774a1ff158429f50e786b20212861ccff07da338a85dc74f0c7e0d643b950b38ac615dc2df50799f1a3b640c58f729f473e8c83c81ad217541168619081035a3ea2820d04921ce062c7ac502596ea33bc0dd8ad2a0171af426b86ec89c71af427186ec9f3b211442490fe9c6b1df471a4f37a41a228a476d2f911d9243e0ac92908f7b1ef441d481d8e4e1a043c3c77d0f0d206e2e4890c80cf019c4ce431b8e924d8a033c06726d6281c0209359007e27bc4bb839903d60c6c9b8478d8e920eea2bec8cb1039114e8ae903f062e468a18dc06704aa4dac9b74067933a019c18d8a0700824d64395870f0efa27bc4c589c30d020e3c3c688eb11f620ec76d83ad0762243a033c99d00ce01d418d92cb0e1e01c440d90250e1e15f4506898b12423d54229481b940e01049ac89ef0e4e0c6c2e489f70e1e4dd440d4f218316384218dc31b13391e263be87889db7091c90c4de7a1663c840c5900a921b18b43a5935e86373cdc18d48f984ea19d218dc04126b20c6c4f748bda03e229e799818b218d0c6e3a78a0700e201d418d82eb1152206c1d1803f12ee0e640f5915c903701c403a82eb0d02170c39583010afa28344bb839903d6262c4fb86b504861d0c45e83ad26da19b4374860f0baa228c45388fb11c622b440d85f7054609b245ec6810efa27dc3a1898b0d6a01d40338017042a170c038801301a2254445e860f0baa23e445148bd93ee019c00c803f00ee1ba435e89d90802031c7ce48a98c5a1ae4374457d87724d8a18dca070afa22a418d88bd13160ec44e148bd8d021cac3be937686371d3c4878a070afa22a434085c30e561df403880310026019c3ad83ad121a262c4e1838f048e0be406883651db620ec47d88a3105a17642ea831b063e105c0ac822b252122a63a7803b007e093c14c88bd121e262c4908f551151243e9b18a0c915300f401d803f115122f6038801300ce0dc4068803d007600fc881902b1f663cec48790ca8afb281c340874f0e561df445e9363141a262c2be89c3071e091c17c83b124b515f63a7803b00ce005c01f80750602093c1c382951242379c31686db042a49dc1a1876b0afa1c6a6f3c98b1bce3d561da89509ea34a54981486f919621ba6f3c03d0076379c2e890451eaa06448964de7807a00ec0209041224a06447a848bd917a18b44fb83ad140e1a04395877d1316379c9bac98b0d620eb4340877d007600fc12783b9053228341c487430f1a23ac47cc8fb11f21ea2792cf111e4a062c85b4f11830a06447885361807a00ec02090151e52062c85d4de7a6ea270a487c18b0346243a45ec3ad140e1a04395877d117a379c9bb53458a1e4d126f3c03b007e093c14c83711242379c01e9361203a061c80348bd875a281c340872b0efa22f49bbc9c313164dd61c7824705f2496e1b28e35a4b620ea45ec5d1007600fc127829906e2248445e8de78256278245ec03d00824d8480a81871ffd114e01e803b1bce36ac0c88e3488a31a0c39785c30f02091c17c83651076210447d88cb114622f42e9865f08a611446d853738b724a2287fc90525a14096180926706853cde0398071039922a681290ff03223cda418c8a9119620c29b8c3a322b94dbe18083b726db0eac1bf536b807600fc171824b05294da613688a711c6206a9b3c66d0dd94d961d28298a4934924382534383d6392a7d8c5d11da93ebe10c8e689f5b)) (q (ReplayFast.packedGroup 6 0x35f2a45c54b0a8635baa44c7330ee1521e34e839f0f2d5216109834aa90721cc05754818232052aa3fc6c728fb1d4c1dc87aea8f719b41c354798766322aa3bc69d0f2d51d60f383d10bdd51ce39e944aa8e3519c6064c7380f204da635c73118e631aaa37c6c30eaa0ff4303546d83d61cbc2ea4c738e5a31caa35c3b50f49519e1da9466a8d30e3c46a54678d6a1e9aa32c7290f110ef63a986c90779518e3998774a8c30c0c10a545f8caa1e1aa2ec24b052d516e1258674a8b3031c1f6849498bb31746528c64a8af0f5c2ec545586ea1c6aa29c1bb159d51462228674a89f1ca4a26c68728971e1495187a490f721ec47e54498eaa1c6aa23c87b110d5116048802ea8871a243c254418e9618329efc72b27bd14962a38524a87f151c288543d88e619d2a1dc39b0e561e22a1cc64f0f0950de3e388eaa5d34ba40e25435810650ce03f8570994b031c35b936e98ef1c7c9c94c43988631dc1c68ca498870e6c1ca8c42a86320cc382542f80f601fc0e752fb830205fc1be92faa85b01f41f1542b80fa0752a14c6570f41509e03c84fca84b05e41b3428d851a19d29ecc50127b1505e35987bb0972505c9b754238fba1efaa10c6990bdd507e34b83e4a83b1b2c33a541b8a021442a0cc3b311c50dfe127837ea82f06ac2d454158e52150c3c488ed0b4d0c36429887d11a614541868762a8271edc3c254118d021c9c3c2540f81360362a06c09524b9502e0b88084a81323d43fb819aa8031ca43a285432802169aa03c71b280b0f241f05403a5461e82a00c899112e1edc906887f8f0a19343d0485987ae1a0c39685010a2221fc43c935710b2174c29193ff8c1e0fac30353fda5461e1a9fdc1e103ed4fe6095839b0a321e1c9fbc88111e94fd61e283fea7e74e4c25c932fa65e23d29f8c1a10a494fbe3c3930106cd4fb634185430e5a14041eb851108ae219443f53eb818e3f1a9f4c58727494f9e3608751084610c430353e58d821d4430686070466192a317c5630c5e1dc29f1c1a121394f868a1913d090e3eaa9efc39b0f0d4f763949392a7b70f644238064a7b3151c29153d78d2a1cdc3ca53d5884610943b8488591d21d7c44288dca7a7451c89e85212105179e31c85e6a7a31dfc1d982f92556234447e53a78d2a4e9a9e7c09901a14f3639992ef08621dd29e5c7b711bd4f269e18770a78f00ac20053c582ea15c29e1c23f0c894f0639086130ec14efe11f8648a77b20a43e053bb843e1f0a9dcc16d026d4ede17c8366a17b42f429090c0a76b026406c53b3822e04da16ec7c110520b729d8c61324c71a0c93153af8d121e1a9d6c3d723cd4eae1eb85430a021cb428853a982861f943da53a78e6e48e29d2c69b0f294e8e04c92f2a7430264069539f8e8e240447f88b31112232c291939d8c1e15043bc539b8a224e6644088aaa7271a1c3c253918d3616143ca48e1897223829bbc0f701ad4dd634d8796a69b04040e7532f8ace168a98dcfab03523e2a989c22725214bbe3998772a5c308f4322529d8e46153c3af52938f8220a416f5285847a1cd4322526387ae174a92fc23d0c9121b643688890a45493607a80d6a4970f1420152238a8e1d7a902c04b2725134602584d09e3f00cc78f52038d6e4a7289fc77d249943fe02693909e23171c9ba488b8b8a222a76dd33b262523ee01d913e91df00ec92f46518ca2492a2f3c5c70bcd23a63a392ee91cf014c90247b98d161ee2471c39524452386357920291b71dfc9bb48718b8a21c246cc74d2699235e0c98f1091ab1e0476d48cf808e4a12465c5c526350ac602882b0919308ec99748c18e9a43fa456c04f2525229607d926286d31e041b445d38b86174a096c035025917d62e285f483df00dc0f741f1806e07c20f6c03703d90f6601c83d887b700e41ed40af806602ba055c033015502b601980ac816300cc0584143808e050a0a0c047028105160238144827f011c09f4131806a04c2064c0450191033602280cc8197011406542078092081a104c049041108160248204826700d409941f3806e07ca105c049041504be01a812e87e3012c1f843f380960fca1f7c04b07dd0fd602583f48f4b1dfc3d245f78b8a17da3fac8ef0fe92186477886090f723bc43d48a191de22923e3c8fb0f8d221647d88ac90b323ec44248519182214240ac8c110291f4646087d08fb723043ed484f91822162424c8db109d204e46d88128fd3236c3f447df91b61f7a419c8491065207e424881e8ff321243fc488191422202433c8a110cd1ff645087fc8fef22843fb48bf91964b8245bc8cb119121f647188e0905f238c417485391c621f2423c84710a521de423887690bb211c42e4895912a22da414c8951051205e44a8816901b225440642ff91d20bfa3d9c8e90f652136474884c8f63239c3d8480f91ce203a382c8d90e0920ae46b87048f93235438247c7919e1c1232fc8bf0cbd0bfe41582fe80cb1f2403247c18f8e01923dfc7c100c91ed63df806480231ed400847b38f6600429cbc3d70d061cb422e80a50532079c2ec4845908a212448292aa8f771dfc3dd43658f020d921b3c78106cd0dae3c0836a8f0b1df43c2478b8efa1e2a2eac5c30ba9175e2e185d68bb3170c2ec52558d1649529bec04d26f94db6349936ca433172c90c52f3809a4bca9afc5c926bd402e348900aa62b) (ReplayFast.packedGroup 6 0x16847ef8421093a53dc29c8405079a1814a7e55a59ef20c5c7e355a383ba07daad0c0fb24b9567e1808757068956762f782392471566e34f8298aaaf1c84aab559981f6040c23e55978dc61b7433a559581fe496aac9c3d72ad95546aa888dcab231acca0154878e66521aac7c6b90c5a1b9aac6c74f06891bc69fe87a08ddf1bc433086eeab171a4427486e691d317144745589a4ba11faac3c6bb28f9561638c85730af2481c1c355838f0a4f2c3af5527844a549aac0d2bf245555fe3999390910b1aa42e28617110955f647988b70da54d063e19340aaf71d3c91555798c1e1b4aabbc61d0ebd49d62e49274aaeb483497b5573842a0d0aab8c0e705b602ac412d333104955be955865906c955b62e984572ad7219c455522d87d210ac9165569847207faab3c42b07d155969dc8774aac70fb49ca890110de1232ab0c6a70cfa1314369555f848a0d92aaec60f05a61b52aadc7570e355566353873d0c3a552495552d788824b5c240847901fa4972450c8a11189534ea6988feaaaf18742e955559142237aaa9c1732699554690687a0aa9f1cac1c78786aa9b4ac43d0554b82de15a2aa4d2b10da5551e3948784aa87550c0b4814b0a560cd43b255458c7e019c0425543823604743b2c7690eca1c6aaa0c31703d954fe08e811b0e3554f604880f124ba02eca7380d129d310f436594e8aa7703cc0e6553982d214cc0a55537821204c2a20c6610cd611f2241c6452882192a23dc4830cca11eaa9ac47708ce19d2403c0ed100e1332a99c30704b20e123f1c12d06a220643f155318be6081a43ac0ed10ea133424294e6aa5f203c102829d01a154b6333867308fd54ae36f86d90ce94cde0c8812ea4e7042c0c2812e80c3018c030805d266e15522edc42b0d22176a254c4250c0212a493984008fdf21743f7552980f202eaa93c049006e076430c8207101e20243da861f03dd549623784fcaa4703f427d5521810601fc2b4549780fe525aa8fc13f001a0812a8ec3bd05d9546e179823b047a1de2a8cc4250809545e330866b08fd53a634f945a9017042ca744619806e1864308880aaa2b020c03d84faaa271dbc324551181f2496a95ac67b2569543e20887c2aa1b040c27d808305e5542e3ab86c504261822a84c46308e219d21a4c223006e011c0a992e686830d2438983408f9322cc3e445db8bb60f8aa83c11f0e355416084812eaa0707840fd55018bc207eaa7fc5e30c950cc628e8568864f0cc4193871aa9fb0cdc38d54fb8bc60f92a7cc10b031604baa7bc49d0a720ffaa7ac093017553ce4078808a9e320343f154ef878a492c31583e4a9db022406580ad0faf4ccc3eb54eb860a00baa61c08901991fcea6187d882f7043c0bd81410fd21fcaa74c08b015605ec3f8c7f10f95539e04880f101a51e8e906923f0f45539638b870f068d538e3c094df29c322fc42089010f45537e37d870329bb4aac9108364a9b708d40fd52b5a56a1e12222c445295153663a78342a9af03fc42a54d598ae2fa41c58c8ea9a721f43b05249a4922352a68c7c711b9533e9a985d2a99b1bfc1b254cb81c2037c88854c982da0d72a63c08d0195531607680e31f3d530e3f4813ea98300d401c8037204d52fe2878ac4a97b106476054bb81ea0adc87f54b7901a1f02a5ac7c1112a189a63cc5430a963352638cc7118f21cc46b84c718e461c9463853f98e564fe2925c41f2495522e43e88fea8e307640f6544f850207e2a15cdf70632396a92cc3e508f131d61cd8a968ff70ebc12392590ff60da2632d2290b512f461f5852690c32f442c18ceb17a221842bb858528a62b3c6328389073e32cc66f8cd318a62f9c398812b0a8614040548515033e1fe44414c65a4a62fbc6598cd318a62f9c92a8cf497df093c5f7948690c32f442c185770ae6165c67585830b0a13cc0e8945310c21e447218bd5860248d2430d45318ea32cc4308255070a1c34a438c6517aa448a632d48b18c92186a298c7519660c041c292d7049e02fc4308bd527062fe4792901097f305bc09d4bd5872e2f9a430cbf918ca2f54435886125d9349e127838298eb2bc4a458ae098bb05cca15856897df1c341c24bd18aee528463a85af0b0216342c58d071a0a2b3c5f78cdf0e8a0c04a4a8c5d032a06241ce838917a12fbe180949517de0e24693874518bb334c606872918ba51aa693cd270d0e51c4951878a97df0e141c0824f075a2fbc891839d17cd2fbe585874515c2513c57f4bd1870a4b5c12780d9017e2fbc5e880c71dad31d6a5a8d0519d607442b9857728a6390ca5b838906025254a3888fd0f6e1e2438e872b0e3e1c6c3a78c74a92b0c04a4a54b78aee514ca5b859719be500466954b986120e12a5bd45303a2431c180838507024b5c127825501b20bb47d59117035a420c19c9109054a3032a5ad4a11a0d3176951878897f331745fc54b38a8604aca58c5010a2952be07c80c0a95b03cc06b54ab8fba1f9aa54c6c30ce9529e07880c0a94b1ad49554fa1835a3e8218ec12b0639528e0638fa0a94315dca3d549f844a4b9aa4ec71f0f11526e1ce93af8e524ebaa3dc301077251eca3e54998a86169aa2bc68328ad525e03c82f2a92b0edc12a838685ff0bfc3df549382561462a46d2e7291952469a78556a91f1cf43d2548d9126155aa45c4b9228535f6a458d5b0a9e))) (q (q (ReplayFast.packedGroup 6 0x19c40e19525019e56e4add89b50e121c3c98f95d10c321dd475485c1047a0a5431f8acf264a08cc03f85c7159624944cf8569158202d495f870f0e2e0b822e0caa50b8e2b2c397839f156a0be43c089250b922b342a085c10e1202142b08ac5158e1d1c28087c710f214441eb939115813aa634e80cf2b7226d4add931f0386574430c87090e1e1dd45fc8df91d52390c9c68c48aa4b171c2e6823903f54e362e385c9032206149c695250c8a08e472e83171d15549633485c70b9a18fc37681fb050a397418b8da6a71b171c2e693250c7e1b940fd8f1108de02ec0498e19062e384a992c6710b8e172432292e12a4a08e414a4ea9ab721c24add870f0d3a033c4da931f0386574430c877517f237e4add869d019e26d498f812b1c8606ec5a6499f898a0f5c75446198c320074035899f124a04dc6fc812b13c5186611f876f010a4a046fc8619158a27ce757850f1d9d186630c8e4293e31294a73461983220614ae28db91c5211bc049952883871a74add95b9136a4c7c067870f0cd219c42e385c90e12097c3b9877113e6020c0368075042e08c411d82372b7a574499295251c8639747578ed50ba227c467a8cf3159607040e1861903b24e3472f4de982560f5c6f449f3ab7626d438787090ee22fe438787090b8e17340fd877113e610a472e8eaf1daa17446278acb199e04ac6fc49f38e1e1c243b985c72ba239747578ed50ba227cc4f790e6936b1a740388a49136a390aae9c2e90dd926d603e95d11d5e033c2e385cd00f607ec34e95cf1cba01c452495bb2b8a2fe46fc89b5154a2b2c18b85d11d161dbc76a49b5819e56e434e80711492573cae28bf91bf206144da55d18b8e172c1f255cf80e201ec07e81031e21573699484312b89572e2e485cb0a5a100a98fd5b5263d572699980aa9237246448d8084ab7756ec56855c78d621142ae2cecf1d86168472155c38cd2171c2e586e70dd23b5413f8e5d0ba23abcae0c4692b7f109c1f155bbab76033aadec2e7047e1ba2addc1d11c8606ec5b955b98e121a743ca532b8e1e1c5c9955387807a4e1aadbce5b1bee0c5c74455b580e201cc0eb55b38b8e1724594cb1b1652184459155b182da04eaad7c5c70b922bfc57e861115f556b621380fd08d613f2ad5c8fd243e0d9aad4c1bb16cd3e762e385c900de01b432249c187623e7446a40cf99da033c4e054fd9b6a06446fa53bd9fae1dda9c5c5c70b964cb621483e497632ec40b8807103ad3a9e07e952483931f0c0e44e1da77a0b6a067cea7019e1c2434e879515922dac2bb817907663872992c175010a08ec996531f8e1e1c245d8925b0ee9033e06785971d4e17042e385c919ce31346748b6b19b6333439787430d5a14049e842e182920d1a067d5ab0b92033c2e584010e121a743ca86710b8e17342bb8585264a53f40fd931f05c20a52996c23705294c7e2e385cb07c61c3c33486710e2e17242e6870903f60a5415882b705c6120c3b9932d0656535c98f95a914b6297c51f8a1b12ba18441eb938b1f454c96ad580cf0e1e19a433887090d3a00ec142937b279a1bb4ad695af1fae4c92ad7c0cf29fa0212ad6c70f0cd219c42e385c90e1201ec0788645059a0ca43b955ab8f3e0e7c1df53cd81fa13d2067c7090d3a1e543cf839f0e1e01bc03b8081279a4f54994832b2b561dc42af813b0b3a19a433787150e2e12cc2bb83bf0246033c95f55ab81061c3c9e6832b0b8e17340fd932927aa01f4384869d0f2a1e7c1cf86690cde1c54338876f0a7e56ac25983bf056e033c2c280bb052956ae3cf859ca6531c3c384842f26514f56387870927a956a62e385cd06520d640fd95a905c227a487355a98cd219c414a82cd007603c487355a7846e07eaa7ec07f1592313409d8df902563332a48ce311c560c5c6ed4ea7873e32125d8ca4910a92e9617186e893830e7c6428ac919da27040bc8ba5176e1c3c2e385c90b961c245d7957f0b32166c5bf922d080e2e641eb8ea6974b2edc2e48bb10b32166c5d283ed171948162439204a70f044c947c093257d3f5e2e385c914ef020403f8644949301ec07f80f91e212706384869d0f2a26d62bb8e289357040c27d49978e6e1e723e2c6a70e7a4aaa299c35d0eb652440a14057808e015c7c543cd8f8a155219bc6992471015e0248fb9065e3f1c02b804b1fb6491c7bc83cd1fc605a429984230ada483c39a87691fae4a2c19b8fe6879b491c7bc80491f720cbc7e3805700963f6c4cb850f1fae107c1e6499780923ee44d583171f664a2c2f087351fce1d7452443cda48e3de402b804b1fb6483c1e2853d0bbe0f347f3453d878a0f9229bc85111250f3602b80491f720cbc7e3875d1492270428783171fae3ecc2f283e4866f3ecc18b85d11369015e0248fb900963f6c02b81690a66108c2b6804f067e0cdc19787730c024e1a02bc0491f720ce402b832f1f8d015e1a680571f5601247dc804b1fb6375c0b2833f066e4a3c0a585370a7a1c6a02bc0491f72012c7ed8dd700ae14dc29e94fc86af20043ee812c80af3f8cad380491f72012c7ed805500ae01641e686010c0a3f9c19c832f04263f449868fc70eba0d5c4cb8a77106a0ed40e4c80303910f360248fb900963f6c6eb83cd06720cfc197928f02950f360408403079a0cfca7e46058c0218143b855a780923ee40258fdb1bae) (ReplayFast.packedGroup 6 0x5a9621181730a5a16cc2b44fad8316022c0748fad2cfd5a8e2dc81cead431284069429ba5ce1fac09f42918522199c14d569f82865a763f783f2ad3700aca7d5699890a034ab4bc173099d556e0148215060a556a1abc35703955a56011925cad270d5c0e3569182ea59bab47c18b2cf95a3621583e4ad1707dc19b81faad1311d405d568782ea1dbc218856cad0b03e405d5683878a107c1f0568188d613d2b3fc0e908aa02b2b3ec08b01594d260a881a126920502b10c23f010958160a796212c0959ee04480dd019559e6319868d0dd159dea9f814a866b0cd419e871aaceb108c1ff5673812203c405d56718222052a196c32d06461c6ab37c23f06b959b60899628aa1f012ca87566b802a007404256698026006c042566780f201f42b85665aa7e58eab31c3c707c5598600380acacbf012c1e193daacbb08fc323565b8d861822939c15724e5596604a80970ce9595e2989642acab10b40b496538a6215a2b28c5e307c553ee21594faac9f0aa406455a3845a568ab26c4870195592e0d682a5019159260d694c6ac0300d4b004abb95762ab41c78b1cac8f0f0c2f983f0ac8b022422a80aeaba71a4cae9564382d25202a41c0f124b9133e01d80f90109129e20980e308aa0224a4184ce8937126c253867490af102c1e183ef07b2213442b44df8d1a137a157c2af057619d2b20c10b062e04b2a7fc42b29fd58fe2d781ceac7b1784945563b82d214c40a5563990320d42104c817041158de0408136ac6b01f403d83e52c6700b40fd563182a2043c0d09349027d58be09793470aa914d629a811d029558b6255937cac571014203807d004e0352b14c16f026d589e25783fea48b01f49225625847e08dc2f45623895e4e82b10d4ab025d587e20f84af27e949460819250ac3b0acc10a802501a93b9e01c841525cd29f604680c891af235c77381891de529e654a8a7d076229e2affd5ff032a06246ce561b85260a6407d80baac331484706561781324afab0ace230b423882b06c6712c19584e1d98b4cac23168474255f5abea392473e83191bc1583e06f8dceac1b0a64afd8296ab5f143cad7560b9bb6056c71e4d618c2e3582b04c31502b204b2b03c14f2c0b042409f55eb8b8e172467b95c319e934e63088d389f5f57ac7d78e5aa8e30c64a38560382be055c6f95601a5ce1f8409755f381e257ca6f4cde9038957fe70d81871b5157f601f803b053157ee2e385cd29b557e60b78570abef03bc0708dce83af05ac0eb55f5abea378c1898ddcabeb0c5418b8e4a819f1a7438480cf0f2d57ce04880d0abe33a442d08e92abdf11bc05d55ed8b8e172caf155eb844a087c72254b7a96e07caaf4d5e9032606246ec55e99bc6061470d55e78b8e172c1f355e581ca03b46d855e388ea0f9a734ce691b5206446f14e69832639a2af0c01b00d202eaaefcec10b423b2aaeec09101a939a60ca8d989cbf397c73c821b1cd1397e114821f1cbd572e21195caabb737cc2d08deeabb338ec0c28e20819f033c384869d0b061e529a2c18502164d12aebc9b51da9575603d807906b95736040808306b9571e3688e76839303ac0e455c38c2e33caaacc6792ab156f60b281cc949301c452455bb82d604ea6b4c36703321fdc4214d659aca18446b455b982824d3c2aa55b58c2233f2ad9c6170c3a2c5aa94c1130271514e09a806b270d26d64da95b2a8672b0456283d715954e363e681c69bd31ffc3f2813e9aaf109cae846198b8e172411f864701020d72228c5c70b9a569a067c4510c32033c2e385c919ce33a43098ed488a31864067875b073e0e2438786690cde171c2e4869d0c1e19046ab8647085e10ac376828505c611f422887af075a339c6268ce9190a32b4ae38c0888a3171c2e48ce7189a33a46428cf1195a302435683b108a1355e384869d0f2a1a743389525047a0a5403f8083019e1d6c2e485c70c82186433495d10dda11bc5648ce7189a333409d8de919592c8670c8e13062e376230cc0cf0eb6171c2e48b211aae10b430c94330c8d38de2e88e36936b17244da861715992ec60a881408c332c846ab842d1762033c3ad85c70b9a1a742b88bf900fe05d40fd95b91c863b5433485c70c321ba41428e8b1bf23974ae18db9062e06445564e058096011c702531f81d64a4a6abcb21019e1d6c6ab8081010610bc1ae8ea89d5702ec6acc023026d355e0678d570a9e3b3a6abcb21019e355c7558ed50cd21a746ac4eab80fe04ec5d8869d1642573c33887092a4a08fc11e87951bf20a545628c4908de02eca488093030a38a26acc61905ce1ba26abc5cb0b8e0f943ad85c90b9a07ec3238d571d56395c76585d1199d355e2e485c70eb6191c2a58ea906ba059c9928ed50b8e17246ac86131aad2ec634e8b212b9e033c3ad85c70b922ec498f53258e1e1c542e485cb0a7e12742004b21819e1d6c2e385c90d3a2c845d895b514924c7e92d81d7010201fc3238ea99daa3b3c3ae8e8a9643033c3ad869d2b8a2c843ad85c90b8e190430c8ed4964319a42e385c90dce1bb417384310c8d186630c85c70b9233ec3098cf4936b171c2e4899f9642184c58c46198b8e172430b861d19e51706a298b7085c314c4a7241c39d7e168476340cf8d3a033cadd89b5263e070cae695b90b8e574417089ef0b0a274c4f083d71d5d0b867548ac50d3a)) (q (ReplayFast.packedGroup 6 0x520c25957b7acb202fabb7c47f2ede1202bdac41d2d7d5ece12783aaaf631ca43be97af8a025deaaaec13d04020d2a107c20f2ab90e0e1d58382ab3b1cd4ace558182fe15e4ac057ad87ae5bb2bd5c60f07a248e2bd4c74b0c0d5e9e38687130eed5e9621b88beaaaf1d7c2869556902b0144029860c840b081440a87ea90e721cc26657a383ba0852bd0c6990bd55e7e99c81c6a71b022c072818727195a4e08581572d255e7601a80390a314af61d692bcaf371a5c2f5571f849e5c7abbdc5c52ef55e6608b8138ae5b0c0cb96579789765bb2bcac12103055e4e34285d2af231444415c88110555e3e281871aaf1b05dc1b552238e46488a305c7570c155d1e3919746a87f1404a1f577d8d525df2bc5c6cb088e19d2bc4c3d72aad5e1e1f2847aaf0b115482852238e82488abc1c0ed26915e0603f864aaeff19e430e86d2aefb12ec36948a18d52187433c83d70976555c45086d2aef71d1c46957798a8e1452bbbc241117d5dd621483e0aee700fc01d8290aee3009c01581828a4b1d04292576f89ca0f92bb6c42b07c15dae21e847ea4d31a44934535f8eaa4d7abb4d5d524cd09be054868b04dd5d9e03f807905d5448621b845c817b03ec05e4f4da07a3d340c89120aecb1a2c45f576384760baabb0c19722415d7eb9394f4a5b71aa496d575da06243440c58f46aeb7525cb9e5759acb202eababc24f11ed5d56b0d809305315d4e07d80c0aea319843358478ae9f1aac36a46098e96182290bc3b7242d17a6ace85e907c15d36032887709995d2e03e974981020732ba3c7410a8e1d8aba2d11520620614868574380a60fec017423184620852ba0c0fd2d915cfe321973d81fe0732a42c75729090286050809308fd5cee38c83750afd4b761c3871b0242060496e573985964bcc16845e9ab3a020c21581f70bd156762f7959d03ed5cde18094950a0606042848edb041a00ba8cdd19b2062143c8c85735812602fab99c8b911855cc634986ecae5f084c3ab950b0686183c1a68760aabb1b14165955d0c115cb6129820d03c94c5698a82bd0afd5cae34087270ba95ca610881e4ae4f110495747c5a9a61f12b92c7490f5d4bfe362950b0426183c97f5723849e4892b68c24b0d2619d2acdc42507fd15ae34984470ad5536e35a80c72da24aaa47bc3010709207e34f959b29b60a5a136c39904860b54913826d103e23da9fed3fd25554c06aa7930128d15c0e17c838d2849557e17c838b2abd358630e8d60aa8b18f4aa244a9846612a2222c5c908894d1e0ad9346acbf102cb2f47e382b21f8a29bc40f0a6d5b1e20e9702a8371ca4a0d47f3835a1fca9a4c10f2691556e965955aad4f1cf4b63429b821e0a6ab25c08d2c95558e0a896a6a9bf1accab146578cae537a788c6631e214c9e0279326ac830564b2056dd88de5b72b26c0e32c99591e20b9646ac8b038cb2256cf88965b3aa38c21928e1587607a961ca66f055c99b54ed81ba53b2a98c21f2a6155061119540aa2708fca8954ef885653ba63ac39918e918be3a5862ea7831cfc9e05705894a4ddab7bc2392e095b1621296f6aa0308e4a80567188865b120b1c1632ce159562d89654a9ff08e4a7f565188565942524c6631491573e33195ceaaaf19e4aab560d8cc65832474c6af11d153de21094f697df0e7c5f754c381ba530aa27c235289d532e07194caa98b03bca6248718e8621c2467c14f119d232e3a188ca856308bc15848a584762292a41c09129055c860b5813480af011402b453d883e14f2aeec0f12bb94fd620f93f4a51b107c946527f807e49fab8fc3b9244958be0ad962eae3b1d4c3d7571b818e1adc1da92ab1202208443782ab0cba1252b8cc4310ae14c5e11d9316ae2f08d40fb453782aa0f0c29083db0a6e155ab5dc3e12d760f92b8ac0fd01815c4e210849d08095c469d086cb279d5c3e041807d05e55c36041807d05d61afc17a41ef843e17440ec81eeae171cd42f442c784ae0b1c9c7570981ee12949d057078d9612cab82c5e303f55c0e11581610f85001601c88490f8600141ec570181f65b22b7fc0fd08de53d2b7ec02107c95bee0d18a7c878f0f1c1f05251847a494204fc0a1013e19d2b7cc44f2d055bde2fe849f08015ab607e96acadeb1af421e96f38d2219d2993c165264d5bc615796ef81ea43fab76c43708ad5bae95986d6add31ccc9f456e78e161c443ba56e588421002b71c16b03991fceb24810f0fe55b86315950a932f1a544cb56df8afe140c2ce4f75876a031c7ba56dd88e2024c9789658ad875b0c23c56db8eb214faa0fd41f08fd5b6647993570bb15b46b6881b6adaf03cc9d056d582ca5b4e29a94810afd5b463fe8902ad9f009c0158509030615fab66c70d06895b2e07c96c981264972442c7470a8e2212b63c71f0de15b1605a825101455b0e34f925d08f5222e1f68613111558160849604aa0b053ca8256c18a72052ab5fd2e711261562b2dc3050245541e1ff965b080504860909506ad7b0224b5e4f4181ba3d02b5ec0dd01595aee34b85e8ad73076410256b7aa1202eab5ac03908264b9a9c6d38d01595ace2118084ac9b0234b26429b806603b40a881a1008e0a6ab58c42109420ffab57c4af29cd4d1e09793470aad0fd61fa885d00c95ab623580baad57167c0e856a98b5e0742af7c0fd2bdd5a9e0c281a1038d) (q (ReplayFast.packedGroup 6 0x51d63309474a9a319ec3c25475aa2e120421384faa86f170ca1b941087f30fe41e754498a065122a09c8ff25554ffe0148182a76310dc36993ff0919083e129820ea57759cc14a48dfa826237a79bd4e72e1211fa6f8c68d301123963c0824511c710dcbb248338e464ec2416c6170be9194639e92e28a2f1a9c95d437f8d0a197a17dc2fb0a2e20b41bf8cdb0d4e1cf430e955124450dfe3288833105a0bec28b861d0cf233c46428c4d19b60dfc5f0946d26ae2392419c781105a0bec28b861d0b861c8c6268cdb05f21404a68482d85f6145c41686a70e7a313418587a0906317243208ed4905b1664678470581265a1228bc82d05f62b246738831189a0e3417c851719e21cf435398108a2f194462682f915920e3409587810e6e033c34e87230eb61d4cbcc859919b60bc428085470e8237c438287c7106621e418f94750a2d20b641688318ca21d6c5648ce7190a171c39b869517aa336c17885470e823134095883119e25eac82b88ff2a526034a4a8c08906332144f589e90ea65ffcac297e6905b0d7c3288ce70742494a3b0c12b05f207aca368831063d0bee3b088e3105a1cf43bf865119d632143478f37019e15ac1cf937b197e3024bf08b6b28d62404aab8cad086e0beaaabc651073e1a3c96bc5850f353cde328868f159227ac4f4873d0f3e173c3918be1189a04ac92a81eb195a11042c28b6b1e6e4b5c65f96df030205fca948371257e4b6460493b51ee94b5e35e84d72ed614f423c4f378b0a2f843428301242e4b5c60483d1301a3cdc2ec5321888216142bf48458d66555a416c73d0efe170c32889e913d633ac564882d189a04ac1c682f9108a4c8466d87590a065fc4a6e8c08908b2b24626838d019e0d7c2c2865b2fa23024bf083b1108a2352416c35f074220b2bc6c6b90eae5fe2416cbe1048a2b241c886510e46313409582f924aa07ac18f8cad105a48c491f978c91c71d844718ceb19e2561c64248e38f02170c3918ac919e20ef4471859918120eb466d85010e8231341c682f924911d863b0865119d62b24673868f0b8e1cdcc078c8517aa313466d812b2b0e33c43a085c72f5623fc9ca980d197e302422392d8af57151c280872310a621f4bd58516b01f603c6755813830a415ac07c5c70ca21cdcc078cf10e7a2b241c48c4d05f2537460497bb19d21ab4c08d55716d553761d886b5048e5372bd5d7ab2445603e328868f15921d6c35d83bd272e166c2cc8c090aee15d465f8b6b19b60bc433a80c702f2151ca078f9697ab140c5ea580d8d6a1e82ad5c09f0305555e0bc83b32b564aaa3b0c7610ca14c8639185010a8e1f1c9904761a4a6339a185c61d0cf21cf4391890111fe555c9ab887d0baa0c2c3b055578c3a170c39e877f0e46240447f935710fa555c469580ba47e228ac04c6290dd14e661eb92632732506a45cc6b7086e22e2bffc3b91909238e6788ceb0ea64d8a328ccef0ca25ffc1d688e3076e33c4604873d0d6a4aac47e87b7189a50ec56448e391c62daa472c8e524455ffebff8b6ab0071a4c14a57ffb0121d6cc0182f12ffe336cc058547076a47f460485772929602e3ad82f1300e336ac04d7ff30061d6c1788c8519b60eccc03c54723956016ba183df079d600ebff85970e7a2b246268cbf2b2250ea471cc852ffe0ecc4718ac8b0031acc3d057ff8ca233c2bfec693052d22161c095292079194667787530ca20ee42cd859919b6221465f85010a8e1aec56497ff19d25fe447897fcafff1d041f68523110e1edcbfed43b189919462cc86509b0718746c14885a61a2212bfdc3950f115fe63a085470a02222443e852327fe488a328c723190a33bc66d8c4d16d614043a0838f05f20ef460483af0ca24c02aa7c2f9286e553a442c72319d6336c6748885197d5fde33c88beac3b08bcb0e57f5875e4c02bf9c0f301a55fc6067869d04961afc171978b28b61ba4376844b089a10bc9e684f529d60a5407b871b2c7a0b32a75c30329d55fbe8dc91bd0eba468abbbd7152ea61bb29cbc68f0f291ec642988f127250bf603e83e085f721949ab85c30d065ddc9cb41ed85fa0bec3d8880903d95fb6ab383e9084e1b9a5d7cb7f07ae2ebabf5d05b23fa143c8f357e981f22152bdcd0f7030a416a32bc77f0cad5dae26b97b92ed542b68a390ad034243cabf0c6b52fc15f9e2e3873724555f96353867b27f955be095901e8cb71afc93546578cae1c14469930511fe55ba32bc65b0cad5f8e0bc90b8afc31acc60c52d98d7e4b62befd1b9235e143c81f40af8112037405756d18d7e5b42beec4290ae15f6e11782eaafb306040bf92beafaf1b2493557d5a2965f4e82d81911ed55f4680586910f365dac14283a08ff705e43fd57b3af660e1abe7c3770ce95dae34884d72ed55f3626b843d08f95f2e21383e8ae470e7cb9157c9832e3c2a1bfc30107720e7c1bf5781ae3210c4bc057c78d82181aa68c74129a2488aa2dc69d019e516abe1c42907d1490e92196ec8dfb153c39197890c3a5f0c9ab86fd11ca1d7abe2c041007e17babe1c72307ae4e6cbc453c5ab9a4f120f3c1e7063d5de62809778ad270614b4945258a021492964d739041a4b229bdc2550d7e0b8c9bd936b076e5254165818102fe083495f92c92da15f0627486912f7f1604bdec44108fd141e0a4850702455eee314950aaf73) (ReplayFast.packedGroup 6 0x10c497056178232585ac7cc70f0b8e17243848641046663de3ba98f588621912c79c5c90b96121406383ed080e372ac78d66731df10b427d58ed885e62f2c75cad519b204ac62c58e98cce19b437458e7964e2cc430b8b2cb1cb03940ab819103894c662169318b1c71a9c33d96a6b1c3440c7998265222d637e17d8cecb1bb452c8fe85a123ed5ecebd98380842300b41088400b1b71db489c58d98756485ac6bc2fb14796356c458762a46b53ac91a58d391c222c447458d18c7a18fc04258cfa29606440c3905b026a43dac66c06f00d615a2a6fc43729bd632e7b190f10316414ac25c6b330954e9639993a4b193069c89d84872281631e2438f8883e318b4bd44131826200340f848338e7e20cac62c7332af5630e39a957a9eb30f5c7ac430386061c6aa6dc2af21fd278e1da94da93c327844f18084b18302ec06086932cb15ace02996b2b17f14d42bf57f78d3a1e72bc8c86122955d0e39697909123059ca40455b9122156a1bfc86706fd4b6e2108402a27f0be439597428e071d1495545f98e8e17e2380c2d525b51bee2e197f688bf1c0437a86fb0e0644fa22cc45f0ca61162c5ec5c90b8e191ac5dd3dd26a6515ac5cc67b0f0d079e39881e686ff170c3c0824506fd62de11c81f8b16b0c1c12c8386b167596405c58b1aece04eac57d099034e3f2a2fcc6af0bf162b63a186f0b1571d1437858a984660d0218fc73102560c7aa5cc1392a5252e2c53c68727bd6296049802ea93306eca4c488b8d5e222a9fec5c327f9628e30e861319f5424e7e39093034e446a9b7c59916d14b9635d92e49073170c341883926dd62861e8989c8d631ac42fa45a583761692a58c6832962498ac4fc5810882626c24084eb2d910dae0bc836ab13b1a44274989b8882160423c589984ee5682c46d88d24c5625e37386e9020613d29ecc74127b1625612b82ccafe31a0cbf858939386262c7a88920b123151cc47c3d727ba4fdca0d572bae560d42bc4d789311b4d4c9ee572b8c46088cb955639ac721fb2c45c54f05f55c6ec2692f6a6bf1ae49af860704025c6ac44c24729c122ee0ae81cb11760d42c43c69f08f130a635386b51851522e39e865129161c82b8dc3eb2e3562163a28b0cb1074a8c3d3582d8d02551aa58d56b305946262a194b0a2e70ec43d34fc9a3123f241529172b10316bc2bf436987660da27acc0a91eb153363d387a50cb25332aaed55d0a4d4ff61eb868327f961fe32386ee8a231404288587d9202519a288c5430a2153863bf86b3086e53829fec4b924854fbe1ca817927fa1bfc9f74bc58c222f12c3dc4c708be039c36b58718cf20f5cc3893dcb09b613447e58798d4e1e9ac3bc8ed293148ee260954711da48eac3ac10309ed61ce3109570b0e34ae4bcb586fa4c64d4c3c3545fa43e1edca2f8368b0db1afc934586b8cf6551a370c6e10ce95feeaba88ea9ea31ad412383b1072a3d44bfd5869ad1a1bbac33d3cb27b9619634892d8a9a716049194c8796da0ecc6434d6f8a620bc26b3c73d29a61942610c6a90d5630826b2cd631ade184c6b34d619ac23592c31c08100fe19143bc585f8e6a617ac30c6330ddd4fb625c843727d9617e35d874926110c2e1858650b0bb1944c2dc4c509f161660d58fe484a7108c201420d841a094c16558578e9a1ddaaa4c6a72a924b8a984c68d0c6659e49bc85e70dce4c243b9426784ce3daac2ac59102c558862179620b0a71d3c3bb5851898219ec2d188ed0f09613e3a78774b09b1edca08584b8e7a1e82c24d2a327b9079e09581e6aa3f21bc24a48138fd2204ca8f584781120322c22c2852e01558e399879494fb069c06f9563267229f2c21d19d2066143c8c95841a26a451c287901eb00b056c0859804b07f1f84098583d8b162c42c1dc60f0bd560e605f973504b60e12639c02318e5507612a941cb06f5cac9a99410a5771afc12582e325760b32c17c691305d60d61c78c589063171c41857fb8e525feabb0c1912ec1592e070964aafcf1d14bf354578e5a515abe6c6912f99498e3969262ae530c0cb94546d8d0a51b2a89c4312a25569e0f095a68a670554299430d8e4a0c32c19c07b0c9560c60ab9600986330c461e83ed183d5f1e341982c8ea31d44be3558b89d211fc23d9517087e5a34ac5582f89d21bb2c13c081304d5f1634a97c4b05b0f5cc1446298c5217aac15c8f310ca60a2aaac07909e920ce30988332aaa4a72921c437248560a625c96ecb04f01e427b58258d52130436958238d4a1b4ac10c5c3048e1adc3418ca5107310dc41c53a787a2183c9d3581fa43e60761238364a5b719f496d577f8d521304bbf581b8d1e1e6ac0cc3c507c52e9634986bf1749605e35e84b2b02b130436b58118d4e1b4a471c6b311c5209641282dab01f1724362926ab01b1a1c3408adea8a31af4a2855b982aa56e2bd2c6872f4955de3c086b5048e22fa390c7212aed344e26084c51a2560262a585a2b00b508c09857ff8c2e23a2bfcc58319995fc61eb84b52dd95f9e35992aa8507092c166427384e60a0c33a57e1831e3ccabe8c4e90ddd5e462e183d72f214e169c292c5300a00babbcc39704df090c16a826ea5af1a6c96b52fb8af64beabb5c6cb28b551262e49448aecb1ae43aa86290c0d5d0e71a83649be31ae46f856858e1619942bf5557ae861832aa8c7232ef1))))) (q (q (q (ReplayFast.packedGroup 6 0x5b64a084e6f8b92172c20185970801393e29096be9b5b36b46d9850f1b3138de73585f31d71283e76a8eaf0ba239722e9ce371c810f561ce8bea86431cb49ef42e59cde39d20f4c32103d21c3c33486630ba6284450682e50dd24ca497742e58642033c5f58a0d1422171c2e685d303d21c2485d81f90cd2198c31e82e50dda0f5487380fd32350f56334866303d20c842e982e50dda18f4ae880cf17d6282c5078a0d1422171c67c85cd0e1242ec0fc875b0e1e1dd4a158169264e3164c6881eb01b613b47278e491c5632e41ea9921267d50ae190870f0c1e033c5f585c719f21c5c1a294e5075a645c1db8c9118b24f2ea36980b2abd0b960f485d30c7a183c2e38cf90642033c5f58685141a284438486630f2e0e243878c5905ca6344873990ea78359a492e5399886248f2790cf2126d306440c38dd8a68708fcc76523d847a62f2524c5c70b9a64022e9c321019e171c2e68cf90ba62924c5b8beb31fe3162524d91d03d1237e0dd8b768ba7174c2e485c719f257c419080cf17d6198c3848797320663e22e9c5c7064217243318709047a191cc76808108621e542c18cf125125712190c5c70b92174c1a68cf91a1a3404340872706420e2446f8d0b27961e1a46fc321071234342e38cf90d0228345088a490ba64e640f486690cc60d6cc68876f18b20b9437684f12b9e48f49138bea85cb0b4c17482e517d6304c0f5946d04864da2190ca0d1a1a28442e38cf91492174c0f488df08a20d6cc688c5906420ba49a143218ba6237c62c8a490ede114468685c719f20d34338866305262fac190922691bf34342e38cf90e4e1a042e48d010ba60d3468588df2781292652485d32732171c67c8beb08a263e2524c1e90ba62b549cc98351bee19a4331845118b22924a158e411da23a5c0c881851b6e389cadb96ff0dd560d62e9939908a2396c2e38cf918b207ac5f5926d1c4e2ddc52492471c82068470657639a1a60d464855bd8cd2198c37655b781f60a14c229763292352541d34e8d9b523a3422a8e90a7bf1a04c3749f393e637e29e5d3cb27814a3e1528e2c9bf737ec6e081a71c212c8611982148ba72834c8f95bd0ba64f7c99593990ce2198c62c83a507560a545bb95b7248e5244c758b2102324a3ac75cad5037633c40c281a31bea36f42c09672ab6f1c3c38b85c90b9a0d14a728371076e08541198e411c1a068471353df8b8e33e4c758d0c8ba7647c85985d3248e57d462c45d3a166647c9cc81e907120eac14292470ba63162790cf211bb5174e33785c70cc6172cadb86e50ba62ccc9ef8ae72d1a11f29efc5c7163e1a04395986f1609174e33785c70cc633e468686810e4e4f7c47993570ba60f4423e8cb930de3362c91c22f259556f6ade90b302ca5cf2aded32b03d21c3c33487170cc61bb408099232b7a0d1ac91c6630cd21ba4376842f0e1e171c2e48709324608cc0b987750c8d648e33485c70cc6172437686e9085e040411995450c8d648611182271c8d647e0f495fb2a4a647633486630dd1643e89290b2aaa716f4aa9590d8e1e1c243ba5653844e03ac16f53998e1e1c2430793990ee6594ac83c53102c563ae3388663052631649a1d34317d55dee23583e2a6870e649a153998c1e198c0f4866927321ba291ec1e9142228346788c5908a21a041a686710cc623cc432832117d6573c14a90e7014a13742738cc9247a32e2190c8f1105e23cc9ab87270d020e640f58e570bb20c842878cd8a7334e64b29c5c719f21724af8cd010c26342a9ccca11141a07a430793298cd2198c37393290206439a859c70f0e2e17242e683450562539271bce371c553546af88e32917719c4331829505c60b9c96547e3862e1f8a241c43109051cbe18b8e568d6303ac45d451f8d4a1aa46a841e99a0e643476a8d072732643cc83875b0b8e33e462c86792ca617249e1876f081210bc212991d03d21ac40678d0d18b232441c782f90b8e33e43978a0b141e172468083a51d1e29247488e930efa167c71980ed02be1e1cb5f88f10a3e5dea358d3990b8e17249e18425322a341cc8780cf320e1dbc1ad8d0d19f2316439784510cf2643468096530e1e1c5433887170cc62ddc56a81cd07361e1c47988f511661fdc8598295014a63ac1c394950656304c29f8ce50e8e383c35885211c46068471e58eb95aa05dcc75819ca1671dbc2e385c9278610bcc8a951b21665252c8ed39908a23972c87cc5908a2171c67c98ff17d563e6c7c8c589cdf377c2878e6eab8f571c76858f983d6396ab29d3991a0e643476a8cf10b8e172432093c30ede645421788552b894e6638787170b8e1724384990f0c823f5c3ba98f908620d1c9cc9652b237397473d82651b71646672e8e8b062e37e29ccc5c90b8e190438787090eea198c9cc85ab2ac54e662e485cb0b8e190438787090eea1574b46860f323216ac2a0866f0b8e198c23c8cf91a1a33646728cb90e4e4e62c8cc5c70b92190438787090b621dd2c8bc233259564562e385c9322701f403d8644b223171c2e5968cb21f341c38787090ee6641ac86c5c70b9233e43088d00b217304c16a8beab2131b4473d59078b8e172467c8d010c2220c2c82c70f0e2e0adc1598342b207171c2e6827f320308d40fc4a499492499ac7fc1eb1cb93ab672c85d11d5963f623f83e6a66f001c99b58fb8eea) (ReplayFast.packedGroup 6 0x4d4711829b248e38220fcc0012b8e3acc0fc99291d5e070c99f8ebb01da3b2c2e385cb2c0637cc01a950f10060f9c23a84cd1b6507e675781c3267e64a40dc95c480033abc0e1933f32521ddc0008eaf03f2171c2e584d307ce3abc0e1933f325216840af847528da36c2269d929000216840968eaf03864cfc9ef95c71bc2057c1a685c70b96576caf1816d07ce1cbc5848db1089e1efc9998e1880033abc2e385cb32923abc0e1933f32521ddc0e18eaf267e4f7c09681f92b8e00046f0992902be0d347038e7f161236e43df8065266621dc70c84d31bd649b470f44d3a67e3764228816d2ba21cbc09a807d0106134c2438e131b821b3c3688e1705ea63fc179825f1c2a0a74a934dd9890a37bc6ec84d3090e1b446de93a31bbd39feaf68eae9c0f070c757933f27be04b4ae38de13252057c2e385cb006a1f0c40184cd2bc636e2266d9290322072a000cde13252057c1a68eaf267e01042e385cb2ba20f9c037808108ea579458487bf00ca4ccc43b84cd1d6236c470c872f1c42064405696bd0002373c29096171c0d38660c3967c961300dc0198b089bc339841978e049ba306146e8477781b6583caf280912d1107e675785c70a7a64a475781c3267e3b0407695df02be4f7c2e385cb1d6e012c0fc8db70066355c3df8065266621dcae883e700fa113c05696bd099a021cb4c8dd483f33abcaf681c2825b3abc0e185c70b9607e409687772bc636da6e8c10b2c011dde75781c303f204b438787090eee64a499f85c70b960f9c23a8db31b62369c3ae85a10b0233b20fcc1f9045208ac1128e6d2bf639220fcce89044e088c73c95fb1cb504b60fc99292f3e3abc0e1933f27be04b46ab992901ca00cc75785c70a7a251475b4d57b2523abc0c881871bee649c713412db2523abc0968d570322061c6f099271c31355e75781c3267e04b40fc992901ca00ccbcf93df326e39fc4a2c04b268104b60fc992901ca00cc38787090eee5e7c75781c30b8e172c09689451be657441f3853d0102113c75981352a1e388c3e781871ba12516757875d19da171c2e5858107cd1cbe6f781351c4104b60fc992901ca00cc38787090eee5e7c75781c3267e4f7c0c89937025a1d744a29340825b04b475941f9b2525e7c75781c3267e4f7c2e395df1aae576c7418e85025a14f4759412d845664a40c880e500663abc025950f0f9e00cc3df87dd0b8e17342e595d107ce020c22780ad1e3e001c12f812d03f21cba741d9291d5e070c99f95df1aae576cbcf85a11d0608aca36c57728d9571ec9b8eaea8db64a40c88eaf03864cfc0729615327e022c01985c70b96543c3e799490159355ec9480e500665e7c75781c3267e171c2e595d107ce14f4040844f026a58540458187015a1f3c6ab950f1d6616847584d5790ea08acb0841c39d5e355c0e14e6789da64526e8c0ad2d7a022c6e8946d1c4539462288faf1ca214841978dfe961336842288da683873abc2e385cb0cc6070c33798fc90eb08ac1128e8308a239520e1d9291d5e5dec0e180ed1d7d070ec8881c31da1201e57b8afd07da2ba20e1d5c70b8e3abc38a992f0a7a64a4b01977b32224f7c0e1870f1d8e37d475a80350096201c712992b0a7e64ec58448078b8e3abcc97853d1d6a012c6fa80351d8e5dec75f95c72bce113cc94960332224f7c0e19959100e374c43a950f2d8e087c743832f1ccd201e0d188069613171c2e48b0932ae2c1acacce0b32764d22ae3ceaf325e171c29e99112ef664a4ae3994d9c4a06146fa55c78e2a1c3cc95853f329a571acabc6150c265afaae3cebf0cd2198c6fa81931d2a611437595c719bd64bec97813ab2ab38940c48e94b21f013cc87592fb25e3abaca9c1a32c99654607580e51b49653e0af81511c11398602580491cc16536c9d8eb4af3f057cbc1c15d1d094b2e10b92cb1f5d5bee0d1979f2df5583e076960e900f121c40356199c4e3b0470697831d96586475b5911b2223abaca5c10f2b71652622783e6b28f63fc38787170695651611f9280b213642476a59438cd2171c33185c90c8248f437659418dce575ac9ac16b326964fe2e3853d1d6164f62e385c90dca4b82c9dcec70a42382a28cc5010a315b8e07c96e2b26703e4c9959399daa642476159378b8e14f2c9ac5b5269964ce2d9925ab26348dc467592f81025742bbdc5c70b96109cbbd592d82ca5202a16c5c70b96024c23a942d2d1164ae0278119314964a67578e432ba201f4040963f1da5649e08996372ba11f5e3eb80aab24b1c3c38a804f00a614faa22c04d2889647e10e8354b23b0a541d5591788de1622650c42d2bf1326e6448ca107da326ac87c111257d642e23797149ab3356492e546d809a51b296dc5c90b964b6ac80c55531161562c52c5cd0b9600ecc5258ff845e0acc96558fb8116039c055556d8d0655b2c7cc089015563ae15b93ce801f54c42f9800f07e561be0a987f2b06b024405c580b81be03ac6e354bd846663b26dfd4bd0342068c6df56d98daa4accc5c55f18e1e1c243b9877502de6342ae7c70f0b8e172438498fb0ee5570603f81ccab6f03ccb7154bd9bfa06b46e1546d807a17342e58099022600ba9b9c17326e550aec858d06a6534ca471c53dfa7be107420d8ebaa7bf52f4765533f8b8e172cae053299c5a17cc7204e379c6e3b52993c6810e4e)) (q (ReplayFast.packedGroup 6 0x25ae2a3858b14a516466d8807300e200ec00980771eca15b42d985b10b2214b4298896b146a034c78398c91dc536c601d85ab1ecd251e05489469333489c3c38393133131de02393a894d7612c9518c76930329ac4c089b703d660da6d7d2132452612a6d5d4950602227c10987571db5369680c8f2d031643026cdc67b0f15365e85c8fa120ed35de33d923a9ab31cd4a104d578d3e0a52692c3d701523d0a5d8cef32022061c7fd4b5d82ba40d25a5c3bd1419273e1f6929a939b273443989ce961301cc038807500ee278257cc599290129f6c33922290ef19ec96948738e6e5f1242dd2a328c91c66028804f0e321c441a5485780a20134339866b05a12156b5e848710e50cc61e1806510ba0cc41f747ef81ee1fba408c233084a1804322441f883e60623f7c421094213da3d9d54129e25902358c07b00fe3562172cc1304130ecc5fd4207834205446f441d7a66a0712062c2270d61029ec6f8af880b74a8cc1640118d06564a006ce0f002200342da81d100210036008800d014e016c06d8054814f00041e8866f0cc611e4b398ebf01c6374a02fc2850755016e859805f001a1c5438b805d00b615dc091405f80225b8c006405dabee371c0718e7280ab16bc42a4011801a0d8c38a871703ae029c1b181d71c22043c02f800d04120d8c708800d0076036c2e385cd00b6370c070808d1c5e513c3bb8e2b00aa004402992db0842355c40440558b9a171ca27800107a21ddc2e98e1100b636fc01d86690b960144c91802f292a2d7454583951c660a14b6e9714802300041b18e390786390402a805d007238b499481d900221ecc42e88112c8e031410341d786c60b9471d81d700190b961b180db0fdd017e1b180db00be0b9471d87ef81c603bc6e18e2f31d6651a172c00d00be0d8c0ebd6ff1c7d017e006836300020f442e386630b9a1c240eb82e500b6370c0708e2f289e1ddc2e9805f019e5c54237879485cb075c1b1800d0413008caf78e3e83af0d8c00687150e2e029e71d80e301de370c717805b024656c4859405f9c2236fc2e38bbe80b700ec2e685cb288900363f780e710ee29f45a5880925b600347388e0101ce39d429083631c5e036c0eb80e701ba371c06d800107a2377c1728af70316029c70b8857090a4e82006d0b310ee1fbc06e836301b60034c7f88551b8500368598b4b0eee29f440492db10ee0d8c02d805f00ba036c0008b0910aa38f471693291c720f0c29083f32d3e216c0068208961342cc43b836301b621546fe48098e1e1c54404853e94fb21dc06d925b06c6390a43bc7ef10ee16c458448778fde03a4387871514fa14fc2c888771d8529f63f7836314fa2d2c6928d77176216d46fe4d778b6a38f2692c00107a219bc33184810b76390a5d8c59f01ce03741b1805b00be00042e385c90b6a370c7178e390eee63fc1e1852126520fcc6928d77107a0f5c446855496971fbc584c0e91d8529f63f780dd01d217242e592db080e12bc6e7480988424c923f7c3631b3e1fbc6d880ef1b4a29f440485af1b6929f60b890b290130d8c6cf80db039d1fbe1b18d9f09a716d40e8436380be000407280df09a62024af28d970eee63fc6db8da3161236bc1e185f306c6366cb848d9d021e068453e8b4b07e61fbc5d84b4b961236bc28e85211b6616c4216954a94fb202407283631b36017caf280df1b2e134cc7f8da30eee36dc5848daf0be65c246ce81a114fa00041e1804d01b636645a585211b6610b46ab4b4bad3a233a1b1c0e51012134caf287771b6e037c6cb98ff1b462c246d785f314fa0134b0b836294fb00042e385c9007e36ac53143639012039426980df1b2e63fc6d195e50eee36dc5848daf0be619c438b85c91b3a2d2c6d4838519120d8c53e4dab8ba236825a5c80901ca134c06f8d9731fe368caf287771b6e2c246d785f30002171c2e499031b4217446794a7d9b560adcb82480989a603b406d86710e2e171c2e6803b289e29f4b0798351caa013404898ff1d2239944048dd71c420e146ea990f10ea37bc751831906c606945a54dd78b9a171ca278e55270e37bca38825f2e01375653e84d32c1e63fc06d870f0e2e0d2c0488874901303b453e85cd09a6171ca278e552c1e63fc73281d90122017406d952f101129f606f8a7d1bad371624e88769aaf4c5c8594b09894221da53ec09109a6129497948778b92172cb724875856e03423bbc42f327908161e183ee827f081409f44d381d603b4c0599511ce60244af78e76899b4ccc3ee9337015907e620692e68387104497340019d5e4e2c75785c70b965a3475781c30b8e172caf18000825b171c2e68e5f289e3eba000c001025a134c0fc8001099a08940968217045221d402e832f0eed21d62288e468eef17242e68215053a0ca4c9498ff08a237746d08e4d1bfe37140d498470e5f48dcb0344d388a23eba266c1f9000204b475781c3267e64a4aef8df708a20174c948eaf1f5e4b2c72d8329053a08841978ea51cf238340d498ff2c0e37543f58a7d0fb6389cc23942d1b6d07e6000812d1d5e070c99f99290b8e172caf1845102da14f47d78135065e07e426695df1b6e355cb0c44cd88a23ebc197805d044a21d46d08e511bfe384c2d0829b830e4d220fccecb044a395a000c12d1d5e070c99f93df3252171c2e580011d7607e4af1816d1b66) (q (ReplayFast.packedGroup 6 0x166c27a891d08c200ec0dd89e888c31e043d188730a1a245449d893712566084493403b807a00ec0bc93611fea3c2c23090be923b1e8c3c189cd139224744e289c703760f5c9b049438256153c82a446188aa1182498c0311419246612181eb072e486a484c68f103f160cab147a38062163c50641ed90e600f401f82d503da295c4d781eb204226ec51e41ed90e600f401f81ed14ca26fc0f590211286291a0f6c87300760104b7481ed0f4607ac4d489191a4a26823d1c03d007626cc49d8a41143a04ac0548eee83db00f401d803f00823cd48a7902108c202a40f6893a88c3266450a41ed87ae02a449840318a1a01c401f807514de00c40f682f313fa1e8c1d889c3258611823d1ca6f006207b44fe87a308c325dc16a887313de1434038807505e600fc230899c903713148a847a394de00c40f689fd0a1a01c403a82f3007e5dcc961899d0712270c46a85d5a60a2414c3c4031903e281c4ce887313de25ac0184313807a00fc18983152055125e01e803f22b60c6481b446183d64552018c81f0062281c347846114ce25da230ca6f08c2267450182f90e7a53741c6892088c300c440f8a0708771a3c21cc7330f2d00c640f8031140d07b640f8a06806325dc01881ec83e304ac80d41ed873e0e244e1899d14de0be4a6e873d140500c64bb839f138601dc34789770e66558c0f88873071200ec01f8497052a63a4307891314de0ec435a82470f46228c00b80750a1a085423080310e8628d450f9263148500c653783b10d6a091ca7187a3114600c4a5294dd12021be417c88b3134224244d989b7087610e42ea85f7040607b224bca6f048e0ec403b868f0e66558c0f880cf10e60e2435a803b008209d424b86bd2f9a19d4230843529c5125e5378247076221cc35a891308c2538c24b94dd05f2268421b89a4892f1d0c4fb4461802e01d4286821514de118417c94dd0e8628d43418a1e88c3268434189b283e31ae431688a90e96206c0f8958f04ea1dc430185b7092e1184c4b481f94de29cc40f89790d4e263c16a92b50c1e252c1368b4b12be356601f80412f352d2e5398979103e28aca33494b92f229cc40f8a2b28ce252a4c7c9790d9e29cc4c78b0912ed207e38e87290e4e207c5204b098a1a01c401d803f00ea1a7c12782f3052929ce5378f5513a629cc47e87b727ba26a4c53893094e761e44bc4a6f8a1a262a527c12b2aa1263e52789790cf614344c789c707624c044d44a69898a47da533d5fd049e270a531c6b903e125e64bc8b088c531a34314497993fa25e4527c50d312525e65278a03133a298c9ee922712ee25e412795fd07125192531c73d0a1a262c475920d28d62542527c50d14c623ac9068a4f1315298e0209359282227ba529c68b12ed293ea33895094970ec4a344629807e010431449798d221a4c4bc4a3580824d6440d8a62945f4b8c515d2a329a126ee09589369333249c09589a08d170f5c3454985a47e48341d994cc93031a44033497f920222dcc0847618e5a1a143b0481f807e010434b85ee8cef1a3cab1450d961214345a5803f00822674398881f12ee25fc4f7887326b21cd42f685ef0c56281c4fe867713ee0e6435398ac92ff25ac4bb481f933a14345a5803b002e00fc125936b13fa26044f7897f13a61a7c40f829507120b4c4c28913140d261633c86a70076010440e88f3116e1b5c25a844108f9260601f80411ab125fe584803d00820f5c490812b20951a2e91393532429164634592c68a1b2c244c2897f16961644501803b00822664b8d88f311d64d5c906865130961434307950b14d228bcbe68a1f07ae48544db450d96961644501873d133223ac90687a5075a23c443e88f326ae261438f971b0b8625fc12f87830efe5e4c3af850d11a60bdcb978980930b2d2c4cc88eb241a4bdc4cc88eb241a26ec4c297bb13ed26165018b4b133223ac9068651130a183cc2588f110fa29045318a2b2446227c52749998b2225fc3448a030e3e1e1c1c49217133126ee5a58a030ca227f24c2c03f0082542c5348a6313071a342f5497f92ee4dac4fe824b1696164450186a70cf625fcafe83892d4d25fe584859114061a7c34c89ef2f12274a4b8c6a70cf61bc22c8ca070b22244c4e9496b83d601cc038803d007e01d403b89e1124204ac81549138d3600ec0208912928f4834c2549138882161424045918b2201dc489807300ea01c44f049438256250a489c91300e601c403b8873089e00f401d803f0082160cc6f8571128e29944a189bf07ae04ac92a8ef7130615dc125936b1a061a7414a8fff09fa131494481872285251e01e988b12d6415c43980410256251c4d9496b90e6010449d894787ae478a489c873007a01044898a6512860f5c824812b137d244e439844f00e201dc489824b26d6033c34e978b09ee251c4b5812b124125ae4d989bb11422692489c07300e200ec020807500ee244c4b889b31eb2246a489c03d007e01044b583d722c241240f5812b122525ae01e803b12fe24ec054812b1df9251e01e803b00823bf4bc290488b2326145398a4b12d616445258a730e46251c5a5873d007e01049b58a6f0ca2522c47f8a6710fa1a64c1d875e930b16445a58a731496637cc45985d14de4dac4a3c94713091646039807714e6292c227803b0b2215c4c4585891ec916465398a4b0b22) (ReplayFast.packedGroup 6 0x12f6026804f21523f740d385a88407284c4ac806b00d2073c49695e103763cbc8a08455226506f6010806f08821a6c92c4043b09a06f200fc01f008625644d381bd11fa1edc513892d073651920dec05328ce4bdc51881d31319010e48889511296007c026804f0b3a010c093d0a903aa3f72021c5030b8e01ac034805300da01bc2608043134626f49199765135a05dc4dc87290e864bdc47e87b7288625cc32d891b130e06ec4f140438982014c0218a232eca288497b88fd0f6e50ec49440438a0601ac034801d00361a5cbde9233026e02940bb812700864972093c39b03765024a1d40438a0648cc0bb84bd0982130c28e85c700a60144021804d009e241c49a89412eca196c49f89170e86031c4f18f891f6e3ddc0de8203024e4ea2488c94b003e01ac029801d129a04dc4ad859d12ba13044b2976512c64bdc47e87b7287624424aec94d20a204ac48849519296007c026804f097242a47ee859d03aa253439593f3272615044758951241a612c4b441d580d601a402981d53191007e00f93d712d9007e00f899714112546029804f12a1007e4a5895d13ba01ac034804d009e4f5c53a801f14e213048558fdf03aa069c8a1401f803e01b431980670dde09fc0fb49518a0625424aec59d0eb601ac029804f00de140c2b896da929728a42ce894b147d25463a6853e8ec7057c0ae87629297140c4ae80530042013c03798df0e9a14fc4a8894b2466257cae883e50e6a44e400e801b0602060a4b3c069003649724afc44100d2006cb61494b80420134027806f14360f844a583d714b24d6452f84bb1fba069c854495192ba01ac0348053009a013c0e78fa9319242024a5c053009a476c7ea848723a9250e035806903a924eec3592a30a2d1ece0ec87b2926f12c4255867492630634b04492b9256622c6768543175124ae5cc8b970a962e7a493c1670a6a0c9a490d24d09625bba48ed38101ae034c27d84f501361afcb79491580265882489c411054122e606f96fa87df31d455240cb8fb6213c065800b07dd0f6e1e1840b07b522c6209803901da05743df4873806603743da435986b2536241dc07d00f61922419c5f51162123240dc0130e221dc4b73823f28151e8e1a0946106891d4638f872b18d91bde8e18fcf090e471a35bc0e51c3118a601a80331dd1181e00997d92f1d164e35488b710de12ec9d8451b854e0a948bb45139f823edc1518fce8a1b40fc0c88f4e892f061c0d19282891f10541ec43578d3e094405a8294854300dca4f429f82b603b42d0819306ad09b694381ca83db05540a040d5898a12ec64c40778a361bdc28940758026021498b823d0ee501c6009810324a24c5c3b940678d1a18ccb854041868a0ac41a3403f8026013c9a840318316590200cc03908aa104c9ed40159e06069c76b40138032281c00989d3006225dc286898b133a00543078d5900ce09b44f74015802a27f45378013133a00643558a0713a61cac33d803112ee0e6416a96d8806314340388075002a0bcc00c8b090061005e00b8fe6807b19843d74017a39e0aa48c1401380822764537806703da19f44ce877d0e561e1425d867d0d6e10dc0388077002a010422784f71262004c28680d5133a005c03a88f311d621bc45b86d70da6183c01e848f1b9a0fac45c8751053e08547da403d897619f401e803f054e0a8415288b91cc63a846f68e5306520c5c74043438ce611f2189c72b29a10106020893080e719ecbfa4067802a27f2020c01513fa07b4020899d0a1a262c33d83ad26020ee44e140418d8e5c72018c3a52ee500564ce8031141a01d4039806706ba14340388015002e00fc020807703da1cac4c58a03092e183c30389ef0d1a18a42f789e1042a27dc383870d0e7e0c4c1a383431386052c1d6859328d2622c41d46078f46561c4e144978c0e125c4e146078ea61aec0398015103627dc30383b906025b041a2481b8a1a005c03a85f1042a0c4a24bc49713de1e8e340850d13164c04286898b075e254224bc03f0082260a189c75307724d6a0f6c019140d019e00c8a0700824d644f781ed0032019c349807300e201d403b8a5313c107b600c898113a500664ce801900e600fc03a81ed092e0c4c8ae831706ba468a189c1ed00e601d4189449783da0064039803d00ea40fc189c35d062507b60f6807100ee1e8c00c843b0e661e5c34d84fd0a1a01d434e82ef10e600fc4c589ef13fa25dc4e981eb05aa206a0f6c071003210ec28680750e661e5c34e82ef0eb61e8c4c88a5d03da25ea189c313092d00ee8c58f4904d6455200cc019007620ca41cc7950d3a0e82419c913106500664988599126200ec439801900ee166c41c83ff27c920e649885990d1e01cc03887a312621b042e48753123a00ec286801900ee15bc1ff89130c1a13d437697db04ea19d42ba89c30f0224544ca8247107124560398071007a01d403b891531ad20e63d1887314ca33b45198967144a1adc063883890671e8c439807300e201d403b8a0313de27dc4f489e11066274a48ec07500e600ec1ae89310a1a005c3a9947d06020ee43609572922b24844ce894313c100ee498803b122a1b04a3e4915807624c41dc801700ea143410a89310e921ccc439807706361ebc32286690ee25994230c301069500ee4a88013002a060c03980710f46075449880772afe)))) (q (q (ReplayFast.packedGroup 6 0x1a5401c80010e661d342818585121600d49ac8633138a179c9bc89c325de282c1f08bf90d7e1af4013898913ae0cb44a780d91ee911660198037007200d42eb945713f622ac21d87f710ce22041c4819f08b2168403b45d983c221a44f289e70d6227ec45189d10ff225d42ec89ec92eb247c3a689e70072000439a935908ea253c0e881bb2f3218a2451c68712ea27542cb89d68d6319ec019803513be247c3fc954711ea1fdc0cf81bb129d078643489e50e9a00e400085971146281439986772f1e55fc4eb89e713f613040198037006a274427985d722c63d8482889ed03c2265c14586b103ed25d643288f313f1228e2cc8a0b25ee23f43db89df0ff25192434c9e712ea27b401b89fd13a2175c4fd89dd140a10ec434945713bd21a64f689d10bae27ec3478039000200cc45188ab10d2219c470845913ae12d435e86ed2fda62cc7ad45d78bae55ac4ec49fd93fa27749d28a0493fb00dc01c8585264e28124bac90b13ce27f45028975141627144fd89ff2afe27424ffc9d910be21a4470859b13ad25d64ba89de93b300cc01c89d892eb150c4ba8039006a01da4fec9e7006a27fc50592f713fa23fa4fcc68713f127fe3a3859b13ae0fb44ef87290a024904a23979c93fb214c4ef8729231127e63fc878a93371d243ba4979884e03f427b48838126060a40fc42709ed067640f819d0ff3247c1cd899a833b207c4ef8729033a27444fc858d13ad06764ef891f0e5227d40198039006a16042c589e50a32220c3fc819d02ee1634a6989d70a1625e41f68139209927e634389d525721e1a4bad57510f1176634085d91039207e5028a0113f225d434e881e93f3277cb748733006e27442c193d70f3227b41c487b9123d27de35f96788cf313c417486ee8baf19e42eb49ef91d24b049ca49e9822e58a24f0c5e32205137e31984de93bb00dc01c93268baf00dc01c86110bad276626284588bb34d4c2ec49d5806600e489045d9806e00e439385d88027004caf849d38026643a4e6c0132631272e00998d09393004cb5949c7802648d24e2c01330bd270e0099308937f004ca2849bd80264e124ddc0132aad26e600992fa936f004ca7549b3802656024d8c0132e6d26be00992dc935b004c98b49a9802649424d3c0132b0911160098444934b004c78849a38026482a4d0c01325f1267600990e69333004c896499580264cc2464c0131191264e00992069323004c988498f802648224c6c0132589262e00992be930f004c93849838026495a017c013005d0216009808493033d1c8cb845523210cc6205833092fb3d3c132915c92f70dc41d246558caa1964c41878492f31424281840692ef620cc5c49738d921b0410a496f802610b4983496da63606cc0d5908283f3012c0fc449782ba125a266c0e50999081e087820692d71474c794969871e44fa4b3c6832f59259634992ba92931c9c4a44963ab5e0002489c04b122508261da820892bf1c8ca1f4931821624c24aec0f72d410816205820490eb03d443a495b876e36aa282c2192d710fe628283f892a31a9c610494d81ba611a283c3050a0d05b60b6816f0ef1027e04f926e92971a44ac549498efa50da4a0c66b28e924fe3a293f092731df4bd248e38efe238a18ec73106391f1639e87c4815b00e4b2f40198cfa5e5a005c013086208f49984005844e0722001c455000a1f3c056800300160062496c3c92d19246e140970083f303b40fc4917873a0e6455943ef87de0e741cd8bd291b748acbca479d99da0bec66646f98e6252ca25ec3ad0f4d073e4308c8a824f004c0c0866b088e4b22021c0132fb24bc200fc04d00a6007c22384b30d7a27fc4f581cf003e28440938053009a25542238043004201bc3ce92f711fa240c3db856729a212f423c86f914aa2524a4c8a4c897b284409389550f3a4bdc4818567097a28644949499142d1e7600f8053009a111c25986c313f11be648b873707c9073e00f8a1100a601344aa844709661b0c38e86f3039e296c97188fd12061edc2b386f914da245c25e8a208df361ac52241cf803e2844029804d12aa111cb838043039e264c46d89010afa1be45308729147d1be637c86f30e3a01a400d879d0712537448d89cb14360e7cac4491b8df21bcc38e879d071253744e5839f127226c4bbc897c839f1bcc508812712aa4b8c4818567039e246c25e8a1892371bcc50892e311fa1edc38e8127122e2954c358a3a839f1bcc50892e31206159c4aa81cf13aa12f626284bc839f1bcc50892e31206159c47f871d12aa245c37c806b00d2073c48d8053009e06ec89d90810a42169a48dc9352f62252248bc01f00a60134223804308fe5c1c00e801b26ea259c1cf8183077e1c642bf49118e661e72483d0af1fca069c8a543e3a15e06b47f2420383463e220eac1a1215d049e2cb801e8087198433284b2803f007c51c896f024e007c51c896f009a245c0ea8fe4803f007c4a5802100de010c1018961120e255c1f184b912b6130e1eb91da8407007c10184410985080e02189110406245e029804d009e631c85242038406252c021806b00d201340e78929037607547d44911824e010a483c441003e130e034801b004201bc1f296c28407252c02184b9024d06f6383870b0a7d049e026804f024d010e00f894b004201bc4ac8a2d008628dc0de83e30405) (ReplayFast.packedGroup 6 0x89c11090229c4f389c7f58153201d2dfe5bc8b7e99ef39e4ae18cf69bff03ac6ff4e4d9bfe03bc0738f2a806f00d401b80331dd52f1659f82d516692ef626084c5194d2ee65e28bbd0c2e2ee2539ce4d044608ac8b24a7194e629c25e2c61d178939fe3a987a29317089c10d91048247048c4c54e798c3a56d273ac1af216d39460238e509caf3e4c0d390669ca700e40768e569b2f011c7294d8381d6360a538cd9714e23e340d9905e9ce70abc1764dd59baa360a703c1571c0d39c61b6871a9ccb088411390fc9bab03bc6ea4e638112069c94180c910020b54ae44e5f81b613f46ff4e5b8b9a1c6a72bc4132681098e1318be29cab21cc3ea94c29ca7012c02490889ca301240228f7e9c9b456411291a69c8f445c7e181a7211d390688b81a1211d38664b68fd1225e069c84e4ddd9c3237725aec98d16b909b61368cec9c5719a43d74e2782b2055c0a790729c471f843e8968e9c4303b48cc4e1f9ec663e47ef4e199c32068c0d08f6e9c333fac0d68f7294e729c453981ab03523dea70acfc329da3d226ffcdff01ca03b47a24dff9e4603a48884a579bfe3e7c06e8f2281c7295c0718e1496f313142608b7881c703a40718ed89c2b3cac06e8fa494af039407680df1dc1003e208800e94ab295c52a4e13a18e3eac0d690829c1b41bc8558f8b32a6429a704cfdf034e42aa703c15d02a23fb2700c04d01e202126c1d4cb298a3ef2136c6171b0504ce0ab826d026537fe07280df1db937ce5b9861d16d937b66448c7f11d2320a6f5c81d0e4e533a42bc85717b137a68789143034242aa6acc1571ab137767b88ff5034e3fa26ecc257271e0b326ebc4bb197d37560708fa497b737545ec84bb17b5375636782d510ae12ec6014dcf88d659426e6cf95034e41aa6e3c157038936de0228f869b6703840738ed88faf1f5cb3d4db18212050a6d5c0eb1931356e85881a71fcd35660ad814f20fd34960a8815f1fe132660708faa8387012c0e14c95810e5722312c6252681324e07e84fc91631f744584c758d3231b639a923898cb011c01a87b50fca15a428e88ce985b233ca5595048adf05a42b74c2980724f6a528c52114a130863f296069803104c7d64bb18cc619bc23e40bd850202f25a5cb4b230a08848ac4b4b8446089c8a94b09a2e2086c8c340c9838a4ce40644aed829e58e4b0348d794ea065446b4add8eaa14fa559c18d031e3ba253acf25176129ce83290b9034e3e42538ca71036206940d78f7c94e3365c0d181a11f05001e152800694df061c0c28f0094db0b04a074a67969a31340dd8aa494cb086c113908694c31ccc9cb87950d3a0bd252fc1d10b5e1ccc3ca879914bb198434e8a5d2e49296e8fb8a5b1ed529761dc83a094b711548f34a579ef2121c827497d8446089c8aa40038826000a01dc03b1e7625f252ad0371ef24024c378ff294a7231cc124a4d95862b3c5648ac7158a35dc5694a47884e13f222bc67d116e219422b93a70da529163989492902b1d2c40a4a43873e4ada520c1710202245251ec24b0b8e1a6433a4a3b8d8a516a4e6c04d139928e60ef81f6946f043c20c994b311607b251ac22b006a0564a87498d82b6057c0b0900e90bb19bc33484b2901f3ca413291008263056418b8130801f203c41e800e8fa703f4213968087e3102c1e184872c8a0fc442e87d2856b040c372842f09ed09ce0ee82b500a210ac2f1927f04e62634b314a3382e615a2518c77d2a9d28b67c790b5034e4182515c51710f64622514c54330b6145a468d70324421c0a270cbf909c1221e1f688d1110e4a6a513cffd217206447894a25a256410c0c290e0944704f482281a1034e3e62510c6630f29287e2d090f0943b062c0c39012943316848294975a03e402478089751fe5285e2f19568942b013c02883409427261444b85a6941b01441198084863f50c418f4a0983761fea503c74b0ee928168d797cb236900160ae800494072fe4ab24a01920261e2270d7992b6204ec3a5986287fb12ec4b343f78e9a0ff41fb93c889b7138426d808493ff131425c8af093fb2c5456e84bb15d909ae13585d117c5035606a8c950982324a4fdd0d321e21b4487c494d9fbe25347b149f9807200dc0198f3893eb0b049c0867493db1d14a2549e7898a31924f2c22726811e2e2d488ed0f15277e399937493bb172c2038e9e93b31c8cc6a486790ce115a4adc3d72736515a168c6c504aa0edc109949512b65ce404c82d093af1d249b1930d31ee1dca4eac081284d274633e84c53045270e9ac8cf8931328ac28b4975830e081a3f1c10b0fc5242eb2c96b6919b00cc07392e68ab303ccb1141ed82aa15649a781ec915703a4b47485799660b54600412784aa52541db8857024d204e2e387350e3504fe3a18b6e8013525461640078436204c3ec80c9000e002409f48a38e9618ac44fc7350ee522069688cd0902b1ccc31688a92b1e20549778771085a05d40384869a5a261e467d87bb0f4a1e9c6a187451852227c6ad482b99da0bec5cc47f9845a5e8a358c6b90d1e19d22f3c42f09f9176616a974e8baf00cc01b8039006a40a47758475204d116637c87310a0220aa0f0c19d13ea28042ec8a0503c221a44f2874d13ce00e401a858513be274448f845913da175c4fd86a50cfa2764262886310ce214c46680770a821cccabc87708baf)) (q (ReplayFast.packedGroup 6 0x503412783a51e060eb4aa18f430a3640945338eff15693c0e922925b1b060bc4a908dd917f227fc72d8f030a363f74199876494c30354220859b2a421b3c92282f317f2496cc6692330e16298472d8f032e8a2f1434f899094eb269417895210d9e49141798dd90e921ebc336930d28f639fc1d2963b14ea00a4011873503f623ba4d2c2f101aa55fca9086cf248a0bcc5fc925b01aa166c2208f590f5a26947974f59aa420bc43a4930d0f5e5104214856902d239fa6eacdd52341146e7a189fb0a3606147ac498ba26a3ccc88b90c7131630027f6c47b2a5a1a7c7448295087e53ec7b84dfb8e121c5c38a89a2934b26941d54dbf9b7e37ea7f4d28f1b8536ce0758db2914f25d47d788a69fbb3bcc5118fcb2132001c8ba4fd5809a54f404881229f7b062c0c68f4e9f6b1a7c14b4faf92ea06147d2c1911e393d36858908f0da242aa6ead16d0be646526c1cd831ba93c668cc917d234a42ac7ef8e0781c23ce26ebc73328ed29966eb8cac94bb1dcc08b93b889070cb43b940d58b1e3e9406a86cf05e25484922874909fa29742c4859b0aea494c399879728ee2994530866101821ebc5fc88d714fe396c7c680d301ae0b0c0139675090529762cd8a5d01aa0bc47d48f1894bb0bc43a492f117f2166c367924509fa3e9406a8e271e9a59cc05d80c114ba2dfc7038251012e0a247d6c7ad0ce93ea639987989f4b16cc62e4fa39fbe43c40d690aa9f4312ec5794f959f8242340d690d087c70f8c87b4f93856e49327c8d14b2376062487b4e2b94ea0cac7154f8f81f601d2534ca8114d22a227c6cf4313f606846f48e410da242c27c3c23727f5035606a858f05e13e1676c90c7210606bc8974f839e923db43688f629cff0ef473f4ed99db2438c0d4906e9db306949f14a9195163b64548861d23f13dfe7bf90329f0312aca6d4f7fa0ba1b448294f7d83463f427bdc0bb051e5962657cc45195e31f49e58bd881ab2fe406a4e6382a23dac7318fe49eeb089c9744f71a3ee3dbe8cf86d12401395e7d18e57034606847c240d58b1e03527adc2852ea5396e7098a4d9eca3e6c0d3906e81ab166c06a44fd885a13f206ad2452a421b3c526857501aa1624532c2f505e61b24a2d42c79cb606845328ff31e12300485140d5aa421b3c2798dd9149a49142c487330f26298406a80d7058e034a6ecc6cf0b92171cc7a993894c358ec0b48a752cd610c4c9c40d58e9249145268c5d0b121ccc3c980d50d9e13cc5308dcd94fe2f6e7ad8f651b9929863a49245149a31742c487330f2603543678a2d89e63c1a06ac9fd145a0354a7380d701a63b84163c6c9058e3762516d63b14ea008c06780bf1dc103565bf8a2d01aa0e7c1dd8bda949b4914a908749149a298492295210d9e0bd4179828504fe0a1c13a83bb26c9381e3d78a710cd605a4c5f4a5d9c0e3dc43b48a74949b293452e9562949b31749788f6f0ed229d436784f31ee23d345264f7196fe27f475194e704053dbe62e86cf09e6381c28d8a4c9c0f381c4fe4f699f363c74731906e9ecb068c0d08f8a945b28b47b281a303423e027b2cf9f035a41c27b0c0f500e907560ea914a9eab3d548a14f5ba0fa3e940d690be9eb340cc368905c9eab42ac10390f09c83390486941d583aa43da7a6d0ef20a206148a04defabb237ba06acb7f01aa05e47cd906f034e431a783d14320a606148784a239e8e445a101cf071446080c8224ea39d46452a5c6d05b2296061487b451b93f63d0c0c290528a27146c2898b8d23190e0e1c183a69e8f40cc0c290d29e8b41447b0818b21dd3d0e93291169e77449c83e81af217d3ce60a980068687199c1a14f35a71650f2798d38b1e55110e23d80270886507a797c8d714992bbe35286a915dd3cb682c81911ed13c6e79691149dd73bac80381911e353c560c281911e293cb67a3819120613cae331866f08f13ca6331866f0901381eba286d11c0d3c9656484c115853c8654b82d515412e36154916a82471c5c38a812296ff2de45bf84bb17193c663678a4c9e2706444fe4db7808e36da785c0831e153c46025804720f53c3e03e80790ad93c2e03f856c9e0f288c836497383ba25ca0f0c1e125d13c0e5418a85150e2a246bb8a929dff19ec4b448f9850e23e277ec4bf09922e32751cf19200a061c77e4ab383161eca53ac1691d45235e46b8a7515665f247fa4ef79e1e06447fc4ef396ae0e545ba4eef96ae06ec6424eeb830a061c77f4ee9862e299a770cf211dc2367a4d2c3a5134a4aba770d3691b3206146ce4c4f8c3a313a76ecb2f157e0e3c558451b8a36144a42ed5cb10b93b6654084c515113b5e5b7861116d93b061c6839b191d3afe0c88f5c9d6302d405b96c29d5f198c33882989d4b09dc14486749a5b344c6a48d13097634b2751c14b0ea654fa750d6c301753a7e81d818521b1389e74f8e2720353a7e7a6819503263bf2713d7611e5d34c630e86171a612ca63678b289c0f452487a818520b127fe7038e2693fb1b3c4fe89ff09822b5a71dd01d1e62062c8624b29ab662ca2146c423080909e613c828c9c73062c79543f180024ca46e18e3b1c720fc46cf4e898d3e11fa082c1052cd1147e353851e9d0b430c6634e838cf655f47404dd182ae3742740c72b3171396e01a803900663bda726d68b2a06396a6ffcdff1c9936de0258db69cf3) (q (ReplayFast.packedGroup 6 0x398e46793232d1d37ae5428a9315122a0c394985083ab3b4c0ea4dd980020f44a918f2909e536d692397d494d3129480e41d58a6207521fcc50324650ac675f847a83ab0ac46da81d502de5c647b841d59b6a0ac41fc81d493af1f944eb41d583a2599c8fb81d529ea5f542cb89fc83ab2e340ea8a6887f30ac46da8503246611042978dd907563a2475883f90e72177c7b84dd98d9e408a6dac2b11b631b3c692c59731e1324e8e690af03663f925aec2c90ce929ce2988f8c800703a400149778d4e25da294c40d0a5129760ab8b5c93bb1a046f548158b92277214dc0e5053519fe34788148bb319fc2ec4873808a21ca266c191099928860a7953687e3047c1f849d7829e36c24ddc76f2d2125ce0ab8d248d631724358422d845a25ca038c42d00e10d4eb95835293671d549af49b187664fba4d2c0353009215633e987a90670edc4d8452b8d5e20ca294c0e910a9127e0c089b289071d544dd43a39fca452c0d190f685630ac43b78f711da6127c15886cf0abe120ca918c9308c6128cc6d9509134a0dcc1d144838ac24d34158876d0ede1d3436785030b2e13cc80e85312052120c70c8a5d2faa29fa24fc2b10eda2884294957b10710ac65fc82b085cb061c6da42b1856264cc172874d0a5214c42cb94e7093e14aca7a91f700f62dfc6ec89d70ed20fe2295cf3107f21da47b8449fa466396c5bf91f6892f3b6480343f98e3604841f842b18b2e0ac49d282e51fda0eaa172c2e50ac2157c36783f90e121da41d584972b5a324c23195232a7a0a2c4d284852982127c539902a892f0b941fc83a50756093c39a855f0d9e165c27d84f30d3e0a54b1a844109010fe63a685610abe1b3c3b9849701fa56b464984632a4611c450683f9090a3b4c8f39181233e00e410d953d1ffa5b1481544978d9e165c279874d0ac24d3481486cf203a20e4227849728aa14ac73142e58d9e4e9481d420985ca08241d78c909d0f3a1c71f8df51dd239627fed6591ff940ee2cb84f2a06f14c44d145d5876617541b35035834a29fa731ca5722965f54731502ba06a416c8d4919f1fca47bc81591e6897f12fc9745035809601147ec502b82b203841984a218e122882814d38b1e513d7639a863b0ee51f368268f5d21d51ade99186b6892f295c87b914b20b63f948d48f6b2d1e1f3424b4f5d83163d72813d66731e23a82811d3d72f023dc2810ca6523ed398e731919ea03b03dcc775011919e1f943ff8dc6a01f445c7d580e106053cbe8f48f2f232538ae7b48e2b0389401e4ff901f2236450c788913d006a089c077840d252140167d594ed1e65388e0748e229fff1c3c7fec9a524b93afe9eb84291e065f0a732ce6521f6088c8854d359d7e4132698cd311a693feea7395f32ce6520c21e976a977b05740a8909094cb2ef45324ff9934a5d02487c035121d3e66aa686d69dc73ddc771818b1f31078e01281e311dd3fc68a58f6b030e43da69cd34b29a934d669c8d349fbb10c492f4fa5816e0ea27d1c70d068d3d667d18f1883eb07d42f74f2d9e5a452278ac9f521fd14362869122917b22f477cca6f1f4a402241cc839074936ce33d867d15c900560c88014913f4cb4a7d889e94af36cc52b4ef7832a064c7804e639cc642ba778c15702a23fca73fc4bb1585262e77b8187030a3bc24bac9ff12ea262c16390d521d2089c7294e47a1ee416c0c58f6a9c7338e48008f15217d38e671c8f15030e3be271cce39202d0ac636784f303a23c4a06ac2b12cda03526adc391072a2fa253ad8af2245277e1de82148563163c178858f0561275e7a18d5b1c8e1b447044443abea2a921bdc1750ad10ac63678a7501aa0dec92296c906f603543a482b10ed21b3c21885691fae0484922952108861eb4baf8882888715dc04987690ede1d243d789d70af215ec330866d0d92204c94f83f10526178c750437b8e920ac43b480d50d9e10c42b48fd702421dbcb2b85790aee1d944ef837b1cfe110c0c14e7f81aa0ac42188a330b3615dc78949dfa61a62a473f49c983223d22181d11705eb3eac841800722110bce183802e856303542bb92452a420bd422080d50562024c3a48f310af20c0c39a82f30f5a27240498ea12ee24cb24e4d7272d910bce36787af0d920bca181d8cd0ee604841818175005e48642b443f181260dd40c142f581aa3f74158c1d10e92035415884411eb20fc44ef8577248a548422086cf08fe11ec744869708520f9417a8569005a3d0c0ba81fd204a299c1f7845287e315dc1b8847f1d121a6c1d142b183a20354b2b92450562166c2bb93a11c4e29a44fe8e0885633fc406a837103a215e42cd8577248a4e84158873312f50ac692295210e921dcc0ba856913924f9c24185cd0cc664e41589563074e097c1f894fd13fa3b0a704ce0922853fc63a480d50d9e1ebc2bb86c92a424914179c2f31ee13f7692294f49e27452c7b591f71e26416a7acc7af0aee545a797c6d123bd3c0e23d869b27ae11fc21f83e481ab163c06a4eff816a048c4d24e2b8ffe20043ea9333298e1adc77240d581aa1b3c53ad2450b3663ba530c1850326436a4d2c69f04fa19d206ac3bd248a496c17887492a421b3c17980d52d0e1db47158f8d17f2146c53f40d585e20354abf89a52be60bc4a9086cf248a0bcc6ec8bf924b603542cd8a750f5a29842b995350482) (ReplayFast.packedGroup 6 0x43c72d80b1006e3bf4c65410f8576493201bc03701c636dc25f90251de2043c33d8d9b0f6a23cc45b86d5044a29bc86543f58c86599c97e85708163396c07184bf1de2043c24b87cb038e02c43064373887e5e1a058ce1f016210342608f011e12032c77242ad855a0ae433a42e18e9a158403841d78d9e00c421685971355075633d96eb1b3500c60ea803105c264e42168bf90d9e3a9caa985310aee003428e8ee11c52390c70781a103ad0b8601886cf086264547eb85c92a26283417042c1b2362a5a14dd17905460a9c7dc41e1a0a62534c9890aa80630744018410586020e82018c7db0d9e128421881d500623a9c08295f92e3205a47ea8e5b05821b3c250810508625c6403f86490eaa075401895f902d23f5472d978108ea11dc0f0879115110786082803103aa599c36784a108625c6403f864908ee119c75395f902d23f546c18175029a150429685971bd63ff478385ff06e500c6250843103aa0414afc971902d218ec3148031058237a40f084c50f3907866f481e119da0bec68d41e18982165c65340318d9e10c4b8c807f0c9217c40b48175029a5e04b3395f9089e1a5c4ba803108fa177ca7f803703c218c476c41e19bfe1474415829b09b2011c0f08e3913161304264852d044e0fd442746298a3a396c31482c18b2e0b02314ce5b1bfe05342278629097d18ee0828db08c63119489c86b714da035c1648f348c533ebc0f0410f9de21f543f28e0d0282233c08790088537423c8698f4920660a6c8cc43f38786102c1f9460da1da413cb478f5e89fb272481944d981d63fcc8378f0914d25a3a24bc7ff10021f9499984972d7a3afc7c544979e02233c78441e19bfe078425f81c50ffe20043f29333092e3fcc75f8f00892f233c83788ab1e1104160ea857702090cc65ab8b4d16ee2dbc4e08b3e820b14c408286cf17f240ec2cb82c114ca37a2160cb7f1e0e29fa0f0cdff2156450c0eb90f0820b07542bb853103aa12845fc876f13fe1b3c21881051d4e15840f089cd14ae0b0427e8e411bba3d9400a8f6885831b3c08284a10862158431d81e10c8a0b040ea8ea7139a295c5fc85410b0a229c6f542c1a59e136450641e1820a1b3c2cb9514820b12843b485610e9a10c40f081050a6218ec25086cf08620784322874d0ed22fe43b785610eb60b047208e5b0a5a380424b94490b2e0ccc30694410d8a5a3401380d8858307542c281e1094210c42b082c11c02360c0ea876917f21dbc4ff863b0d9e1914a2485970a5a29cc783833106e70c0c0038f46866328342ff8fa506e654d2003c00714a90b062508bf90ede14742278dff0b2e18a20f0c53109421d343b48bf903c20cc47ea8e5b05810cc604989e0858307842508bf90ede27fc1198fd51b060c0c78c852d14aa29fc7a38007830a41bc7cd8007219d07860ea81e1058215dc72d42c183c207543a684a10ed22fe431d86311bfe08cc11c876f0ac237a429682c1203e446c79990c72212440cc708ab28583229c16041e183aa12845fc876f0472175c1198217089e07842bb8dff13fe229c19841e18e9a12843b48bf903c218c604c89e08c53229c3ef41e18a3a12842278dff097e1dbc4ff82330a5a365c31882170eb618a40f08f5492eb10f49be46b786664b3a25fd01f1e66431c73190828663394472d8dff1eb20c0c25f86b6858f43940d0909e858308e42eb8233042e01ec2188ed9058e11ccb46802701a2034c1608936858f365c72089ff058e25d487690e909820cc20f0cb6b0992078200ac185002904164f08093020918ee3a684a10ed2293431d869703aa11d4544c5ef05164fecbc74a739cb62a2454184c11b99293629884a10c7615840ea86cf14e627345488577149a13f2548c4a10c76158453989cd14ae1da40ea84b50c56165c5fc860f152215dc4534a9187122bbc9c88a931d0629ea539c4a10862165c5fc863b089e1da43b785610e9a14746ff810514e637a44538f2494e718a43ef410593c2026408249e18242060c1ba978e8fbf27fc6ff8a89150613048a190531ec6319485546299bfe229a018c9ff0c52450c88b901f22363ccc86390831156089c02387cf18021f7c89a803113c11ade72d8a7289431b3c35b84a11a4929ce52b8e151c56401235bc5310d6e54440ea84a11c421adcb3380c1051653d45fc854114e6146c70992a91521388629881d50d6e5444539854117f23882539c57714e538862c28e138aee165c28d8dea8d6f07547c184a12cce496c6ff85770d6d319675f98e48943074425040cb919e032c3f544a18a621282198c04b066129a6999880131c9213e82781911ebd128625087db8aee0752250c1d517f215842af86cf0a3a38847a19083094213f65348e1289431b3c7a18ea718ca3c8c85a900d119e1f9c3f593330fb6213c27e80db14ae397cc778469090a12848868205221d13f6b47844f09fa13cc07b84852c923e7a632d0c71e66039c3148f33203e4534467814f04521f9c3f58c6503864ccc20b913d2d1e5be489a4e2197f21b3c7108eb11dd206840d38a691f353ba6367906f034629a47c54eb183aa2fe4367855f1c423a9c7584ebf8ffe20043f293332cc20502710c51b1efe3afc0758e209d7f3d3428e8a7320213ac677c8a7e8d6f3d0c28e8a7313f6061c7a681d782a2043c0eb814085370a6c46784c50d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c6df81d716cd02e600085c70172357c6c283d71a5d01d606189eb00ea0ac2061c0770e2e1d3422f92f10186006c00e818306e24cea0d7c1d11d0d030e2af856103e2117c03b8043035e165c2cc81e90712150419980c30d6e125a22fc07703a201d4174c04f009a15dc17440758b1201dc0f8855f2ba215843a6866f0cc61c24199959900e90cce33486630dd21bb4733954485d336fc4aa42b19da601da143c6690e2a1c5c2e386630e12625c307863f04ea36fc4d1895912c252c44ab4275850e273437641f1806233ac03b8031017307442e08e4280ef07c417482b103e201dc2b0855f0a060ccc03485990172165c00f84f50dba48cc1bb92688173157c2b08077056207c4199801b017200842c483ab088209d413f97272b2e019c9969440866704141d542b183e20ac4174c73317a90ac60f8807700620eac1428bf92b2a13245ce8aff10c25f520f8c59900ee15843a6855f097e0e943998677050e4dcc1d082e705c60ba408283bf2cd2013c4f08a7112a9075e5b18b6529622db20d7c3a7020b0b9c174808480ef166403b8ccd035e1d34399850324561d3426c81af0d1e1ccc2cb978f00ee15841c481d7020a2d9c6408ac51976282460241af80ee15046668b6719ae2b1462481bb0c62169a061cb671902335ca0c8ac480ef140c03b87332af6030c3a684d900ee1a3c39985972f1e0bdc4548389035e2dac5648ce9190a0ac465f41af99e2030e3a680770e66140c915874d0ac2136403b868f0e665e3c0eb8105035e030c10481f0820b1afc37486ed0c7e2734167810483e3136403b81af03ae1ccc33b8597018607449c88bf907120ccc0f88ac2866706ec809812b0aee5f8c62041f1956a2b043578aa081871d34399978f05ee1a3c45493910ac2157c1c489550c522d8c5ab8b6f0972030c1d88b3f21761afc1d080850dda03dc16740c38e86171421b86b325a21ea448088fd0186239490f8b35303a0b3c59f41af8e9a01dc39985032456136403b855f0ac21a3c3a68733272206ba0ebc74d0e665e3c9c883bf066642ec35f83a12cf2540c4b241af91520e243218ad51a022ddc64881bb03ae1fec67c89f7182501de0d7850309b21d341c48cf119de2dac3948077195a165c3438cbf0f0e10dc47988eb10ca48340f88c850602204c3b28ce72fe21bba0f8c3b308be55dc9688c09121a33a203bc1af16d633bc67884d90712150422081f1190a619462683ab15923024b93812b076a1ae467492d111fe23f442987b700ee20741e8935919cd07c61d9921d02f22b220d7c1af09b20e242a084970c1a165c0f8872928ca23d42b385a703762b049f98ac283e3315c2c481d117f240940f88ad28d6f1adca3288f311d623d4437920d130a159c63f941718f91ade6478cc7196e12e42d18985112d1abe25c8437018e32943d4886b0dfe607a306c1af09b2125c1c4844120161834c3283ab2e4e1ae4357946511d64834a3392f718151abe3a683ab049e2fe40e8844109b261948058691198e315c8128ad3182204ac06383b520263dcc1b694e701b24ddcc6d847d052a009c44f460d87121504306946511d623d44c285670b4e06ec55a460d8712323c663902515a60e9c3fd865b1821125e1c4854116ea519447a8567092e2d8c2cb921316c9125ea3288eb241a1504348849725ee12d43068b6e835f13641c48d0d0e5206bc65c85970d5d06be3a68503074a316426c8b7708821a4480581d117f20eac56a98651992093c0dd812b1826406c06385310aee3dcc7f58ff529ce4ddc06b81af08fa0a5480996350e6a02c2357ccc90d0e12e43c388f310ca259cc1483d1138518a63478b6512aa18a234bc3b3191d190e5088629199118eebfd94648c6323b4a1d46298d7a1ba427189ca8c1b1ae431686ea83af336465c83d70d0617143c086af097252c492181d70c1e091c5d28c1283af32e43c08cd917d6075c12293fd19f114b66458ceb16e2170450944d989b21ccc5ea84bf8e9a1364399978f05ee12fc018838919a6322c5678ceb16e20ecc2e081791ad204ac62944d980622fe40e883a50992357c5ce85c12f2113260e88acf19d6314c2e0956e897f00c468344a199160ec46064497a65e51921fad49b103a2f8a15cc2f910890ac63a1884483af1cd434681d72c4a3d72156c02527fd09b6a578f6a83c32e0c25c8b8e83af019c39a935927f6501a01bc6332dfa272a018c6cf006200dc2e4990303ae3f7400083d10d9e20c450795ea83af075c01b800107a200c4c8186cf03c2573c4528bb083c3171c2e486cf1d860784136883083c33b0c00083d10e1e171c2e487090d9e157c2b0828725c221745078d2c821f369c6ce8d991b421ecc6d140378b2e1664087803703ae00c40f08285056240820f0c03103ae00dc087851d0a6214bc5fc86cf0c860fd42af82ed053a1cccaca8287274a3d6cbea89fd1c120782087c03717f21e4c01893730a62075c28e85850aee15d47ad82ad04be0e7c47c810f01c60ae45388b7f1c72414c7b1880b21e10ae615c83be855b1b3c1768e73053a0ab45388b7f03c110fe996975086e74df415742bb86e611fa143c04d1ec100de2cb803684db09b42628d30816339c41d2403780620eac142959503ae1474298852d17f200dc2c48f12806f0a1413f828704be0b4c1c4844f08825ef447c85770d46) (ReplayFast.packedGroup 6 0x25ce4b989ea9b5f36bc6f34dcd84fa0a3c33a4d59a0b247ec28791e493d735644f581551fd529763ae97b4882f29746e691f3082e47622f2c5e50e7137ae6f58efb030e400a6f5c191030a3c5a6d7cdaf1dda061c7fb4daf832206147864c23984636ba52ec4191bd5263652e898d1bfd233e0af88ce9c0300b40149637080137fe88c815902ba40626f5c413083647826ecc40f082a47426e6c415083a47726d8d11d21ae061481c4daf9d3e447a6d3d5ff1c65368e29e853e83c707740f14da1ab6204ec5fc93bd2f3128de2d08a369b2f17f43664c23984606240c99000984742fc0c69016944f33b417d8c22939327245134c61890e31826afc4631ff11a161d68aee84e307ac34282709ab7019c13f9678942b01b4035835d1429273e3a389ce94a74a843298a5293cf279c28b4d3580fa02ea18fc2f9063d34c626098088cff1ae433f4d2faa5204e428592329a5b33241f68d009a4f1cf438f8a2e9a2f3b04620839518ad31be34398aa87ab0f546374ca5994a3432390c7410a8e1c825f8cd4f18ce345c5f892551a89349694c93948bd302fc06097151eb65ddc013802500fa01ec37786b90bd2191a16ac2d51809261e05f8c7301810d2e1a583452b9a261a68dcea306e24a524d6c563135933de28093f8994b0e6c62c49a78602269a18fc731072e0c7a23fc4e90d2211fa580c3ed11e62c044784c8f85c61afcc1743f587ea333a63cc6c52f5131be63d839717e92f5e2e18bd6863f170c0f5831e953f1ccc54f4c6990a6257a632c74519c1310e12383b129c530868918f4f030e436a605cf6b2376065c82d4c01b11e4e741904aed82562bb20f3c70d05ee079ca104bfda92e04ea5f4c50117ad269e0e989a729090dfe1bf859097b31afc34982e3174a1bb430784b52ad92f5e3c082f90e6249225e8d84927292ec6c2592a329392ebe1eb93f897330fb49cf4b8f8e6a1dc25bcd3f72aa12c0645988892aba17e2304c6c30c112bde389877495df0c04bd949a7827a2f4238cc719134d0046396801095671d2c36285938cfa164a295c3ed0a552a7e41c8fa8953b183c2954a9185f6357a3e4c5010f9128c63958a30892f1d1424b445fb1821a4c1428ffd08be1182544cd35227529e694b87a294e7556c1a042b185621bb2537c70d0e2648aa536d94d1c7d0b9671f82e51c4929a6af48e3294cb1afc1719730860740fc891818521b5001e003830294b34c0c88b4a57804602ec7f84a55873e349a526c39f2fed289e5328cea943b289c50e8f27030a3bd2453c8a723750a0607d8281278128fe4fd8f43030e3e0a183c259060e079250fc0451ca9286e180958c9427321467883b118112846332866b0dcd28364fe857e941328247bd80c0941311dc7fe49fd8cca19ac22097588c6f0224152863693ef52ec347869d05d927ae4b98d59203124c601a94231261278610e822722d9272653289c8939b366ca328b9c9393330c25c8cb2938700041e88bb09383269c2bf49ab99ee33d4c518d02934708dc0fb498b810201e427d495792ae3cea1cccb3516ea0e645a641e196f207824c2ca1f218d253679985a11ec518de11395708c6b18dc31a808483632534894894d218206c47d346e38116023477246dda7021b8c36e96f092ff18b459049758e9e3e8c3ba4267a376099c8cf4967876631f24aec95d004e5ac22f3c1030dca179a4b2c76b0ece1c6a4b0c0bd05020094b8b4959a18e3eac0d8912e92af255c0d281a12135255e86e81a920d525364a690df03463f324a6c1a503563e5a3ebc0890fad24763bc8775122f1cd4ab341f58d3207d2486c3e907ce020cb1948f9a142069c7e948ed8a862c32472c8e51601233e0aa88ce8a9f153c472c54b15ed233e0b090728f971f2c8898fa7223241fc79c9106915747f4857852123dd0e4e55e8b2b07262a72454cc7503f5229e8a5819320b5227e34d97bc90d71c1cb66484f9666245c54f480b98862abc595838f15791f964bf98788fbf03f4a7a47db80fa60ca3e5c7cb01d6037c7df47cba22603847d347278e521c9c3958c688f67485c55047a998421ffa375ca79076a2a82357d33d0d5e2d7a35bc71f28e51abe1da8bfc8c87339c66683d7195918c65f183d717b118a663c8ccb0a9e3382306c54f1b5d175617c85d48c0f1acc39486f08ac30fbc5698be9072e315a2afcd5b17ae0e74647452d81025552126c24d005d13662a1988e899308a49734327864e614a25fc1132b55125e39386f0806f18f401b44618cca19ac376445f84fa4f3423186748667542437642e19ef20a9481742b18d7201dcc3f42878766557c910948e83af0c040eb834483e303dc48e41d782ea5754ae6898708c1030e218842d0dd502e60b797dc80ef10c421686ee80eb000420b840b1d6d010e392872318dd0076018855f0e9a158403b8075008616642cb801d0cee376400f401d803a04dc00d8069019e497492d804f0002171c2c285770172030c77082871269030e51f8a5907ae286a021c07500ee00c41c48541018619dc02185990a5a07a2061c07700ea074406780010cd21c5438b85c70cc61c242b0874d0abe00c42c280b92eee07c431f80c304ea075c09a92471b7e2ebc5cc41f18dd20b8437340c38cc619a4bbb87150e2e1c242b0874d0abe183c31f82750186075e1d08607206d030e2e38135248e)) (q (ReplayFast.packedGroup 6 0x3fc41b7836d14c2138cbcc8215005204e2271c49903a206f44c281b128f62dac5308ff117f2491c3ac8757067616742ba84e30c821a640e0c93714b20b7c4fe81c1201d138e75b8a3f1772128c952421597f2491c383870b02760d1c2c4808100fe01e410a869f24ea180224cc9850932491c0e88f8503a2261475884e303620dbc0e88499248e26147f88e5b0f2624dc639857516b9138e4c2849903a23fc40d89495248e074472d83ab18e612c496685888933261453041bd837a561c0d8433181b2248427180d0837b06f44c28330889311242ce43418096011c70f8f108187030c2b741bd930a06c40e881bd1fe212640e88985117a0d040de81b10a5a295426e452d8ad60eaa26ed49531610d064c281b1037a62d40e88ff1117a28349238341093316741808bd50f225eca1a0c6bd0932138c37686e904aa137450a994531520d020dec1d1130a06c41b6836f1fe222f45fc9247141a284c513859d0a5a15d41d5867505ce1ae4a648bd50eb206f47008040944f07444c28ff1141a06c41b78448942707444c28ff1141a22f40d8836f06da12642ce852d0ae61d642004a0d8f264b52296c68f03a226140d8859d141a140c2968ea2941b1e445ea44998d7a19d424c86ec93fb38547748e07219e061c79f440197f2491c38d853f02721ce409d802b1be2020420049ab8b8e172432089ab1da9065e7348d9f1c66065c6ed49858aee26124dfc49909465f3a4c2c1d105f520eea7e8e3e86830d04acf821486972ecc5da98e3176d0beea9497d4836306c417d83a1069620e60e8890b06050bee0d883a105f51eb664f8eed1cea41d2360c98521e5006e012801b004609444df42fb83a20d2c75841b183620d2c0e882fb248e04ec09c8bf92b62020403f814d0052142c36085c70002033cb06800d1cde62f40fd80391a2e28347028e8f1d2e380c7498e7d1aa214847048a5c8d830bec09c850b004604ec03c8bf9248e06c41a586c113fa02eca9e857f246211bc68b81d12706396c41546c1869606c4198c1d11d610bee0d8834b03a20c0a0d8c8390362491c1d28791019e15d42b99799027604e4ad882fb0ea63bc217dc07f0b365dac1df8a72836320e41d28585074a033c34e8839066229e45138ffb05160a143c8834b03a215d46e682fb0d821b1c3d6859905e220ec28d8d031afa2a440d881e123e920ee41d8641017617bc013976c85f70e940e88f07139207442cb976b05e20efc77a82fb1426368e4958ef6944f11bc5134d359caa032e9e980ca86630e9453c827d1072033c1c485752da2373435886bb077e0d2c0e88ef504120cc253cc34b14c3074445e4839874a1a741a581d110721c2c530852da48e2fe4296813a94c30d2c0e88b8c8a5b01e477c92332c5a111c29698dd040620aa1a5c34b074215dc51dc1d12a52229a1a5d5290695277667789dd19cd0d2e0e8834b08bf15dc453434b88be0e94067857b0aee074441c87070e1a29844418ffb1b9a046451d85990b361eb41788ec101fa262c1a54a3b94c2220c08c857b074a033c6e68ffb012615dc41c870d0e0e4f5c22f869d0af25dc453c8a3b2ed616746d19027037a3a7c69a840094f307441df8e19105629e49e295cd31ba128ca914a79877e0d1222fc57b074a033cb68869d0aee5dc441c870714c2220c049828504fa373408c8e170d621aec22f859d077e06f4a1a8a7894c315dc0e897d486070c0c5308e67203d3be691787949def39548a342fb9dea256472a82fa944f03f451384a32eb13bd68979047030a438a760ce191d813bc63ac859c9ddb06a40d29062993f447484a81a121ad289e23784f285f733b417d8a27075e327a6becd031afa2a42639c0d918e6035a775c46f27993ace20584151d6539e637686ef1c271ae43234635809e0cd40a3863493d73c1c70989ea9b474cb46d14a0d81fa645c9788a0c9ccb39941138e79044206148644ee99f36061c77246018b3a13ec56e8601147d3b662e4844729513b06c6e882a96ff2dfc5d946038c060d1a755c07b00fe3aaa089c11311053afe01880d49d6f3db48a6818721f13ac60ca8c209d3f49e42004e17a6da402c05d4ddf9bbe38bc0c28e169d0f31546078cd51cc704ac17046d18da247d2065d137203e3eac84193e1019644f26f3c21f0385078e0f1821499330e94743483586e20e82413c0350072412a3f4c74d0aba518a21cc74d0e6610e400e877486a346ac82e831722d106560ca97e1218d06560c481951e390b7e88d90d5030e3d2a0a2c227028a209cb298c9905bd051641a87e906a20514731445f9d3e03f42108de708bd3a7e37786ed084a379e35c8400842308446f346358c6a1ce2743cd1706051dee3bd911a9ce75bfc7384a6194c206348634e718a1a3bdc7998197203d399e0c490089cc73fcc18b90848da31b448ff4deba0b643dc0c691ba98ef054c63b4da59bd6369272fcfe91c5d39562d0981321e51d563aa8e549c773bac71d4e558d9a3ffa715c29b231e45b41548fc2929b25347b34e258e9a5b9c29f4265a2be46341328f529c43199c9b34e1f9fde06148344e15a0de061c7844e13881e10548eb4e0da1e6061c7b340079b0627fc51180071e0d3826115822522ad37fe07d9753019e63026f3c6011641242e09d813900f25a523e5c0fd1215070646781c10f9527ae209840d23a5) (ReplayFast.packedGroup 6 0x20ec536814500020f44049866f1d421c3c33487090ee2574cc8a42e580ba0b9424c852fb22e033cc8544fb9b82370c0c28dbc85cb15dcae282e500ba00042e3957f0c850b9602e8589031a3b842b783a482c305840af8e30847f648473641c99c7a05546fe405d89f601741724113893220ea02ec05d17f21c2438787752b62017602e85ab1da5017638786690cc61c243b8805d2dd2033c2ed97773229017627d852f047e16b433881130e2e0e14384870f0eea0e1c3b880010b3e00e433485c70cc6172402f86ed1bbe4f0cc8a840927aa37842b780c12ce60a2c02e832b12e636fc19485d70f861f640e48e111bfa38b4b258dc28adf1c2438787750ee219a433186710e2e0e141c3805f0dda3e74334866f07560cac77f452f89f615dc2b741138e123b4c38785ab0eea56c4089852f09f606342f480fb050a176c1d345e9822613ec0c6870f0e123b4c2d587710b5a14bc33486630dda0e94c8a85da831b29a4af48e11031a376a2edd6e9019e03022ebc2210436391211fc70f0cd2171c2e487090ee216fc3ba842f047e1ddc07e93c3305e57849408a6c822714bc2bb8145019e044c27d83a5114d15be38786690b8e172438487710b7e1dd421787770fbe60bc9e1452f89f60b9629782e50b5615ba0c7d5ff1b4e367c0c78e108adf3b84384870f2b621dd2297c4fb0aee20ec38787092cda49b43ba44fb8b664dfc384870f0eea05c42da84fa8a5b3abc69c44fb8cd2198c933973d09f5141e0b886690cc65cf40e684fb8dda6452271c1191105137635f96d12f6d0e461c8839d16bd12fe507991b17c502e63348663017112662bb8ee088ef0a14c8544679076611453643df8cd2198c1ef86e8888b01bc03698bc8803390c6fc8185032238a4c228db887bf4d0c376438196e6622c5b3436f89561af425296f10dd90cee8e485a1239507860f08b7e86671b6c37042f5894a13ca12dcde9083242b20f2c0270d1a1a442ed95bf0ddd06c620c8dd8830f38348a340c38cda199c25f40b98a62030a00fc01f036202e40c387170ce20e14a2981d10383390c74d81931bf1051600083d12e6a5d0479540b9830e007c05c80cf0cc61c2433489ab27225dda05cc3ab030e007c142828b03a219a433189ab0dda1ba4721861931da299cc8c8eab08de3b4a00fc0b9003e061c41c81b1003e5d5c05cc1b101720e7c0c3890b017205143c89391030e06c405c839f028a642c0e8801f03823c1c3c995e11eb6030405f807d00f60094011825b13921114324851b10c22dc20e0c79127221e443c985e8828b074400f8b8c8173074405c801f030e06c41819757121504c64f08b08817302e400f947b036102e600f81b115de04c4ad88145003e07440c381b12a7a04c49238e5b01722fe41b6833b08ce0eac95780b72ce20a141278477292a2dc40e0859d0d9a1d542b9860315b907069238e5b17f211dc23792750b2e04ec495808100fe467432486d08263074405c8187067611bc00f8f07028a06c4a9e83ab050a360c23392af071204c4ae6832b1cb607045b8851b277e26ec2fe8d34826306c400f818707560a140e88a2301720cec2378f07028a0db4a9e8d8308ce4abcb38828b049e11d41c48e650ae604c40e08b710982079401885971caa61045c541e585e2368a098c01f0ef606c4a4a80b90bae061ca9e805708de11d42278e5b009e0ce419a8d6f03ca1ce44c685cf026216743668507137904c67838485095a27acba692e70f8206ec3f0880d203e61040989102828b06c41b681872a7a074405c833b08de0eac1428d83016e0a2c127825f08ee007c367833308921bbc28e85030eb218d42008e5b1e0e288c4158145065226ec4b98e5505e9051672d89ff028a1dea1a5c959035606947cd433b8b1202e2003ce5b000d02e605c801f03a23e4205cc1b1003e51ec00f83ab030e06c4a9e833b2ce20a140e88389042a2e3470b92cd248e128cba88e5b017263740e0433b830e06c400f953d28f607441c48b8d248e3aac72d94c921ee3f948a590af01be2ef48128b7316ee2ec43f943338d221af4c59900a842b0fe42ce401f8aee061c00f81b1147607441cf96c92e82599c19d41d786fa3eb200fc577147607440c3953d003e075c19d81b106e2007c10a930d030e0eac1a580b7051e0ddca8489bf2a2a1eac36484fb1316573457c87a2842b061ca9e801f03ae074419d81870362007c1d5834b016e0a3c145846b137e13ec2ce842f06dd075e0d8837103a2595c70c8b4d16e62dc43928ebf03a238645b88b7516e62ddc39e8a2e803f075c0d8834b06ee061c1d5828f308a0e240e8809306661aec2bc84490702007c377821531ba0f4424c83df0bbe271a24cc60f13b90e060c381b1308a0ddc1d5828f06960ccc35d8449051611ac36c836faf4206c439c8bd483af06c41a58377030e61141b883ab051e595c19986bb089214bc0eb434b830e53d43ef966703a20ceec6e879c842b15ec23c41c1869633b20decff3034e3de20c3c985037a07446dc8e43030e38a20dec1c1093206f44c281b106025ecc1c0839f292a0bb40e88a59178a2dc20e0c1d1130a3ac40d8836f130a1264530924703a251ec7f88bf92b622dac10a8bef0f261e4426e97990eb20cec0e0859c842b06c44c281bd14c256c4a4a8bfd037a12640d88985292a51ec0e88b710756))) (q (q (ReplayFast.packedGroup 6 0x1bb432089b532723b2c6fb850f15fd05be02e816f314a041c11b85c70b9a513c7218ecf1d863a6c6fc8319053d08de0968451046d094e00985c70b92359211bc093002619c4aea88ee82df01743388717031a0e1409180130cd2198c0b790b3328207a6009861882df004c33485c70cc61724376816f0c820b2c05a81e1b2720e4a051d24d1f260b8c1c1405d8aee004c02e81e103d20864859866f0ce2274c05180f5320a615406b4219847653220f4c5db025907864e180130cd2198c2e485cb0b1a15dc2c584071dc205bc022994113863b840b7990303c2004c00083d10b8e1724ca1864100fa0eac17188bb01ae038c4f9821906f505be00986690b8e198c2e486ed0c8215ba02ec05d2b62491c859812d802619a42e386630b921bb432099391d52340a02ec581034e167c0098001007219a433885c70cc617247ad96730dda163c2c685770b1619040f499391a0605bc75484fb1bde377c02e8dbf10c20cbc19582cd025a1284902881480bb171c2e48bc3178e5c6c5dd4013846e004c02e800107a2094c2d785b51e5611f2129c2371286004a11bc013046e554c129423784c608dc38787090ee508de1318253046e004c13a95112b2a12fa131c253002619a42e386630b92002c37698f504c63b4a13ac5b30025098e00985b9285d094e9bf801304a61c3c3848a410ee9094e9bf87090e1e1dd42838012828b000472585d11d2d01c600085c7155a2aa41eb8aa6802715a49958ed304c615a4ae780710cc6017400083d10cde57ec0a295990026110a0a2c5d304c61c3c38485690ee608f43bb81450862573c03886630f2e017433485c90b96167c2ae856504a609d40828f8f0ac2119a2b4c14508a21dbc02e800107a2171c5078aca84d73abc00085c71d363b546dc826b1cb90c6674d8df906323972131c07104c6051402e870f0e121dcca928bf90885098e03881450ede15a422882628ad301c42b486710cc618d42eb846f052e051438787170b8e173438487970ee662dc368966d0d191b463318671052e57d401d8bd28ad301c433886630c6a175c2378297028a1dbc2b445d780e2175c31a89c300ba1c3c33886630e121dcca9282931216110a2ebc451028a1dbcc9c95bd00ba175a346c3851a723a6a2ebc00107a2171c5078b1884c719c4331829300020f442e38e951cee3b4472c8ead04c5174e33180710e121e5c2c4456fb27205ba2b4c5d7097d11f600085c70add01c60388ed282df00042e38aff16320f5c5704071828a01c400ec55d003901c603881452b6205bc38787090b5615a4218877280e31c3c38480710ee65494038805d32322a920e0c0011c863b0c72e8df91c523a2c11188b12c8101c60a2805d0e1e1c240ba81c108fa174c49280708ba75bfc3b78237097f19c4331829500020f442e384be88fb07040a2876f046e017400083d10cd219bc2e386630b9217342e586e70d1a00742e982530da22c5c58c8e37327208c4c7f98452e0e11f46898ec28da300047d88e5c86f71b4472141c1828a07042db801d085a0dea368cdf91c52042cc1845d38ede08dc02e86d083831a342e485cb028a0074129876f0cd2198c373823700ba00041e885c70ba622940e08e37141e2c5a368c00107a2171c5078b128ba705143b786690cc61b9c02e800107a2171cc9c8b15163217042e9468d8b560512022c04531fe398211bc00107a21c3c38a85c70e1208dc726463580ba17a2301c363000200e41e88de109321efc78f87dd1b5a36649398d9c8c030d8c71780e71b3d17a600085c72865176e338866308a264722ebc5cd134515be49e893507ae24a224cceb30001119e00083d11d1a3a446d48dc90a523a3a172ce331c36380c0d0800107a238cc7468da9271a386a10cce5d043239aa165ce931d2e258c6f1423f847e64841108e488393653c0e4416182c25e0c71e4045809601146e541e18002104c20a8eba83831c3c02898ff065e37ea0d3d6032c15064e1da8a7e828b1c3c38487752b62017400083d113e62b12089c861151d01760d38145032607840e081e10326044c0a2805d0a5e59b417241e1828a064c0b78113085a01740d7c01d0ad1064e08981af032e0634b7f8e951c7e064c6fa41af828a0174089842d003a07841bd883b01fa29b493081ae83c3126402e852f02250706b36818e8227119c0a2805d022600740e0411382261c3c38481e10ee6051402e800107a219bc16580930aee491475042cb8cd2198c373818d1bde2294c8482cb10ba54842b742cb8cd219c4af98fd5065e0cac165456f914a1c3c33486710b9217342ce94e70f5e277c19582cd1b7e15bc5a385c11cbd078623381e08adf17246ba8c371a962ecc4b58d8888cf2fe40a241e182260514ae5805d0e2a119c298801d118206340f085771e6107860a2843100ba1c3c33486630e125784b398f8f10ba1bb4c8a94f5017637bc01181e12c7636fa233d525028a10c402e800107a21c3c33486710b8e198c2e487092a4215a4c6698f5224a1bb42b78f2b14da119cbaa97348adf19a4337856f0aee16140c68eff075515be6ff8588828b0514c8643f5a8220fd2004c7a70d6a1e943a292f700110b96caa8e3e828b56c40a281a780ba07420a2c0010b920b9441d8ec714da64ac0a2970910125c4c6fa8e3f1c163ad46e9850f0a42069c5cb414585ca) (ReplayFast.packedGroup 6 0x340c5708b2b15fe29f458543358e7a621218cc8ff11fa214c3db89cd16a62eac5e58a4f17410ba63a28c2e85cb340c5d38bc7173a29f45c1427d8e7a1d145d4426b971212ec5ca40b1800222f40589673066a396a058c8bd1dea59cc0674007800e02c20f4cb730a8e2da2058c60f0b1e163405882cb031a09ac14f87a704fa07a2135c113031a09ac0f08a83272a2a1a165cb3116662c445738a7d160902c62ba85730aee0c0c45e8f5b074a000445e8303075637343428303117a0eac145825f2ce6015c5118d83104e183c77a80b10596263473294950d9a365c2ff89eb0f8220a462c82db1cc63362165c32b0583396c096ccb9179a2d9c5e78a7d175902c677a86a3117a288cb3987a711fe23f443e87b7292a000418183890c1e1b342fd85ff01621c743c48e8719c6488c66b4007800e04b214fca7f07662ad214dc001066909d60008bd483d309d40f44297800255ea13ac1e116561cac5574175972612ec5c3412d8aee167c2c7858b0b1a04b446b875b0c1e05d410c827504fb5d8c0c6880b03c21e843a28ac684eb044c56a826b831a0784131d46704a74bdc11fcaa105a22b320f0c8fd0f6e078411bd4d106261ca45544219a07e46e489190db268a46ba0cbc2f9249d063635386b315e105863868af6825b0e241d283ab000215dc45e8113049e15cc0968a6f070d04b6000860f31860eb40b08001292a55ec5608aa10e3a06340968b32800f065c00341c196ea0e6c5a641978b1e15dc2c5858d046e59cc307830302ea396c06781c10e6a065c56041758c1e05d43158218846f000433086651b9a1a8439a83a7046700042b9957a84330c0c0b0412d825a2c120f4c8fd0f6e1e240f0c1e115c9063e5c4818f174505860b08a80800f15d400341e196062cac0e4c67d120223f445b87b70da64f747d041a787663202087c7bb0e063442003d6730c1e15dc2c7858b0b1a043c00381a70c561cd40ba8e5b0383054cc274175860605d20d3c5772ce6183c1818161019e065e5628ad3025b1ca4343988d163e27b458340078b1e162c2c6810f0aee167c09680070c561cd42f786cd051652420c7cbc106422f3a065cb9b103a2e82003cf5b071215cc2bb967301961d2c36285fd0bfe001c0b08e5b019e054c1d2877502262a8438e818d163e2c445998c0116090636a33897712022bcc58e8b0310ca0ff20b0ca8515162a4c54798711505001e41380571b061d6c4f5800702a6263409892910ef5054e000876b124d001e0008a231cb6001c3b580b105362cfa065d67300ae360c3078a77322602ec0138023080e052c72d80cb02a605840baca87151a2a0c4f78a9482c3209c4f58a23000a1dea0a9c0010ed61d9c91583a4825b00046e697b6821f15cc2bb810f06062b02087c001021e1cd42f7828b2af60e9a087c389021e00041c483ab074a373413e86a3257a32dca3288eb241a1e9c65c4123800255ec3b58974821f34846878d191a3e347469186810d52125a067c3ad0695032635a8c42808b1c4402240b98fd210e2053c0dd0fad01d60a9991e80e3161444f40438e3e010a02ecd171599014e06f80c880a31c2c40d40458a1620ca01cc3b311a1004e396895a801b088c3f140019da60004035801300d25a8c006800080270ba4000400db24a004c222805300a2013c2e48ecf1c1e38dc5288eb8800302e40388001014e0034afd826a801b0174297400180ba0744038805d0026007c053800d043202e46509903002600041e885c71d52283c58d400d80ba0034009801f0b0a17a2006c3ab0aee029c038990300ba004c00f812d05c64b2c05c847711760b9c12f8dc500ea01140008039019e25bc0a6816902ea0034091810f192a1efa067c1a70b12113c72183630c063c7c08740b980ba004c00f8263014f01c4009923d01021ddc9cc805d003e4a24ae280a680e301740c7807100ba033c2e380130b92190433486630dda642c00985c7019e1734c5b801f058101c60c6805d00e2065c3678013003e19a433180b90dda0f7ca928ca1297a371411f8e610932058405c860f000200e42e38ad315965044c1b8e7b1c863b3c74588f306c64c7c773935703d620dc1a941978026007c2e385c90c8202e2038c071002619a433186e91355063e009801f0173004c33486630dd2575a038c01300e210c4c5e823300ba17242e3864101725974a72418d80ba07420b7c01f154901c6331866900e2017433180130cd2171c2e486410dda63b46e2852f285e05ba038c6e900e105be30080130b92171c32081a70cd2198c37698ed0472085ca5e86cf000200e424c8e611cf6646c949405d8b5a0172096c0130802575a02ec5ab00b901c6009800107a227cc41880130b8e17246b0825280bb160c2d7816f025a017492389c3032e08dcb068a49063201c20b7c577039204b402e859f0ce21c5c0c7838505ca05bc85986710e2e0e142cf82e508a214b20b7c0130cd219c42e386630b921bb414b864103c105167798a7e825b05bc923816f270e017409690b32b6205ba096c6710e2e0e1400986690b8e198c2e486ed025a190422899390526520c6df8145136a0e4c74b4145802617242e3864116722eec1c8814482df01740b7992b031a004c2e385cd046e513c13a9943084a01140f481c084eb004c131c6690cc6650211bc013000219a42e386630b92)) (q (ReplayFast.packedGroup 6 0x51600081450d265b4412792770d461ae41b982e9063e0e4439e8c1119c6335c1c18c5687235a9c5d88687194d0c7e6848c0f19c232d466a83b5063e1c0a1b9cd0d194a0e4466c8cb919ca0dcc62c4391987e35c46a98d951a7e35fc6c9878f018e10dc1f6951f11e505162b08144870751ac43d8a4e86ff0ed4607437b97622e2c5a18f5116b50dce0958b790f1d0c7e951878e85d30e2447b42cb8f4a519ca4782e8858709f43d241458756043e1818987184100262c58001000e4d6400482cb0aee16342ba810f0d265b44ac79371032e2f3c5c98145170e2efc5af8b490d5e1a0cc4441979a2e0dca087c0010b1a15cc2bb9359063e0e9c69c819706e60e0c35f8697021e0b0c3b5832c85870b0c923833911ae59cc05f975331290b0e4ba82c31cb50c7e5d08bcf17262e1c5df8b3d16be10dc359837e832f065c6a042cb8012001c1658b75000215dc3ad86932b1e06742ba92770d465b44127858d0ae6167cabd83012f660e141d6831f2b620b043b5832912e6105c33c86ef01ae3d6c7288e3b1b5e3694071821f07224c7218fd359063e35046908d291a2a34ec6bd92ab0a022e6218fc7790c1e34346bd92ab12024d5c459831f1d0a17d218fcd6b24c63632165c041000d065e6c88bf518f649546b940098002001c2bb857500120c7cb688d1705960dcc5c48b41169e2d645bd8b7d0762065a165c6870d26563c9ac87270f0e23c44758853241a0dcc1bd83a5077e46b497b82ca86e70e94190c3bf0412043a18fc5770b1a00249ac855f07520e0c307831f06e62d3c59b8b5916f61d845c0431f8aee0e0c316860f0efa4d64190831f12ce32ba18fcd2b1a7a34dc5f68c5f192e348c2808747063d0c862bb83830c5a183c9ac87270b1a1a1c3c388f311d622cc906923f06420e4c1d98dec87274b44644970318a10e0e3bc86ef2b620e0a190cbf1064233621c1d75311ad043e3d692471b61002600085750b1a15dc9ac80410d26093c93b86a306025ecc1c283ad071200243938cb90f1223ac906810e801300042bb8041049e4d642ba869324ee563c180838507125ecc1d686a30e4e1a1c3c388f111d6214c906800906f604fc955437b96aa2e8c5e08bad02560f5c28c4009a6b215dc3938041049e1a4cac78301070a0e24343878711d64834bd983ad001200049ac85770b1a1c9c020824f0aea5b4434992772b1e0c041c283890d0e1e1c47988b310de1a8c1bd843707060c8430787790cf21bbcad880d71eb6369416083919bba143c72b4321864235e44748d8e870735746b6945918550dee3438d451a8e353c6338501175d01062bb83ab2a661d3c1809839070a39c43338e21248e56c4ac7804086e72d9c5b283f516da2cd421b88f310ca16421a9c6a73106366a0f0c73f03c10b2e5a283b1191108669238c731cb505b61dd8aa082474934021c00101ea0dca003c123159e05b40918043248e001c2bb858f0b1a072454a416d8246010c92380070f3e15dc2c5858d03920d4a091c043024608641658d03024a341c2cc8d0502da23c44298cd32aa2337a165c1250aee162c2c681d510c200049238e5b2a7a05320eacd03178e2e745c18ba703aa4f7210cc1230086001c02e41e18d4a20b20eac8eb241a23c44299551272a2e2a0c3cba9272a2e4202ed2470aee163c2c5858d030e07245c48bcd175a2e5402e8ba2830f1a9c0c341c985ca3e320cac6a704fa500c0e44187a48e04ec09c95b100f2008c05d80d3147e061c0ca82df1d6e396c169875d17960b2c0ea416d99a64f7465941238086001c0b6813a80bb151c25d91f48087048c1bd80070b3e15dc2c7858b03c201746818b2d15c22cac0898043066a0a7ca26405d87060e9410c80430c2e01741c8829f15a90e4682391c1297e472a02ec3ad077e542cc738b2500ba25da10ccedd04310e0e6d983012f660eb41c18ad50d6e2b4a1c1cb0d165e2cc43a2875128950dee091837b063300042bb858f0b1615d418188bd07120e941d58dcd10c21a8c5e4827d06321e821bdc00706c715dc0d84237846e23ac90687bb1585048e0038122864f000419341c9a9a21ca45b341238b3e163c2c5858d024607240898a8f165a2b845958aff157a2c2c3948687076627b20e4c1230aee07221a9ca8314f62a1c5498a95272a4a8c18941c980021de43ad8a7f03920b9449382c10e6a0e9410c8ac515762b04569987115850b9672d8f931f090b061958aee83933d0c7978f7f13f63e349a281a50656472a0d8c51b025b0c0c7ad88bc824715dc64c80010aea15dc18188bd07123d6c1d5851b18ea37344308bc7173a2e0c63586a3179231bc5d34007800e048c307858f0b1607842c6858b0b1e15dc3079247027604e403c80230176034c72d82c1032a0b9413e831925c504562bb860f248e04ec09c80790046045405d80d32f66065472d83ad06320b94c3c812c8247001c2c5858f0b1a048c2bb92470c1e04ec09c80790046034c72d8a83150e2a045428a8f152a1acc0e49394824715dc091813b027201e401180bb029b0e9475841238b1a167c00085730aee1d6c923957b0246525439a813b2b6204e4408963d18e601e40a69497004636dc6c18e5b017627e416f818714b225f40d896bf000a4f4a003c58b000d0d2e959977c85972e1425d8b9083c31634165834b066a06340f087a08697) (q (ReplayFast.packedGroup 6 0x161cc1787370632252a263c5c50e8e1f244744335866a2c443a08b30849b094412642cb8e3e560a161c2cb058512fe71082cc897b25ec50d44bb8eda286a259c5ab03ad0b3e5a8812b151502ce4db950301660a52065c6930195087e532821f27020b3a254c3410ee9128618688f0813b0274058449b9d9a0c3224cd2ad294a30320ebc58303ad125e17c812b1ad111f63a78da088ef39cc181436f8e8e14aa164c2c906dd119e266888e83af16b400340018002075a00dc00100351146000952a86670004199444980021f2a222c0010891030e00080c288870004be7443980023732212c0012765105e0008a08880300044fb43fd800225921fac0010db90f7e000986c8777000475243a780024b7a1cec00131890e4e00095aa87230004b3b438380023c521bdc0011f010dce0008d5e84f3000413c436f800227d21b1c00109c109ce000827286b700044f443418002249a198c00112410cb6000893686530004a0e41f1800207c2190c00111b50c7e00098c086330004c5942fd8002271a174c0012f1d0b96000979885bf000496c42c18002196a157c00124d509f600097d684d700044d7425b800253a211bc0012f15087e00096d083cb00042b541d580025c9a0e4c0012de906c60009658833b000424d419780020aba090c00102410656000832c831b0004a9f4187800248aa0bac0012a7905360009534827f00043b2412d800212a208bc00121fd045600081168227000447d40e380024aba065c00124ed027e000809e8163000433a40a380021c6a00cc67b3021001e2c0800680131a44ac740078b1e162c00380090146032c56a833507a2163400c80e314ca0a7c1d38d39016246e45878b2f0a8e2c0a071c6eb01c62c3c5978b0315e6257c43d97e681c70cd4071871f0d6e523c1bd868711fe31a456d40e395c62afc551868726022ac200cc18d00321e82065c0070012028c56a85770b1a0f4414f80cb0e9e24749bc835b07ce559c01586ef14fe052c17240cb831a1e9c00cc90111fa21943db80e301962b9457980191655032e065954681c72b6457f801915d1028e2c580a301c60024569858d066a0e0c56240e38146001c00483d1160a2b9cc1e8b310e462ccc3d8895e814700242c580a30aee2b54569874f26f260341b98ac481630ba405840a3800e002405140cb8cf61a1c57040b1a8961ca456240a38b160f442bb858d0226028c0588ae5161e2bcc692801881630c04bd983ad046d028e0898b0516662b9c57a801910ca23cc9ee405d8f421bcca68401580021af43338673029900262c780070aee00241d280410605002600a85770012001c1e880a300ba1a4c0e0858b0b1a15d408a827d030d01761e8805d0b16163478381150162065418c40a3800215dc00a824f0012001c1e8859f0eb6028c367869314ca563c0ce96830082162c2b98575038249dc3518115060255ec3a7813f2f660e1438e8735123a0eb41f3956707d20b0419492ab004e1bbc2048973068223fc47e83311eb6214c3db80e31b4a36bc71d821f2f6a52d440e8b53019604ac28c411597122f3c5d68ba316aa1a1c67b40a3800201042c6857503823c1c45e83031b9a1a8c05180b1139a23ac180920d097a5eca058c175178d028e1358bc8802b15dc00a800680bb16342c5812500ba07545e440158082028a004c009000e00542bb8575008202c453281968163000469c83a71ce20c8405f975303ca1372051c8bd017e030401382fc802b002400385770ae6005402080b1025a1ce42ef86ee808304e409d802b022900560008573000e0024abd968314c61d6c0ce858d0aee167c383870d0e6a247402083e72ace24341f495b105821a4c532824f004e00b43778679130610244b983410462028cb4480e31bba36946d78e3b002a087c78290792d7e06b485e414d86de12ca004c14d000e00241e8858b0b1a341465b8d0d19c6331c353869700324a64381414d800e00241e888610b16163466b8cb719c6331c280801910c6214c5228c56822b02041f04009800e00242c685730aee04540a681b119a632cc6458cc30e521a1c35989b08363096c1b1414d800e00242c683d119b233246838cb92ec6006495c878e822b15dc9238e5b2ce60532004c0070b1615dc2b9858d10c200240d8805d822a0172004c8610ae615dc2c58009039206c60d8825baace177c05841c987a204946548cb919561ca428c887b0a2d0026430858d0ae615dc00481b1122e02c2004c75b248e07241728e5b1bd2390412d90ad2ace56c43159673098e12ec467819d05be276c98940078b1e162c004831f000d0e0e56093dd2b222b0a18fcad50aee1634569877f063e1cf438f837b07064f743c28adb15ae193cc0085010a8e23fc1868aa6870723c44758889241a612c5758a830a02151c8a3893f21e50dee56c8ae930024a8c9c9431f95a24d64c068ac50e520dcc14f831f15562ae432a896886e70c04bd983ad158e0c7e39489ec85d31a243438a98821f4decc6c40098b1600240878006830f2f2c5cf885b030d07a60f48b66828b2cd41ce8b74821f00042bb858d0aea043c5bb81450d265b445b981c104fa0efc1bd8bab0d5e601c5d0427d800249dc351839116e905162b0827d028a2dd45d88b64828b2f2c59d8b91173e1a24303410f8002051408796d1032d043e1d38d39021d) (ReplayFast.packedGroup 6 0x5a5a005c04d0015172e02689148b9301344e542fd809a0bf22e3c04d138916e602689b88b5b01344db449f809a127a022c04d008909ae026826a899f01342674591809a26a22adc04d134114f6026899c8a0b01344cc44fd809a265227dc04d119113e6026899288ef01344c84085809a263a017c04d005d01ae026808480d323e4898404f88ee229a026c04d00d601a40e6404d89f215dc4aa804d009e241a27cc04d009e396c4aa44d18d7602c225fc6a71f3112ae27c87a089131afc25f448389125cca23fc3b30f7511e6343982b2a8d10f63549814882f1d24a4442f38a061d34409411f823e0bcc0c1440185da50ac04c43cb887a0f2a1fdc61100210f2e34f80b08777622c476438f8e625eba1a7cd1715a6044668b8111069d0d6635980c709f506560ca8774869f345c5524349851a54643b840158a7a005219fc5af09650cee420890129990cb60ae80eb13c90c6635c831885cf089c11586d4857f0cec89742b7a25e3df4871428381360cb212bc9c912ad00f601e8794841f0bb404c420d856e10020f1c0450739074e3ac92ff0426074c362820f04ae0fec24189b7029252120dfc35d1152268a0c4d667003a4912024c049277504760ba8eb08133026410691168133078c04c919d02ee04745fc8f46830f57bc00d80232c6d026608e81b9233e02642bb8a588133467c2a08099037e061c8698f470312491c8c5908f003e0a0c8cc8a370a3a14848ca8541057e56c43bc42bf8aea0aec20b807902750aee2fe84ad2a310a0eaf7801b004610bc9dc877885031ea46e341af835e15c20f8c4a503e109e600e8570841b06fc0e8420b90060d3c2ad41c38456070a0dfc1bf04f246720dfc1bf233e15040eb41f9804e0f2c75041bf8b5e467a0c6c49d27e9047604c8a7e82230e3c55a4099a33e02640dc85771c8102660dc8099248e467c2bb8a22813302640f1410787fa59ba04cc1f9013214e48ca851d034a463c1958111020e491c819410783463f0c8ce840f009604948cf8107037e168408e8dd0820f4674207919f0216049415d962f020e0476c2180d32331044619c8130820f03b401a840f1289034e25285ad084e07c204cc1070296020404c9199022212940f885ad233d0266083814b03f20264013802d01a604461408fc281a7467420c85a101da059c8c38163206600d403c807f01020aecb1680d101a61b2c24284af232a074c0258111057e0cfc196811d045625f48d0963d0bba141c323411d81da40cc01a974d2682113cb3984fc8223465402581d3053a467420c807f010245b409887c109a2205c367820b0a0a37548aa8a770c92178c2ee8a3d2b390266083814b00f2013c088918f034a06ac8698fc301325c449e7820d005d04460fc919d08321684083814b02ce058c15d833922da04c4024828301da40cc01a84fd2681041e0fc919d0372046486981a3034a3f0c8c78107094a46642d0832b067a1384088802b031a33343ce98430e6a5a343bc41078232434c0d18fc3037204445119033023a046c0838023005607e48ce80d301b201f407b91990b421064173851d0a7658bc8cf984303ae0f94409879c85cf0ef4270859c83f30aec0dc816905ce0d248c791872cae58ec298853521a600a4011811b02220cf419c81a32066288c8b681311f8601241ac81f901b20ef42ce82798b56467a0fcc0350962129425784ab2332465420681f912621f848c5964122aa09e40fb81fd10263c2a1acc0db01da034c252919886930b9c195918e85cf0694b2b90d2857705740a88157230e423c819811127710a0e14081751f850a060d181e3a1a6061e2bb919e803757bcc858ea71dd61a4c00d411382120d2418b983e80df286482b406d8d1e0b7a02fc99d028e389201bd28b05050086348843d0d7a402c0d883bb2b410026004805f0c7a18cc27486912dd2008401b80068043002402f8633004100de2d782ba804316ac4a54009801213a401085810b7d008601b802100be18cc996989c806f017cb7484e9001218fc01b80070ed203ecc17874f0c6601b4ba8968d125a061cb67406d801212ca003c0070b7d00deb7489a11332001a004c74f00be18f431f84e900125ba407c806f00da118401b899900a202144ce816502c20d144ba81e312f6620201bc5af00be01ac037806d305e03e427480372ea101be07c8c8f022501b602f86db01f218fc17584410775017e27486912fa228442c0847f08f2017c037802107ca01b439a96ba80bf13a4508858108fe5ba4be8859100be1d3c07d86910dce1afc33692e505021c3417382eb2d965f6c1ac8385077d0b9ebe884e91422160423f80fb0b220b9c4cc92670ef115be2b78ad285031dc44d6877280db01ac036806f05011646be884e91422160423f869108f216fc2b285630b2201b4010932d0502019a2c8d7d109d216042df85650ac60414508847f0d2211e407d8999046a5c2c1f280272b4115be1c78aa48ad71b243d7456983560a9c029455f8d961b1494641b383661cbcb27452f893a5b92296c6170c22328a08ac1151405141e8928390866f204c39a85ed066e3e1cbd344fb892221bcc3e42e98e9a0ba2270c1d70b7d137638f873d2fc90dae17c824506d50276a07809d01b113369f4858709d260bc39b894b2ea21bbc35c968d0856009c323807b24b90c6634793e9256e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc48fa40c99cfe2b0c03483890192113c367858f09e62b2475f81d131b903265688ad50e7a10dc33e984b097e240406488b73022183c30b82d480d31ccc034811f0f2903267908aa1149a032455a42498392615a121cc79100d072628183410a7d047e08f833f1591047e0348733158610dc3548e7f03922b2c1218ad508ae0b344808ab525ee047c56696e11541090e2cf87330f2e3afc20b860f0c562b34c698599158d07262cf80690e662b0c0e487971d7e105c30794b1158907260348733158610dc3548e7f15aa072455a82d9048a091c12482cf04860d8450042d98efe19f42ed8ac4859f2b5421b867d156a0324122824904860a7c19d4243886e19f443288b708b65584c39843c83931dfc2e184370d5219f41668865116e1bec0e4845b087a0e7c1308a96839307241218a96859b24049ca8275158d090e21b86a910de22dc2539203154107260e482430f6501a6561869d0d2a2a5c56585c306162b540e4824504862ad455080690f26485a034c0691592113c36784f30d2a2b2c3308ac31cfe2b14a5884c30c1e184420f97a9159907263bf84370d5219f44719211120223149ca987925ee1c0456383ad03922b32034c33f00d21a5473f8acb089e2b141eb82cd07d2476a166c07d01065d2c16740698d2a2b2c34e86670cca19843998ac3086e39fc2d88069085e18bc9ae8771159a2b1c39d830480d316c42da8acb158a0f5c22797cb2e2a1b3cc13987509ee036c07b858b158e2b142cf8a7f2da6395c09a806912e615148cd8a971246247c79082d9059a4d0493f880e86171a74367951d077a3c8404c43058c2214aa17eca5f1f523afcc6e42d5aa162b320d7c1730b6606ba167c50503ae156a162cd27098a19f43538897118623ac2d185a90dae1b4c9ee841d02be03ac114948c855f16ec0eb42ad85c6092cc01400797f256ec003425b867e40f2126ccc90b1e32fa10ac2d517b9083619f97d4827b13043a1954882431a3c10683430dd902cec3b986a814302842c580a12dd2113c15686a7055e02cc19a8ac50f4223fc43e8ad1027a2ab43908aaa81670284b74844f055a02cc05ac73d18c902ce15784410142161c34e80b32ede290cb6740b3814202cc38393e88167110405082af0d9e113c12d85871a5e02d401580b302fe0c1408c92b7087202dc126869d1e6e5ba415681210e3a060c25a85b5058a3b6c4358201069a0854644980f07063234aac8e19208e0b3c5cd42158d4e14b44388d6725420854a0942c58d4e0eb41df82c52556603c1a3890119120d34459852d11961f1464d4183b1364cb41f297490b7d02d605a80b31486060a059c4410b0e1a74a69923108ee142c28480b32edd093615780a10882161cb74844f055a096c367869d06be5b3cbb782fd049a05dca69923108ee142c05942fd86be0854b0983b3190e0c2c5b3424d8d4e4aac47f88fd10fa487c17e8c55189e093217ec38d276d0abe050858727ad09366259223189102ce12680b2842b2dcc1d98c8c836b2b44562813d86162b2a050c44f04b602842c28214816702d4145802f2e5a5ca436640a18d3a113c12d82ad0b0a1e6c1c48579088205dc05082af2e460a7c53f859d2ee261e42f487590062240c55087fd301e3a7c29f813d036a299c2ea8ab481430abcb9186cf089e096c34e81d1003e1674399874f0b0a1104b67850307f20ba49ba812105fa0fc40188393049a028424089412a2a262c08180b3026e0d5c2f185ed064e0e0c2af853e855f1b3c227825b0bde17d41df869d0b0a110400f980f055e1e6cb6f87330e9e048444189410312177c2ce45f58bde0efc34e85850f36113c2c2825b301e1a742f786cf0b3a1d6401885df0e661cdc3208b29240115460638ac2855b096c2fd8601055a5ba42c58c71192233246808c5919b2342c672878105f2151c2fa42ad8b0a096c2fd86012d9e1a742208e9f15aa1b3c0e8801f2dbe1ccc3a78911055a0484441818307265ef424086cd1282262c081829d01b610941ab8a891e365bdc7968189082208a45bb96cf08823a7c0e896df0242220c544804b04be33c45058cd91c3a06ec2a891448c07491c5fc813b027214fc04093c68c031b3c1cf92170d9a07522fdc25b0bf62b54c07860114863242300c4410b0a0744b6f93b5003e1ccc5268c9d17fe3bbc5b083bf0412528a2fdcc5904b62b542fd980f071a007c300835f077e162c2c38d2f19b204ac6f28d0b182633943a08be88c030d7c1c145fb95aa0e34b748cf116ee33240dd87fb301e304a2fac5010b8a1d1c44345df88825b3c2818e9f053614fa1ddc79d0776239212dc5df04b617be1cf92d684b7096c2ef45edad9e4a5405a85ad0146142c0c18a2484b7096c1df83830b0a47322f4c8fd243e2ad446a8aa48bbf32a456085df1972311409587311456165c65545df8b1a32b22edc5c307ae219c32f4225844a3742253c8b710ca19f422d86d7014a0b4ca2e438384124d545bb4299a4f61fe414c434381ee0e0a132cfdf295a22b49da8de880db049c03640cb8d76032a0e9cf53238e1bdc1328fcf094e46fa0e4c1d31541047e35a9172802b072426b8021002a0d0a026c04d023d074e02681d280bf013402f41e3809a078a126c04d049902ce02680b28baf013452045d3809a2702082c04d0209136e02684da80a3013402845cd809a) (ReplayFast.packedGroup 6 0x1f5451a9655237a46d42188239081a59340358f751f9603d48c5415f8266595c86d8155207e448c0ab8035007e03c405580d3038e2014b4391bd1bce0c120aac03f02c504ce055819c81a706940ec4061a07e46e403097df01a603f68d1822303dd034e8dc903f006a448c0af934080c3448c01a815f2682468c891815f0396082c099403fa24603c4055851d0a6214e429d91b92366057c025840f248e40fc01a803f234603f47a780d3065a462c8dd81c500c20554bef41ef843a45720e2d03f2372103c22781c52fbe11a42398465236a14a47e58197066107160af84670aa9034e8dc840f0096448c0af859f270646ec0078043038a3f2c22784692d7a46bcbef87cf10920b3a007d123237246ec9c191a3207e057c04c800f044e233406997090fc25f7ca7c90da838b468c81f80352372179c08191bd2fde08ac3e0948d112a5f7cbe58a470b9e1b3c31340fd807e468c923903f006a14c48dc85392366103c025912302be14ec28e80f1015603f42cf938313e246ec7e5846f2dfe436c08581a31eea462c2f391bd2fde5b1c9a387d92fbe531c24287d281fb40fc8dc840f0a3a46ec07e97df08ea055648e81d70f3903f6b17810b0aee436a01fc03f011b436c024c577237500fe01f83410092491c81f8531237214e48d9840f0096448c0af851d01e202ac08591bb2c5e5f7c23a81d732021e74449876b0e6a46f448682a122b900fe02492470a6246e429c91b3081e012c891815f01e202ac9c189f123763f2c23796ff21b6023401f80990ad2076201fc16701fa172c8de903f007e2584bef822522b901267a78531015607149c1804902aa076619591ac8093059c923903f006a14c48dc85392366103c891815f01e202ac1959709235a0cbc7e5917503560224b2785690fb2462c0248591237907160558531033b46ec0eb8ac882ab448c81a90da80c301841e640f181da039406f91b51e9e27c47e540aba48e117c181407fa48e0c0a002c22702ba03ac7ba80052522167c029c75b003d00ee20c82f529ee46d2007cfcb00ae448c8d1815d01323a7474c80a5011215a48d68053034629d486d81192c7646e405591750c6e097c01d833d001e46ccb60853900fe07fc0788081057a100ca838a390bfa177405840f1805a07da007c63704d209841528033044e0574075840f059a21cc16e8a1f2522152c00798250916120a055d123013205740448569067246b2029c089014a02640ae80eb038a014c40082a5266645d4055825f2b4600ea06ed2530b1102f620a841d081e0bd48d791bd236611a420f849d0a5e179c6f884f280cb055429091af237a1044019804701e2462c05e83db0a6e212c423883d07e608142f885f30c3612148ba80dd00c902f602391bd235e14840aa80f123161504208803307d6067441e888d0aae5fbc31187b501ca02f4891419d81e2462c208803307e608142f885f30c2618542429175291a0376b0e80dd1f9503c6208803301ce08a43df87b5291a213441e83db0c260fca05ec54109f610cc16c94d68123529c12f809101e202f413b828922ba0674aee82b5053a0b8c15991bd103e1fbc8ba91af236607640f794f32a6108768d1821d044e08ac8ba918b237a5a6c1394305865e45d217ac40f082a46cc1e291ae85b316ec8dd42d59c4653e2167c3c308160f62166c04b081e0cb213cc2cd0b7a05cc13c4235846a13f2166c42d0b7a28ca11dc5af159100fe11d8427020600fa162c22f09f9002e214800b2dee285c11c802d03be17347da96508493053c01a8047081e393a021c3f505ea5c14252846d0085090e0159626827b1c4c212411f8e6612a2064ccf1076a0ecc6049495190901767908ace806300c45698ac304920174064873d0d521e82064c8fd0f6e4f74562405d95a200c456184371cfe29fc121824900ba2c0c497893306b22a8406492f708fe2bf41688ab68193147490682c50b16333202ec03115a62b0c01882490192047c39a82430aba10dc73f805c823f2b4cc388aca81930b345618249006210dc73f80c9023e2c741fd8b24823f1ca4c388b170e8628ba064c44f0062162436784f304921dfc53f875b158610dc3548e7f0cfa173c09e93dd023e3af447988eb11ea183c432886f116e22fc90685672dda116c36b8261282e0f44064413d80620b34561824904861d343548e7f0cfa2b24592813d0e864bdc30784ab1202150443285032dda0f4419b42cd8492090c3a68a7f00622b0c73f843706b22a84362859311e64f74569424980d22b52121ca7f158601a401884371cfe2b541ac8aa10486092458742439cfe2b0c0348ad5086e1aa4166890111fa21bc45b87b7091a00649ee83eb0c1e090a166c517158d092621b939529be0d644808b2515662a8202ec6a9049223cc480805c84931d34354886f116e123400c83eb0c1e0922034c031089e01a419f8588823f19f41a593dc819333b45898c75153501a673f844f0d9e163c27991f680632b0c73f80310192047c565858f159210dc3548457113a2b14c4585a2806301a4568803115860b3c19f899705990b3e018925315922b0c1678afb0c1a2c7a167c6fd2efe2c144a388c2806300c456180c90e6e0b36565811f91422b12018c031019301a4568403180d239fc22786cf019213cc08f803123ea622c56240c9867e032208fcac90a9e)) (q (ReplayFast.packedGroup 6 0x1c3409e40758f3e0e0a032c7830221018e1c5836a80c316dc15740598e8e2c0202ac3b7134d00fe07a837a807705ccc31402ba0b60c548d440299a72000a00dc1750035008e16497048037391cadb8ff0801f1d3400e8774801b3cf40c5902c801701ecae040038006003407891228007002c0018029001a4e0a001c00f0052167c0019099004640fc00d802b14ea013cb02402bad5600a200dc4b5001646e4011903f2fbe143c8dd846901ba2812007c0290b3e002c00791b3003607449c1401b801646e400190990b3e008c25294e703e23d3c213842f2fbe0192007c0290b3e002c011903f00064264257800f003600ac89193832e1203dc21084f52376436c23481a12fbe30b2015c029095e167c07996af0ab25fccb168f4f295a436c04d802b084207c2015d1b5237600ac2af80b108e65a0a015c00b00064264011903f029e46bcbef845505a9006e00784af0b3e002c8dc80032132008c81f8109029e14742a1961f235e04bc3f087d110a2006c8da93832d5e5fcc7a780872cfd006e07b84212d6213d41e0844f091d003e005800f00364e0a014c00b2372008c001909900b200fc29091b3005600a401d801b804640fcb5785590035003e011804f2e1216d4210800e8057002c8dc8003213214848d9851d08321054015402980b200fc28e800b000601847e591b9213214848d98029004640fc0a78035008e01548d1811322ba018c0d690db2d52302c38296cb1236113c34f827b0132239c93a822727ea4c748d797ef18520f04acd4063804640fc0019099029e00fc0148fcb00b21474005806100aa468c089915d237214848d98035008e2dac19f85b51bd6302c07c87052d96246c34f827b0132239c93a82271c0e4fd498e917503f25d4409697ee80c3008c0018a75114e12cc5b5405580ea0162025d6a9181500fe02c800b2372000c84c8023207e042403080630096085c04095b9007e29d40b88532807f008c01f817501e60154605408180c60164030800b2372000c84c8023207e04248dd808103da0cfcc454081800601d401f8a7480eb008c81f91bb0b5e5fa42bb801a80970164030800b2372000c84c8023207e053c01a8047079a5afc025988a80c7016403080032132008c81f8109006a468c63b800b2372000c84c8023207e053c07e97df0aaa275c4464061801646e40019099004640fc084814f00c6106420a841d05ea46d48d791bd009e175c8d181430fda1f9c40c87dd00c2114c510855306a90186b288dcf08d2302a02cd1bb0476002c0ce402b805646d2014c00b2372000c84c85212366147401197df0a8e012c0148cec80970cfc8dd4049867e229a005c00b0b5646ea01fc023007705d4286400b8006426400581d122460684046400b807e000c84c8023207e002c03e8081010610a42118431236646ecb0391bd236a000c84c8023207e053c01a87eb0076379c48981c322ea45748d181dd037d010e2bb8302807703b4b1f9122801700fc8da80032132008c81f8109029e00d4023803b02e628cc2b8851d0eb605043f687eb1032010c8d1800b00ea45d4162809901de089c973840d2d4a46ca021c0032132008c81f814f006a011c27d876f013246f4077841b0991002e0019099004640fc0a78035008e468c2298235013203bc11392e72d6a106c8d7800b237900ee02190db0046117c01f91b5224603b401d4043a246008c81f8185007e46d40768003040e426201fc04921b6554c891842d001e000c84c80f1040d003e86d8023207e003c6f5403b800642640118281207d008eadd8022805706348d7402380064264891803b0092436c015859f004658c2015c04921b600ec5fc91b92246000c84c91bb15924e0c0c38f4f007e147429091b3093a10841ff802b027100fe0d08151011605ea01dc04917f2436c75891bb03ae061c89191bb03ae000c84c81a127062daa011c0ed004646d2014d3f52496483ca7786050c11008e07580e501be008c8c58f4f1f961354048402381d6039406f918b1e9e3f2cb3995dd08c611c40cb401b9f7a436a007c01b1f79000e001800dad5246ea001d123015600fc001889100c2436a001c03b237615dc01f81632246000c2cf800d270646e48dd80bd0156436c0d18fcb13e2010c7a78923001d0036001859f007e448c07880ab02d2595c86d8059320e055481f963b0a6a46cc0148023009603148d18a7f034a00348d6915d06720a6c43a9501026246f4208890f0eb635ba062d65721b602ac891806181a629fa02cd1232cae436c7e581a3007702ac53f4003807e448c05580c52366000c448832b21b646b409981551f9600ec0ab9247207d00ee45c82a90609000e06291b3007e448c07880ab2346057408d91b90076057c257961f12ba539c0b191af2fbe46d47a7806100b2000a0afc0c52366046c8dc803b224600fc07880ab00ae058c030411ba246468c0ae80c5236600fc07880ab2cae436c08d81c70ffe1f540aa8fcb298e1214b3a802b2a7105562119627005658ea08dd65721b6108c01f9123034658ec1218fca818b02ac891804b026605a4b2b90db02aa40fc01a815f234607140d181a52c7614d47e591ad0052008c08d833d014621d404c832d018a10442299501237907160af91a30266595c86d8155207e448c0ab803502d2012c07880ab2d26071c22987ff1006) (q (ReplayFast.packedGroup 6 0x554004809a82ab2dd43cf8b670e52162c0668b6882a71ca40a7c58b01362da20a1cb690e8a2d9c280869b2dd22dcc0f4872302862dc4a45865116da23fc39b888910fa5eac29297470ebe08ac5768a7e82875ba45b993e90e6e2db4445831916dd05060a081318b0604c20a0cb6516ce2dac0a08b770b322da49f68b6d0b8e03a20a0cb6516d612e421b8b670f3e18342ce8b730e9a10ec399867f003a003c0e48b6f0ee20fac3a18a9c827b140447083ed0a8621b2098c0df14fd040647888ff10fd026e04d80e9803e29fa04dcb7716ea1d1404d8b730a8e2db4340989128220b2c5b188f11be6214c5b898a112bd026e0668b770e8a2dd40748b7301e62d9caa8809b169903ce43c8853241a23c443f40e98a3a18cc9ac84df01b60f449fa8b650a82298c5b38b6f2836511c4e740db801a1de2047c3ed0b8a10dc34386b30e8a140439488f311e223ac432886f116624e44298889241a5bb422e84950bf2023c28c85272fce03a40d940cd96ee2dd44c48b70813704ac53f4033ae7a5d2c0e8800b039a133c04d8033019a0cfc080974b1e064f5c06f87db1ee232ca066c03301360734080974b00160744b9e84610dde38843588647015f0cfc9eb403382760734ba5800b099e012cb9e803281130dfc685403383a200cc19f91a8806704c404c80f300ae040406d81d1027a050419f80890066089c60583ab12f6097c8e682a705b602bc41187d5019a089c82d91f702b212dc70e4141867e3f9209ec09900ae3d8c7728f0102b200d411381d1067e16cc6058f67075625ec20c825f1eae0a9c70e412f81be32ca04dc09b0b1e074204dc1d100961d3c04d87330b661dd204dc13b03a20cfc0e8804b2e96002c267813d01361574b218c0b097a04ba04dc04b02c21d3c09e96e710261dd40e6810103a21de4b9e974b0016133c04d858d0b1615ecb69804d12ea21acc89928b042625ec2ff8291077e1a842dc409b83a2040422085811d12026a09ed74b0016133c098404b80965d2c00584cf027604c60e8833f1c8d012e005835d03a2012c097837106ea0ddcb90973d039a04043a7974b099e04c41d5813d04d61db439a81fb1aae0fa419f8132827b012c005835d2e96133c0e6810103a20cfc01681d12e4204bc09883ab2e9606bc2bd8e8907c204ce52d97eb195104c63a78733093d04be1d28583153d012e005974b099e5c84025412d801a26ec37740eda06240b41528f7681cf2ca44cf8d02817b0cfc00f40af81ce0a9c41280ae81370eac605408785f63fc203eca5b08f62a9c56f8a9903d6002c0ff916680eb4fa438580ed0d364f5c919989f2d9e03f403e83e4809b16bc33b800d0e9e001c004858b0b3e01340b296d52e7a1182026c75b0cee1de40b0862d0c7e18cca8c8975068a0134382857b2dae25ec043825d0666158404d8074810f1a4c5328298809b5b9c2bf866508c2113409180ff0176013203ad7fd03fe2d2c2b0903d236e425c12491b0801b163419f812f2b6200242c5859f026213c407f80f901e61bbc0a9800d064a0ff42bc804d9c8e04b2006c0ff30c21bbc3b58767245a18b4a8c860f1c42118407980f90cee1b3c244813d001a021c2bc80bd07fa0f3c18d95a7009a600c0e981811a7201d4104818e810f3d1404387cd2082121c60b8c1507ae306a006c15301e603e407f80db0eb6144c05e975d0266003486640bd82e202f209ec15301e603fc06d81710eb629fc5508513027a02f62bc80bc827b3e54099908b1f6e06b4866413384360a947f08fd91eee09247c44131a4ce04be27084f109de14f2096c3e314fd046e05083a0822f16b405140658f060e940328002822715bc0014111ae021332083c75302d903be3a48b8e80fb1a6c03e84e524ba009c07781b081fb5dc4220976e81db03b47f880ed148603f2077d3d7087e0442076ca4305f65b24ba0807d00f204442c5856c80e3037c6548d2f00e25f5406f8ca9274a007c2c7869b0f2a1c2c91980ed2e8213a40508cd281db037c654869b0f2a1c2c919809300e24e9400f858b0f364f5c088989b1e1e4cb492e839f2ee101c606f8ca9274a007c34d87950e1648cc3cd93d701da01c407c984524c25b2c96196cf0305037e22780df0d3a03bc083870501f202ec04b8ef8820f041c8a541118b7e007a084c3d707a652da077c44f01be1a749eb879b073e03bcbb883e702125f542698a5a81df042422793d701de3a8a084c44f2b760422083c44f0372041c084d529027604e403c8a56820f5f4c0dc80df0d3a558c2278107003e04242df410781be1a74ab1844f27ae5f0c083879d037656a49d68b6c821306e43ef8b8c820f113c06f869d2ac65ee4a7a858b1e1d037e22780df0372041c06f81b92faa037c0dc95291fe1041eb9a80fd92162e32072d3d70cee1a3c07240f5a4aa3332078cbf90b7d018e12280630f7a09c2077c1d12e960fa42da8a5a81db16d400f40dfa29603b4054844f27ae5d2c1f480de81db113c136914a81d701f403d810101fe39e2072d7152ea60304bbb86ef00fa01ec70940df97c64eb45ee40dd85da017404c40d38ff20a6407d8292818b559cbe586ee817b0c8c0834029875200a2055c0d70d7a045a04dc09b01c23d0204dcfbb01ce3b7a048c509079d00ee0b8803a811b0f54427408b9a36389a01fc4b1007d021e00d8ee28103) (ReplayFast.packedGroup 6 0x192c6ac80dd2a16039a02ec7332ac63ea454f8661106a0444a9d92a7154201741da918c822305c4088415d80e200cc0b997ea8223281c01d40fd80ea160c07e40a180ea160c05080fd954a037c62240a18b0601d434e858d0f360e7c1c495630142001407e873d022205560188ac0814302bc2c180750d3a16343cd839f0712558c00280fd0e7a04445608ab5053e2b3c56580a11585044606f8c7d0572329a07ecad101be32d2050c5c30d060554a7040758b0601d40388ac480eb4b5c2c1869b08823be4a94858d1e6e162c9d280af014204440ae80fd2f7a5dbc1b8817f088616d4016807503fa2a9453f8e1901ba052c44886c514ee039c1a840fd8142160c34d84411df2162c9d280af01fa0576ba096c92d963c3c27040a18d36160c2208ef925ae162c0578a432d9e03f414284390d4605740af80a118a5057e00280a119ea322c66f85c3029d0576c4e84e930d101d62c1869b274a110403a8ef90b6a5d2cb658f0282b3160c56a80df015e167c65c8cf925ae4e942c6858b1a1601c41268ce50a8e14044458d010632341c050840105a20e820abc7992d0a1e6a088c583272e1c2c48497c10222534a0aac68f0482091c550821f14ca0b8c5d286bf024213bc224980325ea49f2062d7ed07d25c34062414f8e8a14040a741538e9e06520a7c73127a105169da801a828711ac4bc41418cda08b4b0e829482630bb402e898115c104760bc849681574e0407b82df0155046e47f887d13b22b12089c19315a904361d28112819b047472d409b8b921bba047c0cf056d00a69238b8c800b2d9c0028b6300522dd404d8b6f011e166c066408f80ca023c022800516c62d9c5b2810d0b8e2db49f6936e821b026c5b7802916ea00145b18b67019b2ddcbfd93dc81370194047804500522dd40028b6316ce298cb41935916da0f5c04d847916c9026e0478065000a298cb41935916da18b40228b6700522dd45b1946f09b22da2032c04500522dd40028b6316ce2dc4c3588f310ca026c2a18b69019a2db4be38064819b03340478b67008a026c2a18b690e9a150439a862b0ee103360478b67008a026c2a18b690e9a15040148b7516e261ac47988b7000a2d8c5b789d10c1e2e3c76b409b96ce00a45ba804516e261ac47a8567000a2d8c26285a2811f01142cf8b6700522dd4394800516c60e0404793f316c9023e2cd800516c600a45ba8b7316ce1ca45bb809b14d62da4032c59716c901160148b7516ce1ca45b58045019a053a022cb6b02ae2dac032858b16d203345bb8745008a2db40028b6716c6023c35c874b0c5a21642a080da811f2dac19f80650b162da40668b77090a00145b18b67008a2db41eb802916ea2dbc04783ed0f1e043406d85650ac616c41cc81050ddd0436ab3951923a903362c78b6a80cb00145b18b67008a2db40148b7516e20194c388b6480cb019459f8b710d5600145b18b67008a2db41eb8b6b00522dd43948953129e16545bb93dd311a62ec47988f111d6183c30f86211dae219445b8853241a51bc42a8b690a021d14c47851912924ab42a481db021a0c441d882fe80cb00145b18b67008a2db41eb802916ea1ca45a6868b166a019412586bf0d262f6421a80b080cb2db40148b75000a2d8c5b38b71311a183ca858ed6808b2dac0328735019a046c022829682371cd45a68b6700520d3c53f83a50256096c074c74f05c9033653f8b3f0e6a163c5bb8b4d16ce00a45ba8729000a2d8cc53812b038223cc47888eb0afa214c417920d247e292c5ab827516d21d1428c83d126b22dc424c826f075a2cd412781e703ea1d3c135406596d6163c5b3802902a62dd2025c171009500a60148b6b000a04c45b140298b3e074453f800516c6007c39980290e920b9406f85770b362d940a084b9145900a653f859f003e1ccc5b38b4d02562ddc0328b690e9a0b9401440658efe167c00f8733169a04ac398874514562dc433b867f0ae62dbc2e2845905ee1d3c05140298b3e00145b1859716ca050425c84f320a500165b3814316d600a4220806516ee001434d858514fe2d34398812b003e1ccc33b8b71145624445b4973b05d100160a18b6b00ca2ddc5ba8b670e5211040028b650b2e2da42808543019a1d1426b80f30202144444483d10a465f341f58175302d00160a18b6b00ca2ddc5ba802916ce29fc07481d5000a0704a3240058d662dd43948953129e23cc47888eb116e20bc90692f70f422dbc37f86b916e22d340e0867b0982614421e831d0f16153400240e98052019453f8b7716ea2d9c3948b35028a510c475920d0f762d341d58301075a04acbd9857711090196014814316d62d9c2cd8b6500ca2dd42cc8b691aee0552032c14302b900a60a18b6b16ce2d5c032802901d2046c5ba8b690a862dc40af815905e247f405e8a7e82b30c6c2e383ad16da1a044b48b4c82372da42808b710d7655fc5b98741077a5c7459f83ad0b0a4b5c9eb8389169a2f5c5b640e98b3200a60328b7102862d9c0748b7516ee2d5c53f8f51167e0b0401440e996e2161433b80e880cb046c0328b748237056434d858502361e6a0afc245048e2cd413e8b3e82b32d9c0a1859902b2057653f957f003d05665b58b6916ea35dc2cd8b6482ab561c5b841438286163c5bb41438b1605540a181578b1a2d920aac58b16d21e7c5b38b750e52)))) (q (q (ReplayFast.packedGroup 6 0x451c879829b034a472a03ac57700a501c6bb583be8087010c033c011001605ba021c0430e6610ec23e40438016014c0e8804300c7004455240538b3600442cb800500162a946268c591896007c33b8c530a2e240c2b394991891010638c839c807300440028c590766310201bce19276a3e12008c0530016004403a4013842a334a008c07d0016004400280130d2a494c9eb8389006e00e46788c852ff21dfc17c817907660d9c41f882f063a0d3445180b919d20e3c66d403980264f5c3999391001600dc00881d1000a01f40dd8041192233640bc812b0aee00e2020c013006e494c1c48011000a01040d38c812e06018c982867f120a21a2020c011000a06ec095800b03a2407c39980e880733fd45fc804102761b049ac89d4806f1ccc009823327ad004e008873300fa004c21d8389006e521c01c8cf917d64e440f58cb90f72336201cc011007200dca4380130cfe1a3c3999391018a019c03892d1075a1c6414b4071801600140dd843b071219fc0e88733120223fc47e857d10a61fd4038812b0df2067c05080a90c622f7c80a874d0b2e140c30140a184ea32aa038cca9199e2f7448c81e31809019e5f28cd119e649546584039801633340058ce7006e521c5f0801124aa55fc6564037802610ec1c4867f00160044002807d006e33c46748c850e861ab417c8845007232fc2cb8cda806f01f400880130876002c1d08067071219dc33f81d1000a1ccc0dd80371922322496888ff11fa214c3fa8c8102561be40cc819f190605dc052874d0b2e0074281860302a6287201bc005037601f403382f902f250946b48843024a1fdc0cd80a500e20efc35f82ad05c6048401b4071801607442bb8a1c80cf0eb410f838280c70be400281bb0766509408e9305120a2202009c00b0022001403e80131a0e33ac2e08cf500c60e24033948728f2322c08e8cd280cf00440098cf5000a018c03388610741019e9d2812e80c700143998dd71f524dd45f38cb3072e02a403181ce8027002c00887330026375c9ba806719ce2f8407a8cac80cf004c6eb800b00220744399836300ce04ac5ee83970005019e00281bb203d004e39983630026002c00881d1000a019c0dd901f025601c49c885970aee2724516406780221ccc1b18013001633340958733001e00743a6800b03a200149c881c9245a32b432183f701be40544e484f3023e15dc1634013801600440e880050e6601f49c8801319e233e465c8cd919ca4eac262854310a6226c2d24013800a1a9c00981bb203e04ac66589e71951004e005800519ce32b46668cdb0b8649540a78be1290e3212008c00b0e664e44560807d15aa2b2456280131586055421b84b9159e10ec33f8acd0e8604f4563874d003a1dc49bc860f00222b2a009c00b0e664e445628ac100fa2b543bf8ac9088e165c56385010e8a28a42a18acf0d1e10ec35e80b100ce2b2cba1801305f207ac55a9487152d019e03396791ab6077cb8b407d80a6002c03e8075012f002c3998a5f2afe1d242cd8a9f05ca025c00285990a0e02844e484f30aee38e47fd8bda8143166454f85750e92166cabf87330d1e1aec2e3843b0cfe1344bf6857307420d241288091022d025e2cd957f00162b245618ac102aa2b1456785990b8e2b1c9f68aca80fb002c03e957f0b36166404b8ac915862b1c5608155158a4fb456785c71595025e03e87330e921664283878d290e55fc00581d1000a0b940438071272e037c09582ed10ae40c2043c7490b3655fc39985730aea15dc05180870d1e0c6c1bc84d0810f002c4e484f312ae0db4611407d8016014c03ac01f15a101a63bf920d28521f1a029c75b00161e7403a859900fa01d406a8053158e021c560859b00d1021e3a0854b00fa014c03a85850b363b147648ac3158a34c4280830d113501f60298acf00ea021c03a86bb00fa014c3ad800b0b320bc41de859b15422b0c063971d0d7604847f140878eb61664314407d94fe014e005805280eb1d6c005801f15aa001403e80750eb6002c00f8a97050e2ad203ac75b0016007c03e829f291e23f490f88ff10a601d455a82f90e4a2b1404b8389062a02842c2955115822b1c306808681431a743cd40978d3a1cf4a6e865706ca0d9c55084ff048205dc11b8ac30c1a4c84560407d8eb6002c00f807c80eb1d6c005801f0e7a002c03a829f0236523a03ac0050e7a002c56289d911ba483403a407d800a1cf4562807511fe21f403e929d158e183c13a8737159618743098acf047e2b344d980878b2e2b0a03ec00b0e7a001403a88ff158a622c3ad877f0a3a1404178849a80eb51ac129406dafd62b12005c58f001501763a78390801701740ac80a1015e162c03a85833036242434783a100fa16fcba5800b01d601ac73c806d2ecd01f63478f0b05623c3c03682ea80eb160cc0d80a100ea16d4072807d010e2b0203ec68f01be452c53f83a101563f941d181ab106a473202ec05d02b101ee041807b09ed017603a80a101fa160c02e807d012e04ec078858d304d025e2c180710256160c00297d529060304b9a80bf012e377403c858b2da501f603a858d02aa2b3a02ec0af00ea02842c194af2e9656ec1f4815d00ba16340ab85b507420554a4a813080bb028405780750b065d2cadd83e902ba2b14a57805d0b7a01f202eca7f00165d2cb9f80af00ba) (ReplayFast.packedGroup 6 0x1d243d786c70636004c1f68d4280270c6c3a4856b0f5e1b1c2cc8087005a471400b85430182021c2cc87490f5e1b1c2b5831b261a163c0168013013200d4a86913d0b4247aa009c0bf002500b6986962b080e101401680832e1e277c71540c1818200142c785990e921c6406a87af0d8e19ac2b5831b10c215fc9da8c5d02b10306002831b0e921ebc3638087012a166406a930d051a04240ab91c4816305147d54095802e1d243d786c706364c340688cfb198235dc6684059a2fe45f42d09108802f163c9868ce9010e16643a487af0d8e1a8c2b5831b261a163c02c80e7018203541f68017238a02c430788e9116a4a8498588c70bb2025405f86d50ca612540638004817f1b1c33082a3054e45ec7ed95f3028102c68f880ef0c2203c200bc5990636163c07380d50e921ebc36386610ad64c34b158407080a5464016814f0ef208c40788611002d016604385990e921ebc36386a30ad60c6c986858f00b24734058860f017e0fb48f7962b080e0a347f2802d0ef20aa4118918081631d1c900951923de0fb46a580b10bee0a8c95a872b18c502c645787b70626318a02cc5990e921ebc363856b06364c342c78ccd0a0202c430780bf07da03ac02c828d248a47142bb8b6b18ba035c06740598e920c6c2c780ef0ee236143868059282103ae2c7831b0e921ebc3638599199a02c405f860f0e52140406a94d10ee21c3402c40bf8c1e352c06a861101de3522058c7490f5e1b1c18d858f197e1ca43be88e9115e1edca0884c729a20bdc6c285731025021e2cc87490f5e1b1c2b5930d0b1e056c06a8087017e30d460c867b016223a445787b72a8e3332058c60f0c2203bc61940878b32056c06a87490ad64c3405880eb0166183c30880ef010e35dc61240eb81d635dc61340b389820dbc52988e881631d242b580b317f6056c3d786c7261a30745fb87470b8a02c433d8a310a02305a059c15b0b321d243d786c70ad64c34059811501621304a3d857702b902ce0ad87490f5e1b1c2b5815f09822d0c60b8aa1037602ca0afc15b0e92166406a87af0d8e19ac18d930d0b1e52848fb898b2e265b4c455415da3de5c4c8fb415b8e9215ac18d8c0c801f0d04007414b8e1a1c4c1ad816082471cacb5386f10e860b44591403f807e048a08cc119029615dc4c598dc82b33864b2b808e81ff1d244cd80ff0ef2637439a823d32261914177842b050a510403340ed9f9203b418a8fc522de0a948c2415799be0fb46614127824e0b7a006c76f0019017e46c821100bd054e0218002829f18e41ee8c6c828b3f8c2d08fde827b1bd4a1c400b80162ad209dc72510ed0226568800500c604ec6858089027a0e2462a872b12ed04f603180030736315209dc58f003d04a6a408028823b05147f2410d867e4732084c3af191503fe3bc8775085e4a1207cd14b30b24732070d18d03563f0205dc10d276a0e1a03bc043023a000a01cd495007100d607f951a804f391c5c680f90176009cb3980571bd652bc145825f1eb6026487b905b1fca459c01a80e1044204f409d807723fa056c4d287c12fd620341f385cf03e501de5c6905b1bd6391ca57828b22ce04f47ad8099044259cc7f280e1006a03e405d802700ae0a3c12f977523ce053c2168077086247dc7b792010bd617446b18d33025204220a7cb8d035e37aa09dc40907c2479c20a8413027504f618b804b235104ee8fb827923f90446088820e821b0954a07400b80160432003c00b000d043e005810e8263002c1a7408d80160232097c00b1949049600599168243002c2f2411f8016202a08ec00b0ac1046e00597b2822f002c4bd4115801630c2088c00b271103f60058d7a81eb002c86140f18016361a075c00b187903a60058c1081cf002c6c540e5801633ba06fc00b15a503760058d7281a3002c67f40c580162cca060c00b1a9902fe0058c388173002c66340b18016307a057c00b1b0102a60058ce2814b002c68640a18016355204bc00b1a0902560058bf2810f002c61d40818016335a03ec00b074901d627584e50a7901c627c98b50ba60e1c225844d061200ba033c00b0b11018e0058d0880a7388404a98988087002c1d5403da9ce035c9da940f1d4601e4040838680734ddca5685be8037006c1014011ae125b5c2df400b80e2014c0318043001600f44e48075000a004401c8c5330f2240c2b3930f02a900f6038804300ea019c0318005002210ec33f838900fa0e7c6288c47188a014c5528c4918821d0c422813d05ee00f4625407d80e2014c033867f008601d40318011007231145528c5125a24834623885f25da2f4a03ac00b00223132038c00b00223134021806300ce01c42cc87330e92141c52f80050022045404b8087154901c6008800b0cee13cc17e8c5280c7002cabf806280832bd459383ed162100f639982e88073010401c8599075a019c399874914be0c6cabf8507007a15dc03840418016018c1d6804080e3002c02184f304ae0012031c01f00c501766968ce480a7004462c404380a615dc2cb807500a6010c3c887930b36111c2b9807d00e20174002800b03120744538828301a25dac19483a080bb05a402e4071852e01c41d0407d80ea01f402980430f2201d42b98153001607447c2800480fb1d3c08f407580a6010c3c8800b03a201d42cb82f10ae6007c53f83bb215a)) (q (ReplayFast.packedGroup 6 0xcfc1f14069800a086419f8b8c802f005c00f80170196029402e83b712a20eb40028aa11592055456a81d530f20254480882110de2b0c063806909821974329849305561f941f582010c1e182a00bc0a500ba0edc06580050602093c2c5833f002e0e141c4808904322e34552815502da0752044c301049e005c1c28389067e029402e83b7075a032ca5685b50112009c34f81d50882534cbdf98872ce202541e4850b051602eeb94802e8113022405d8ad4802f162c052805d076e032c0028177002e06e40688aa1066a2b544f18ac281a3005cb9085b500ba0edc0ab857b0af206041b8833f014a032c12780271816075405b988711de0254090815e802f05fc02e8371067e005c02bc139114d005e02e83b7014a162c19f837101a2000c2bc8181276a05dc2cf83ad019600141278aa515420cd40aa8ad50d3e0754161809511fe057c43e805701d64bac09a9093062a005a02bcad10e4a015c04c82931b560b5c561891f036a031c4f185e11fce1d8c31240d180064ed4002924706560ce4a4088a701d62a94550809905c22b0c18a93ea814b16340524027806605ac03c802729ea0dc460540bb89ba037a052c24f0232032c02e83ad003e2a9456a81b50d323b6406f8ad102762b3202ec113003e1634002811300ba02941da810d003d0296180805d053a02ec08980cb000a029406880e911be162c67840e99992031c7d540d18eb25da401981470689029606580a501960c0412783870226017414e80bb1a1633940028cc9018e1d0462c877d2a523364095943b0a8e14046dd84a080bb017406880e901fa0174068824f244a0e243a88c0f02321cf44b840fd80ba0344074824f244a0e246018bb1181d034608980d1049e48941c480cb003e16343a882d1021e19ec28f89712d4e1d0c67e40d185a2044c065801f0b1603f4087858d0a3e1e8448088b30172034403197ff015101760658c13019602940658d0b0ea2093c91283890196043c1688113003e162c2c68d010cf61e1c47988b300ba0782089c24f244a0e241808387019606040b4811302462a82089c29d0226036408c8ad501be1374568416981962a941279225071200140918aa102263f440638ad528ce23f43db816902322b0a091caa5021e2b5406f86a70cf6048a0b7c0f90009032e00080cb0af651ea0b6c6a3066a2b543d088fd0f6e05a674080de82bf1d5c190403b8b6a0134409803a82b70594019413182e600ca03ec07d0262000a093d14b215e06a48e640018d9e000201ac1270069003600680348197032c01a405380a600d20abc6cf2eb5050e367814280f71b3c03d412d825a00d2026c04d0069026e04d803481b7036c01a40ab815600d2010c021006900ee367803a82a7600c01a4015802a00d2087c10f006900260048034829f5e3401a414b8d9e609a0a2ca65006905062288034827b111401a412592fe00d208fc3df00690476230803482330e9c01a4105820a00d208ac6cf14ed0446c30803482130c7c01a4107b13a00d207fc2df006903ee0f2803481e3561c01a40efab1e00d2075c6cf292d039e367951a81af18cc01a40d58c5a00d2069c6e50069030636f8034817f1b6401a40b38d7200d2058c6930069029e3488034812f18f401a40958d9e1b32048c4ed0069021e2748034810b13c401a408389ce00d2039c6ef0069004e0e88f07248e37a400240018772163c0008013003e041a01bc3010235000601b800080df02e4c358cba80d3130424840378772004a000c06f28fe01a42c780350b32035414e800528f615ec2bb81d131ba13cc4c5869f2da6000401b406f8b1e1e72034c29d02220fbc0a9404d809a1382030c061024901962258090806b00d4669405582021df403488d311d604f201ac06500aa337c01a8c8b012e2b3ca0c85991a0d00d601a85c10b3e07445678c53025621840374055806a170402a8097006a341c2a18729282a169c1c488990f6e510c5f3971f023d015601a80970b825002022d5b12a52052c1c3403580e6337c0418085008a341c04b87290a021d1456781011112021c01a805519f5021e0428d07012e19343d088fd0f6e50ec6294083810e3032022cc8b010a341c02280970e520ecc041800b072a05e4a2f88fd0e0619643268e3506d1021e567804519d6163466180c7067e0a7408e40858b1e33aa041ccdf00e7162c675406fa03654a4923801a80b3035c72d4035812e5fec3c2402d867e021200bc1bd203d004e00985990e921ebc363831b197a005c06a8cde802f004c18d859919be004c2cc87490ad6301c00985990e921ebc363856b0636163c66d84c1000a005c0638264802f163c3d786c7131615ac0029377269a00dc08c808e802716643a487af0d8e15ac18d8087002e02540608013005a00d41f680b323da183c308854301de333a01ac7490f5e1b1c0438013006a02e46238073000900d63a487af0d8e15ac01a93b528f631fa01ac31b0e9215ac3d786c7010e030400b930d0b1e016401a91cb0a8632ea01ac6c70cda19840418fe3054e0264a8d82ed2a1a00d411780fb01a6097c4a6914701fe56c403781ab0322029a041c5430d8e32ea02cc0c1002e021c3a487af0d8e15ac18d858f1c56543401a80b1057e0aa402c40138182025404385990e921ebc363856b063600b4009815723d9004e00b8543012a) (q (ReplayFast.packedGroup 6 0x56c43bc80d7002a1d3c301859c801f12d4004800b014e000c00f8005117a05d402980211cb604f408f800f0e1a010c00cc285016e01cc04d809700bd002e0058002802f15dc0e88003002e002e03f800a802f000c1c48009000a15dc0e8844100fa01dc12780e3004a06ec26584c1002e19ec6cd88f311d622dc9068019292a00140018219117a33240ba80cf30f1006635180050aee000c2cb84b11cb6023c0b1832b131a1dec1738018802f001400181bb228e01f4180811b075a005c05080dd0b2e150c0574017b0f223f448187b70ace01bc04085970d86526400b4025800a0324072835319e1006622788bd08ea0534c209135095a02b489e4017815218ec66e400b800603340024009804a00fa001c0df004e002c0018389002e2b24016817f0302006419f858d008e02c4003824f028a03bc004804d15424ed4b0d85650ac61fe409b8105154a04b407640178092167c015800b0f3e011c00b80278016012402088fd0f6e009a001c0030016012402088fd0f6e4ebc5624003809e2a5c0058047000e0024001404f8056002c024879f008e005c54b402b80562b14024804700160014180810f05e62a84565805b28cd012656a803f008f037c0238ac7009224ec56240498016000456a404781be166456a867b009223f43db80468093010403e4047aa8e2b12020c2630009009e562872928862a5a00cc04705a60044b8485b1067e01f4024801901b615ec0bf80c1017e010407f809f04b22a8409285128033006402780490b6201743bc4019802201f4023804f009216c43bc860f004e093c25a833f09aa006492381d50d4601541c48aa51d06037a02ac2d31f6a050c0364019802201f400085b5009e01242d887790c1e0014b8484b512da2b0c06f8ad50f764ac400c404f809201d4008833f0b6a5c240028055009e059c48340558b1a01ea027c4db02a9012603e8007004f5d04002804705a60044b8485b5067e03e40138267152d011e015807d000a5c242d885b5067e011c06d817f01a6030405f9115013e0382023c07d2e1216c42da833f0132040c00280e7076e03e2013c37100150046011811700fa16d40118011004e52e2020c14101b5009e1be80c2804716d4011804f0b6a5c24013800480470014b8485b50046009e9238e188047163c2c597090b6216d401187df06e65d0414580932d5a118c04384d50af2009c03e817f00721de415d83cf005e0c1c2ff972d012900e600288911c31009e0028e19000e138a011c5b50419004608b804e801b012419f966d0b7d000e02b800d00060014259800b0052241c2718db4801b015c259800d00ae12cc2c694e700060044011400d80ae1634a7380030b16003478793a100473fc40054003867e00142c680310006003406d804d018202fc05580f90b720e8a006c031229600142c5858d0b3e16c42b2805929ce009c7b596d3319e049c8578f9302a2044403997c3001a011a001c0030b1616340118081015202e4031939511fe22240a780f527b1008e05a8023195232d46538cab0e4614042a38bb1020203cc02a85151112053c18789cf18b5008e05a802319c233145e88cd480471c7c080939311d6483497b9801197632f40a78cc0800701a419f80050b1a000c02b85bf00ca02149d080f88007015c0118069067e163401f85bf010a01040058007000600e41d1800480070dc404680028083001401487df274236d4483402380d20cfc002858b0b1a00fc06d804d01aa12d42da8085018202fc011815d0212241c6da804080d30cfc002858b0b1a00fc2a085b30b6200ac2b2805929ce009c7b596d3319e049c0628b1115ce2c147c9988f02222c7a032c0710052002a023c099229647dc8d490af23ce089c0238e5280bb0cfc01880050b1616342df814b00f610bc03580f700b3241ca4083a2806300142c5858d0b6a16cc2d7805700a25b5cb90992d0e0a016409993f51156324c6558371181600c202cd74b0b6a16cc2d780510e0a5c8409996cf07c10146ba580590b1a162c2d7931500ca0174015816b02e2059403c85b30b1a01443a7897502c21de4c4080a32cb658f401d8673089a02ea02ec0570b1a00cc0aa4059a80a0f1cc4040578b1a16cc2da804d005500a6014801a807f03c403e402b805601f2013c665007e009a01bc03700f900ae0038076804f4e0408e4025800201f200bc24f016204f2003c05d076e009c55080a5000a1544180824f00560e140658027154a005c052805d076e00141af800704320094aea832b00b10096180824f070a02c41db835f00ae05d47c980d9015602740a98025089a01cc0598b212a0209d445683470b3a1c4419f857e80af015c7cd4007954a5da4a5681d11f36015cc9a800680af097cad28f791f66042c145827f1dca1b8c04c98fb0fe205f2015c05d076e009c5508aa5014a00141b893b500565da4b9080031586031c7bc83151f8d00aea94805d014a0edc9da8371004e2a84552800500ae00ac2bb832b120d015e00183150aa23de2015c5511f8d009e180824f00d20e140bf8027017a015a013c01f0b5e00cc0b2801f02620c041278069070a5c84bb481b90196000c097817700ba029400b83ad000a009c2c581d5020e021c05a86a327ea4aac48187fd036e47dc01588ab18c247ba034c01f014a01741db8005022e01a4a56803302ca) (ReplayFast.packedGroup 4 0xc03b80050002001c004874f00fa0c042c585b3325a00cc02583472dce1de42c68031007617fc0ea4001800e0024000801100190026003807d049e074400094b908bd001e000975700f900060008005800e01f2000c07d001e002c0e8874f000a093c000859d01f600242bb8371093e54a4bea873502ea0a3c01c81591c323b643bc8115025100260e880050052019c00483cb0946004a000c00101e1003e00785b300fa012c0ad96e714360dc4a698050801f01f4180800b001e046c01184e10af2590c25d8296801f01f419f800506e200a2005c58b001e01f40e8824f003a001400a8371076e002c2cb8067002e08647838061117900560e8807d000a00dc02285970aee5f54a7380f8801f162c0e8807d0162093c180801d0e9e140c01a8119001e15dc03380090aea038c0598603003238e405f80830122005200cc01d08de0062007c07d049e162c08c80b1006a0744005803d001d005629e8778801f07440b7400b8a06074403e800506e215fc226844b00360eb403e924702920ce4045802f05160c1a004c003003e003c2b9857703a2002425a807d17f201dc00280030042002c00a808e8043093c34f813d003a23da005c003001622f41b68285027e146a00ac1751179003e0e880170aee15cc0538003003e002425a80ef001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34037 : (runProg 6 (evenMask 217) (s34037,get4 s34037 0) p34037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,Z7062,(R u1 Z4 1)⟩,⟨Z917,(R (R Z4457 u32 32) u96 96),(R (R (R Z7851 u46 46) u64 64) u128 128),Z917⟩,⟨Z1814,(R (R Z5235 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2649,Z6186,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3713,(R Z7198 u46 46),(R u68 Z172 68)⟩,⟨Z1114,(R (R Z4739 u78 78) u79 79),Z1114,Z1114⟩,⟨Z1975,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z6509,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,Z7403,(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4865 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),(R (R Z5646 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4170,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),(R Z4996 u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2376 109),Z5816,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6905,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7083,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4496,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5267,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6270,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),Z3763,Z7267,(R u65 Z219 65)⟩,⟨Z1132,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1132,Z1132⟩,⟨Z2010,Z5556,Z2010,Z2010⟩,⟨Z2805,Z6577,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7449 u46 46),(R u65 Z431 65)⟩,⟨Z1314,(R Z4894 u78 78),Z1314,Z1314⟩,⟨Z2198,(R Z5670 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z6780,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,(R Z4266 u90 90),(R (R Z7687 u64 64) u128 128),Z706⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5019 u79 79) u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2472,Z5974,Z2472,Z2472⟩,⟨(R (R Z3232 u47 47) u64 64),Z6937,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z7137,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4566 u106 106),Z1023,Z1023⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2713,Z6342,Z2713,Z2713⟩⟩,⟨⟨(R Z280 u78 78),Z3823,Z7302,(R Z280 u78 78)⟩,⟨Z1169,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1169,Z1169⟩,⟨Z2038,(R (R Z5603 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z6666,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R Z4036 u78 78),(R Z7475 u46 46),Z515⟩,⟨(R u91 Z1388 91),(R Z4925 u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z6819,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z771,(R Z4303 u90 90),(R (R Z7775 u64 64) u128 128),Z771⟩,⟨Z1659,(R Z5046 u79 79),Z1659,Z1659⟩,⟨Z2507,Z6038,Z2507,Z2507⟩,⟨Z3352,(R Z6978 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3672,Z7176,(R u4 Z155 4)⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨Z1952,(R Z5364 u90 90),Z1952,Z1952⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R Z7366 u46 46),(R u4 Z340 4)⟩,⟨Z1211,(R Z4845 u78 78),Z1211,Z1211⟩,⟨Z2065,(R (R Z5622 u32 32) u96 96),Z2065,Z2065⟩,⟨Z2898,Z6725,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z566 4),(R Z4100 u79 79),(R Z7542 u46 46),(R u4 Z566 4)⟩,⟨Z1449,(R Z4978 u79 79),Z1449,Z1449⟩,⟨Z2278,(R Z5774 u106 106),Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R Z6870 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4430 u32 32) u96 96) u106 106),Z7810,(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R (R Z5120 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,Z6126,Z2601,Z2601⟩,⟨Z3417,(R Z7027 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R (R Z7067 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R (R Z4464 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1818,(R (R Z5240 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2661,Z6214,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3719,Z7220,(R u1 Z176 1)⟩,⟨Z1118,(R (R Z4744 u78 78) u79 79),Z1118,Z1118⟩,⟨Z1990,(R (R Z5516 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z6526,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3911 u90 90),(R (R Z7422 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z4871 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5650 u32 32) u96 96),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2932 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z655,(R (R Z4201 u32 32) u96 96),(R Z7648 u46 46),Z655⟩,⟨Z1500,(R Z5001 u79 79),Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),Z5843,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6913 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7091 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4528,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5273 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,(R (R Z6290 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z248,Z3780,(R Z7279 u46 46),Z248⟩,⟨Z1146,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1146,Z1146⟩,⟨(R u111 Z2014 111),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2809 53),Z6606,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z453,(R Z4004 u78 78),Z7456,Z453⟩,⟨(R u91 Z1372 91),(R Z4898 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2216 111),Z5678,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2952 57),Z6785,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z711,(R (R Z4274 u90 90) u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z711⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5026 u79 79),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5990,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R Z6942 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R Z7148 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4579 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2717,Z6358,Z2717,Z2717⟩⟩,⟨⟨Z302,Z3829,Z7309,Z302⟩,⟨Z1175,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2047,(R (R Z5607 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u117 Z2847 117),(R Z6675 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4044 u78 78),(R Z7484 u46 46),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R Z4935 u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2246,Z5732,Z2246,Z2246⟩,⟨(R u121 Z3026 121),(R (R Z6828 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4394,(R (R Z7786 u64 64) u128 128),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),(R Z5053 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z6997 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3680,Z7181,(R u68 Z160 68)⟩,⟨Z1092,Z4694,Z1092,Z1092⟩,⟨Z1961,(R (R Z5376 u90 90) u106 106),Z1961,Z1961⟩,⟨(R u117 Z2742 117),Z6442,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R (R Z7376 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z4849 u78 78) u106 106),Z1224,Z1224⟩,⟨Z2070,(R (R Z5633 u32 32) u96 96),Z2070,Z2070⟩,⟨(R Z2907 u128 128),Z6733,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4112 u79 79),(R (R Z7566 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1471,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1471,Z1471⟩,⟨(R Z2290 u106 106),(R Z5780 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,(R Z6879 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z879,(R (R Z4442 u32 32) u96 96),(R (R Z7817 u64 64) u128 128),Z879⟩,⟨(R Z1764 u106 106),(R (R Z5125 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z6138,Z2608,Z2608⟩,⟨Z3425,Z7037,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7072,(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R (R Z4468 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R (R Z5245 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6234,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R Z7244 u46 46),(R u65 Z202 65)⟩,⟨Z1123,(R (R Z4748 u78 78) u79 79),Z1123,Z1123⟩,⟨(R Z2001 u47 47),(R (R Z5520 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2782 117),Z6546,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3976 u78 78) u79 79),Z7428,(R u65 Z415 65)⟩,⟨Z1296,(R Z4875 u78 78),Z1296,Z1296⟩,⟨(R Z2157 u46 46),Z5654,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2937 121),Z6769,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,Z4226,(R Z7663 u46 46),Z663⟩,⟨Z1508,(R Z5009 u79 79),Z1508,Z1508⟩,⟨(R u111 Z2432 111),Z5862,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3203,Z6923,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7114 u46 46),Z35⟩,⟨(R u68 Z1004 68),Z4536,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5283,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,Z6306,Z2701,Z2701⟩⟩,⟨⟨Z254,Z3787,(R (R Z7292 u64 64) u128 128),Z254⟩,⟨Z1160,(R (R Z4796 u78 78) u90 90),Z1160,Z1160⟩,⟨(R u111 Z2023 111),(R (R Z5593 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2819 53),Z6630,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R (R Z4010 u78 78) u106 106),Z7463,Z464⟩,⟨(R u91 Z1377 91),(R Z4902 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2222 111),Z5693,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2956 57),Z6791,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z719,(R Z4288 u90 90),(R Z7750 u46 46),Z719⟩,⟨Z1568,(R Z5037 u79 79),Z1568,Z1568⟩,⟨(R u111 Z2485 111),Z6006,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3317,Z6957,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R Z7159 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4604,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1925,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2723 53),Z6374,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3835,(R Z7339 u46 46),(R Z328 u79 79)⟩,⟨Z1181,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1181,Z1181⟩,⟨Z2055,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2055,Z2055⟩,⟨Z2878,(R Z6694 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4070 u32 32) u79 79) u96 96),Z7506,(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4946 u79 79) u90 90),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2255,Z5746,Z2255,Z2255⟩,⟨(R u121 Z3036 121),Z6848,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4421 u32 32) u96 96),Z7797,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1712,Z5069,Z1712,Z1712⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3376,(R (R Z7008 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,Z7190,(R u68 Z164 68)⟩,⟨Z1101,Z4716,Z1101,Z1101⟩,⟨Z1966,(R (R Z5381 u90 90) u106 106),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6466,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R (R Z7387 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R Z4855 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2076,(R (R Z5637 u32 32) u96 96),Z2076,Z2076⟩,⟨(R Z2911 u128 128),Z6737,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4126 u90 90),(R (R Z7587 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1476,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1476,Z1476⟩,⟨(R Z2294 u106 106),(R Z5787 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3099 u128 128),Z6885,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z888,(R (R Z4447 u32 32) u96 96),(R (R Z7832 u64 64) u128 128),Z888⟩,⟨Z1788,Z5147,Z1788,Z1788⟩,⟨Z2613,Z6149,Z2613,Z2613⟩,⟨Z3441,Z7048,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7077,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z4480,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5261,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6250,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3759,(R (R Z7256 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1127,(R Z4756 u78 78),Z1127,Z1127⟩,⟨(R u111 Z2005 111),Z5535,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2786 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3986 u78 78) u90 90),Z7439,(R u65 Z424 65)⟩,⟨Z1305,(R Z4890 u78 78),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R Z5663 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),(R Z6775 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4258 u90 90),(R (R Z7677 u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1518,(R (R Z5014 u79 79) u106 106),Z1518,Z1518⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5958,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6928 u46 46),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7128,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4552,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1877 53),Z5296,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2706,Z6322,Z2706,Z2706⟩⟩,⟨⟨(R Z275 u78 78),Z3801,Z7298,(R Z275 u78 78)⟩,⟨Z1164,(R Z4817 u78 78),Z1164,Z1164⟩,⟨Z2032,(R (R Z5597 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4024 u78 78),Z7469,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1384 91),(R Z4917 u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2233 111),Z5699,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z2998 u90 90) u106 106),Z6798,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z758,(R Z4296 u90 90),(R (R Z7762 u64 64) u128 128),Z758⟩,⟨(R u91 Z1592 91),(R Z5042 u79 79),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2493,(R (R Z6026 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3333,(R (R Z6970 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,(R Z7168 u46 46),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z4652,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1946 u46 46),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),(R Z6386 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3841,Z7356,(R Z333 u79 79)⟩,⟨Z1195,(R (R Z4839 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2060,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2060,Z2060⟩,⟨Z2891,Z6716,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z560 4),(R Z4080 u79 79),(R Z7518 u46 46),(R u4 Z560 4)⟩,⟨(R u91 Z1429 91),(R Z4967 u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2267,(R Z5756 u106 106),Z2267,Z2267⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6859 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4426 u32 32) u96 96),Z7803,(R u1 Z814 1)⟩,⟨Z1734,(R (R Z5115 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2585,Z6106,Z2585,Z2585⟩,⟨Z3385,(R Z7018 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,Z7194,(R u68 Z168 68)⟩,⟨Z1107,(R (R Z4734 u78 78) u79 79),Z1107,Z1107⟩,⟨Z1971,(R Z5416 u90 90),Z1971,Z1971⟩,⟨(R u53 Z2754 53),Z6486,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R (R Z7397 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z4861 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,(R (R Z5642 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2918 57),Z6742,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z602,Z4142,(R (R Z7604 u64 64) u128 128),Z602⟩,⟨Z1484,(R Z4991 u79 79),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5806,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3103 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z913,(R (R Z4452 u32 32) u96 96),(R (R Z7842 u64 64) u128 128),Z913⟩,⟨Z1802,(R Z5204 u90 90),Z1802,Z1802⟩,⟨Z2639,(R (R Z6166 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,Z7063,(R u1 Z8 1)⟩,⟨Z924,(R (R Z4458 u32 32) u96 96),Z924,Z924⟩,⟨Z1815,(R (R Z5236 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2658,Z6194,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3715,(R (R Z7201 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z4740 u78 78) u79 79),Z1115,Z1115⟩,⟨Z1976,(R (R Z5512 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u53 Z2759 53),Z6510,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R (R Z7410 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4866 u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5647 u32 32) u96 96),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2927 57),Z6748,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4178,(R (R Z7632 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),(R Z4998 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2377 109),Z5838,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,Z6908,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7084,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4500,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5270 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6274,Z2681,Z2681⟩⟩,⟨⟨Z225,Z3775,(R (R Z7271 u64 64) u128 128),Z225⟩,⟨Z1134,(R Z4781 u78 78),Z1134,Z1134⟩,⟨(R u111 Z2011 111),Z5574,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2806,Z6578,Z2806,Z2806⟩⟩,⟨⟨Z436,(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7452 u64 64) u128 128),Z436⟩,⟨(R u91 Z1368 91),(R Z4895 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2210 u47 47),(R Z5671 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2949 57),Z6781,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,(R Z4268 u90 90),(R (R Z7696 u64 64) u128 128),Z707⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5020 u79 79) u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5978,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z6938,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7141 u46 46),Z88⟩,⟨(R u53 Z1027 53),(R Z4570 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z5336 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,(R (R Z6346 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z281,Z3826,(R Z7303 u46 46),Z281⟩,⟨Z1172,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2039,(R (R Z5604 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u117 Z2844 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4038 u78 78),(R (R Z7478 u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R u91 Z1389 91),(R Z4926 u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2243,(R Z5713 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z6821,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z773,(R (R Z4370 u32 32) u96 96),(R Z7778 u46 46),Z773⟩,⟨(R u1 Z1663 1),(R Z5047 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R (R Z6981 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,Z7178,(R u4 Z157 4)⟩,⟨Z1087,Z4674,Z1087,Z1087⟩,⟨Z1954,(R Z5366 u90 90),Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z6425,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R (R Z7369 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1212,(R Z4846 u78 78),Z1212,Z1212⟩,⟨Z2066,(R (R Z5623 u32 32) u96 96),Z2066,Z2066⟩,⟨Z2901,(R Z6727 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z574 68),(R Z4104 u79 79),(R Z7553 u46 46),(R u68 Z574 68)⟩,⟨Z1450,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1450,Z1450⟩,⟨Z2285,(R Z5775 u106 106),Z2285,Z2285⟩,⟨(R Z3075 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7811 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1761,(R (R Z5121 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2602,Z6130,Z2602,Z2602⟩,⟨Z3418,(R (R Z7030 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7069,(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z4465 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1822 4),(R (R Z5242 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,(R Z6218 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R Z7223 u46 46),(R u1 Z180 1)⟩,⟨Z1119,(R (R Z4745 u78 78) u79 79),Z1119,Z1119⟩,⟨Z1996,(R (R Z5517 u32 32) u96 96),Z1996,Z1996⟩,⟨(R u53 Z2763 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3922 u32 32) u96 96),Z7423,(R u1 Z392 1)⟩,⟨Z1290,(R Z4872 u78 78),Z1290,Z1290⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5651 u32 32) u96 96),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2933 121),Z6764,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z657,(R (R Z4202 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),Z657⟩,⟨Z1505,(R (R Z5002 u79 79) u106 106),Z1505,Z1505⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5848,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R (R Z7094 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4530,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5276 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,Z6294,Z2694,Z2694⟩⟩,⟨⟨Z249,Z3782,(R (R Z7282 u64 64) u128 128),Z249⟩,⟨Z1155,(R (R Z4790 u78 78) u90 90),Z1155,Z1155⟩,⟨(R u111 Z2018 111),(R (R Z5589 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2810 53),Z6610,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z459,(R Z4006 u78 78),(R Z7457 u46 46),Z459⟩,⟨(R u91 Z1373 91),(R Z4899 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,Z5679,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6787,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z713,(R (R Z4275 u90 90) u106 106),(R (R Z7732 u64 64) u128 128),Z713⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5027 u79 79),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2481 111),Z5994,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R u111 Z3254 111),(R (R Z6945 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4582 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2718,Z6362,Z2718,Z2718⟩⟩,⟨⟨Z303,Z3830,(R (R Z7319 u64 64) u128 128),Z303⟩,⟨Z1177,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1177,Z1177⟩,⟨Z2050,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2050,Z2050⟩,⟨(R u117 Z2848 117),Z6682,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4058 u79 79) u90 90),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u91 Z1393 91),(R (R Z4938 u79 79) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2248,Z5734,Z2248,Z2248⟩,⟨(R u121 Z3027 121),(R (R Z6838 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4396,(R (R Z7790 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5054 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R (R Z7000 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,Z7182,(R u68 Z161 68)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨Z1963,(R (R Z5378 u90 90) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R Z7379 u46 46),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),(R Z4850 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2071,(R (R Z5634 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2908,Z6734,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z583 68),(R Z4114 u79 79),(R Z7574 u46 46),(R u68 Z583 68)⟩,⟨Z1472,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1472,Z1472⟩,⟨(R Z2291 u106 106),(R Z5781 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z882,(R (R Z4444 u32 32) u96 96),(R (R Z7822 u64 64) u128 128),Z882⟩,⟨Z1765,(R (R Z5126 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2609,Z6142,Z2609,Z2609⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7073,(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z4472,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R (R Z5246 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6238,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R (R Z7247 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1124,(R (R Z4749 u78 78) u79 79),Z1124,Z1124⟩,⟨(R Z2002 u47 47),Z5521,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2783 117),Z6550,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3978 u78 78),Z7429,(R u65 Z418 65)⟩,⟨Z1299,(R Z4883 u78 78),Z1299,Z1299⟩,⟨(R Z2158 u46 46),Z5657,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2938 121),Z6770,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,Z4228,(R (R Z7666 u64 64) u128 128),Z664⟩,⟨Z1509,(R Z5010 u79 79),Z1509,Z1509⟩,⟨(R u111 Z2433 111),Z5867,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3204,Z6924,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4542,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,Z5292,Z1865,Z1865⟩,⟨Z2703,Z6310,Z2703,Z2703⟩⟩,⟨⟨Z257,Z3789,Z7294,Z257⟩,⟨Z1161,(R (R Z4798 u78 78) u90 90),Z1161,Z1161⟩,⟨Z2026,(R (R Z5594 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z6634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z466,(R (R Z4011 u78 78) u106 106),(R Z7464 u46 46),Z466⟩,⟨(R u91 Z1378 91),(R Z4903 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2224,Z5694,Z2224,Z2224⟩,⟨(R u121 Z2973 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z722,(R Z4290 u90 90),(R (R Z7753 u64 64) u128 128),Z722⟩,⟨Z1569,(R Z5038 u79 79),Z1569,Z1569⟩,⟨(R u111 Z2487 111),Z6010,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3319,(R (R Z6958 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R (R Z7162 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4614,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2724 53),Z6377,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3837,(R (R Z7342 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1182,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1182,Z1182⟩,⟨Z2056,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7508 u46 46),(R u4 Z554 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z4950 u79 79) u90 90),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2256,Z5751,Z2256,Z2256⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6852 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4422 u32 32) u96 96),Z7798,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1723,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1723,Z1723⟩,⟨Z2581,(R Z6086 u46 46),Z2581,Z2581⟩,⟨Z3380,Z7011,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,Z7191,(R u68 Z165 68)⟩,⟨Z1103,Z4722,Z1103,Z1103⟩,⟨Z1967,(R Z5404 u90 90),Z1967,Z1967⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R (R Z7391 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z4857 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2077,(R (R Z5638 u32 32) u96 96),Z2077,Z2077⟩,⟨(R u57 Z2914 57),Z6738,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4128 u90 90),(R Z7593 u46 46),(R u68 Z590 68)⟩,⟨Z1478,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1478,Z1478⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5788 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3100 u128 128),Z6886,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z890,(R (R Z4448 u32 32) u96 96),Z7835,Z890⟩,⟨Z1789,Z5176,Z1789,Z1789⟩,⟨Z2623,Z6150,Z2623,Z2623⟩,⟨Z3445,(R (R Z7052 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7078 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z4488,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z6254,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3760,Z7259,(R u65 Z213 65)⟩,⟨Z1128,(R Z4761 u78 78),Z1128,Z1128⟩,⟨Z2007,Z5539,Z2007,Z2007⟩,⟨(R u117 Z2787 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3988 u78 78) u90 90),(R (R Z7443 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1310,(R Z4891 u78 78),Z1310,Z1310⟩,⟨(R Z2162 u46 46),(R Z5665 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6777,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7678 u46 46),(R Z676 u46 46)⟩,⟨Z1519,(R (R Z5015 u79 79) u106 106),Z1519,Z1519⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5962,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7131,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4556 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),Z5301,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2707,Z6326,Z2707,Z2707⟩⟩,⟨⟨(R Z276 u78 78),Z3803,Z7299,(R Z276 u78 78)⟩,⟨Z1165,(R Z4820 u78 78),Z1165,Z1165⟩,⟨Z2033,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z6654,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4026 u78 78),(R Z7470 u46 46),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1385 91),(R Z4918 u79 79),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2234 111),Z5700,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z2999,(R (R Z6805 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z762,(R Z4298 u90 90),(R (R (R Z7765 u46 46) u64 64) u128 128),Z762⟩,⟨Z1594,(R Z5043 u79 79),Z1594,Z1594⟩,⟨Z2495,Z6029,Z2495,Z2495⟩,⟨Z3337,Z6972,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z4656,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),(R Z5358 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),Z6394,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3854,(R (R Z7361 u64 64) u128 128),Z334⟩,⟨(R Z1203 u32 32),(R Z4840 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2061,(R (R Z5618 u32 32) u96 96),Z2061,Z2061⟩,⟨Z2892,Z6717,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4084 u79 79) u106 106),(R (R Z7521 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1430 91),(R Z4968 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2268,(R Z5757 u106 106),Z2268,Z2268⟩,⟨Z3052,(R (R Z6862 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4427 u32 32) u96 96),(R Z7804 u46 46),(R u1 Z819 1)⟩,⟨Z1736,(R (R Z5116 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2598,Z6110,Z2598,Z2598⟩,⟨Z3386,(R (R Z7021 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,Z7195,(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z4735 u78 78) u79 79) u90 90),Z1108,Z1108⟩,⟨Z1972,(R Z5417 u90 90),Z1972,Z1972⟩,⟨(R u53 Z2755 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7399,(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),(R (R Z4862 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2081,(R (R Z5643 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2920 57),Z6743,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4162,(R (R Z7617 u64 64) u128 128),(R Z621 u45 45)⟩,⟨Z1485,(R (R Z4992 u79 79) u106 106),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5809,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3104 u128 128),Z6901,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4453 u32 32) u96 96),(R Z7844 u46 46),(R Z914 u90 90)⟩,⟨Z1805,(R (R Z5222 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2644,Z6170,Z2644,Z2644⟩,⟨Z3462,Z7058,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R Z7064 u46 46),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R (R Z4461 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1816,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨Z2659,Z6206,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3716,(R (R Z7214 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1116,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1116,Z1116⟩,⟨Z1977,(R (R Z5514 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6514,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,Z3886,Z7412,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4867 u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),(R (R Z5648 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6749,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z653,Z4182,(R Z7639 u46 46),Z653⟩,⟨(R Z1498 u125 125),(R Z4999 u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2382 109),Z5839,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6909,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7086,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4502,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5271 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,(R Z6278 u46 46),Z2683,Z2683⟩⟩,⟨⟨Z228,Z3776,(R Z7274 u46 46),Z228⟩,⟨Z1135,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1135,Z1135⟩,⟨(R u111 Z2012 111),Z5582,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7453,Z440⟩,⟨(R u91 Z1369 91),(R Z4896 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2212 u47 47),Z5675,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),Z6783,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,(R Z4270 u90 90),(R (R Z7722 u64 64) u128 128),Z708⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5022 u79 79),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5982,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6940,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7143,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4572 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,Z6350,Z2715,Z2715⟩⟩,⟨⟨Z291,Z3827,Z7305,Z291⟩,⟨Z1173,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1173,Z1173⟩,⟨Z2044,(R (R Z5605 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u117 Z2845 117),(R Z6673 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4039 u78 78),(R Z7479 u46 46),(R Z518 u27 27)⟩,⟨(R u91 Z1390 91),(R Z4932 u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2244,(R Z5716 u106 106),Z2244,Z2244⟩,⟨(R u57 Z3011 57),Z6823,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4374,(R (R Z7781 u64 64) u128 128),(R Z779 u32 32)⟩,⟨(R u65 Z1689 65),(R Z5048 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6046,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z6988 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,Z7179,(R u4 Z158 4)⟩,⟨Z1088,Z4682,Z1088,Z1088⟩,⟨Z1955,(R Z5369 u90 90),Z1955,Z1955⟩,⟨(R u117 Z2740 117),Z6426,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3862,Z7371,(R u4 Z345 4)⟩,⟨Z1218,(R Z4847 u78 78),Z1218,Z1218⟩,⟨Z2067,(R (R Z5624 u32 32) u96 96),Z2067,Z2067⟩,⟨Z2904,(R (R Z6730 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z577 68),(R Z4108 u79 79),(R Z7562 u46 46),(R u68 Z577 68)⟩,⟨Z1469,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1469,Z1469⟩,⟨Z2287,(R Z5776 u106 106),Z2287,Z2287⟩,⟨Z3086,(R Z6874 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z859,(R (R Z4433 u32 32) u96 96),(R Z7813 u46 46),Z859⟩,⟨(R Z1762 u106 106),(R (R Z5122 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,Z6133,Z2606,Z2606⟩,⟨Z3422,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7070,(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R (R Z4466 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R (R Z5243 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6226,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R Z7234 u46 46),(R u1 Z186 1)⟩,⟨Z1120,(R (R Z4746 u78 78) u79 79),Z1120,Z1120⟩,⟨(R Z1998 u47 47),(R (R Z5518 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2780 117),Z6538,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3923 u32 32) u96 96),Z7426,(R u1 Z395 1)⟩,⟨Z1291,(R Z4873 u78 78),Z1291,Z1291⟩,⟨Z2138,(R (R Z5652 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2934 121),Z6766,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z658,Z4212,(R Z7656 u46 46),Z658⟩,⟨Z1506,(R Z5005 u79 79),Z1506,Z1506⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5855,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R Z3183 u46 46),Z6917,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7103 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4532,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5280,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,Z6298,Z2697,Z2697⟩⟩,⟨⟨Z250,Z3784,(R (R Z7286 u64 64) u128 128),Z250⟩,⟨Z1157,(R (R Z4793 u78 78) u90 90),Z1157,Z1157⟩,⟨(R u111 Z2020 111),(R (R Z5591 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2817 53),(R Z6614 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,(R Z4008 u78 78),Z7459,Z461⟩,⟨(R u91 Z1374 91),(R Z4900 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2220 111),Z5687,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2954 57),Z6788,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z716,(R (R Z4276 u90 90) u106 106),(R (R Z7740 u64 64) u128 128),Z716⟩,⟨Z1553,(R Z5028 u79 79),Z1553,Z1553⟩,⟨(R u111 Z2482 111),Z5998,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u111 Z3257 111),Z6946,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7154 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4584 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2721 53),Z6366,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3831,(R Z7328 u46 46),Z304⟩,⟨Z1178,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1178,Z1178⟩,⟨Z2052,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2052,Z2052⟩,⟨Z2857,(R (R Z6685 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z546,(R (R Z4060 u79 79) u90 90),(R (R Z7488 u64 64) u128 128),Z546⟩,⟨Z1394,(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96),Z1394,Z1394⟩,⟨Z2253,Z5736,Z2253,Z2253⟩,⟨(R u121 Z3028 121),(R Z6844 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4398,(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5055 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6077,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7004,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R Z7184 u46 46),(R u68 Z162 68)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨Z1964,(R (R Z5379 u90 90) u106 106),Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6450,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R (R Z7382 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1230 u96 96),(R Z4852 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2072,(R (R Z5635 u32 32) u96 96),Z2072,Z2072⟩,⟨(R Z2909 u128 128),Z6735,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4116 u79 79),(R (R Z7577 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1474,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1474,Z1474⟩,⟨(R Z2292 u106 106),(R Z5782 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,(R (R Z6883 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z885,(R (R Z4445 u32 32) u96 96),(R (R Z7826 u64 64) u128 128),Z885⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨Z2610,Z6145,Z2610,Z2610⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7074,(R u65 Z21 65)⟩,⟨Z966,(R Z4474 u106 106),Z966,Z966⟩,⟨(R u4 Z1833 4),Z5247,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,Z6242,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3756,Z7248,(R u65 Z207 65)⟩,⟨Z1125,(R (R Z4750 u78 78) u79 79),Z1125,Z1125⟩,⟨(R Z2003 u47 47),Z5525,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2784 117),(R Z6554 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R Z7430 u46 46),(R u65 Z421 65)⟩,⟨Z1300,(R Z4885 u78 78),Z1300,Z1300⟩,⟨(R Z2159 u46 46),Z5661,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),Z6773,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,Z4242,(R (R Z7672 u64 64) u128 128),Z666⟩,⟨Z1510,(R Z5011 u79 79),Z1510,Z1510⟩,⟨(R u111 Z2435 111),Z5872,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6926,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,Z7123,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4546,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨Z2704,Z6314,Z2704,Z2704⟩⟩,⟨⟨Z264,Z3791,Z7295,Z264⟩,⟨Z1162,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨Z2030,(R (R Z5595 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R Z6638 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4012 u78 78) u106 106),(R (R Z7467 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1379 91),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2228 111),Z5695,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2974 121),Z6794,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4291 u90 90),(R (R Z7758 u64 64) u128 128),(R Z728 u47 47)⟩,⟨Z1573,(R Z5040 u79 79),Z1573,Z1573⟩,⟨(R u111 Z2489 111),(R Z6014 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3327,Z6965,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R Z7163 u46 46),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4616,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z6378,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3839,(R (R Z7352 u64 64) u128 128),Z330⟩,⟨Z1186,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1186,Z1186⟩,⟨Z2058,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2058,Z2058⟩,⟨(R Z2881 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R (R Z7511 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),(R (R Z4951 u79 79) u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2264,Z5752,Z2264,Z2264⟩,⟨(R u121 Z3039 121),Z6854,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4424 u32 32) u96 96),(R Z7799 u46 46),(R (R Z809 u79 79) u96 96)⟩,⟨Z1724,(R Z5084 u90 90),Z1724,Z1724⟩,⟨Z2582,Z6094,Z2582,Z2582⟩,⟨Z3382,(R Z7012 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,Z7192,(R u68 Z166 68)⟩,⟨Z1104,Z4724,Z1104,Z1104⟩,⟨Z1968,(R Z5412 u90 90),Z1968,Z1968⟩,⟨(R (R u117 Z2752 117) u125 125),Z6474,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R Z7393 u46 46),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z4858 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2078,(R (R Z5639 u32 32) u96 96),Z2078,Z2078⟩,⟨(R u57 Z2916 57),Z6739,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4137 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1479,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5798,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3101 u128 128),Z6892,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z897,(R (R Z4449 u32 32) u96 96),(R (R Z7836 u64 64) u128 128),Z897⟩,⟨Z1790,Z5192,Z1790,Z1790⟩,⟨Z2634,(R Z6154 u46 46),Z2634,Z2634⟩,⟨Z3452,Z7053,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7080,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4490,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5263,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6258,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3761,(R (R Z7264 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1129,(R Z4764 u78 78),Z1129,Z1129⟩,⟨(R u111 Z2008 111),Z5541,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2788 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u78 78),Z7444,(R u65 Z428 65)⟩,⟨Z1311,(R Z4892 u78 78),Z1311,Z1311⟩,⟨Z2189,(R Z5666 u106 106),Z2189,Z2189⟩,⟨Z2946,(R (R Z6778 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4262 u32 32) u90 90) u96 96),(R (R Z7681 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1520,(R (R Z5017 u79 79) u106 106),Z1520,Z1520⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5966,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R Z3209 u125 125),Z6932,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R Z7133 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4562 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z5305,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2709,Z6330,Z2709,Z2709⟩⟩,⟨⟨Z277,Z3806,Z7300,Z277⟩,⟨Z1166,(R Z4822 u78 78),Z1166,Z1166⟩,⟨Z2035,(R (R Z5599 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u117 Z2835 117),(R Z6657 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z493,(R Z4028 u78 78),(R (R Z7473 u64 64) u128 128),Z493⟩,⟨(R u91 Z1386 91),(R Z4919 u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,Z5701,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R Z6814 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z765,(R Z4300 u90 90),(R (R Z7768 u64 64) u128 128),Z765⟩,⟨(R u91 Z1597 91),(R Z5044 u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2498,Z6030,Z2498,Z2498⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R (R Z7172 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1070,Z4658,Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R Z5359 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,Z7364,(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R Z4842 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2062,(R (R Z5620 u32 32) u96 96),Z2062,Z2062⟩,⟨Z2895,Z6719,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z563 4),(R Z4096 u79 79),(R (R Z7530 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4973 u79 79),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2274,(R Z5760 u106 106),Z2274,Z2274⟩,⟨Z3072,(R Z6865 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4428 u32 32) u96 96),Z7806,(R u65 Z840 65)⟩,⟨Z1741,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1741,Z1741⟩,⟨Z2599,Z6114,Z2599,Z2599⟩,⟨Z3413,(R Z7023 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,Z7196,(R u68 Z170 68)⟩,⟨Z1110,(R (R Z4737 u78 78) u79 79),Z1110,Z1110⟩,⟨Z1973,(R (R Z5509 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z6494,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,Z7400,(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),(R (R Z4863 u78 78) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2082,(R (R Z5644 u32 32) u96 96),Z2082,Z2082⟩,⟨(R u57 Z2921 57),(R Z6744 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z624 u45 45),Z4164,(R (R Z7622 u64 64) u128 128),(R Z624 u45 45)⟩,⟨Z1487,(R Z4993 u79 79),Z1487,Z1487⟩,⟨(R u109 Z2339 109),Z5811,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6902,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4454 u32 32) u96 96),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z915 u90 90)⟩,⟨Z1808,Z5233,Z1808,Z1808⟩,⟨Z2645,Z6174,Z2645,Z2645⟩,⟨Z3465,Z7059,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7066,(R u1 Z12 1)⟩,⟨Z940,(R (R Z4462 u32 32) u96 96),Z940,Z940⟩,⟨Z1817,(R (R Z5238 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2660,Z6210,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3718,Z7216,Z175⟩,⟨Z1117,(R (R Z4742 u78 78) u79 79),Z1117,Z1117⟩,⟨Z1984,(R (R Z5515 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R Z6518 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z3894 u78 78),Z7418,Z387⟩,⟨(R u121 Z1279 121),(R Z4870 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R (R Z5649 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z6760 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z654,(R Z4192 u90 90),(R (R Z7642 u64 64) u128 128),Z654⟩,⟨(R Z1499 u125 125),(R Z5000 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2388,Z5841,Z2388,Z2388⟩,⟨(R Z3180 u64 64),Z6910,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7087,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4516 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5272 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,Z6286,Z2692,Z2692⟩⟩,⟨⟨Z243,Z3778,(R (R Z7277 u64 64) u128 128),Z243⟩,⟨Z1137,(R (R Z4787 u78 78) u90 90),Z1137,Z1137⟩,⟨Z2013,(R (R Z5587 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u53 Z2808 53),Z6602,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z450,(R Z4002 u78 78),Z7455,Z450⟩,⟨(R u91 Z1370 91),(R Z4897 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2215 u47 47),Z5676,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),Z6784,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z710,(R Z4272 u90 90),(R Z7728 u46 46),Z710⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5025 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5986,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6941,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R (R Z7144 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4578 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2716,Z6354,Z2716,Z2716⟩⟩,⟨⟨Z301,Z3828,(R (R Z7306 u64 64) u128 128),Z301⟩,⟨Z1174,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1174,Z1174⟩,⟨Z2046,(R (R Z5606 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u117 Z2846 117),(R Z6674 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4042 u78 78),(R (R Z7482 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R u91 Z1391 91),(R Z4933 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,Z5724,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z6825 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z780,(R Z4382 u106 106),(R Z7783 u46 46),Z780⟩,⟨(R u65 Z1692 65),(R Z5052 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6054,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R Z6991 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3677,Z7180,(R u68 Z159 68)⟩,⟨Z1090,Z4686,Z1090,Z1090⟩,⟨Z1959,(R Z5372 u90 90),Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z6434 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R Z7373 u46 46),(R u4 Z346 4)⟩,⟨Z1221,(R Z4848 u78 78),Z1221,Z1221⟩,⟨Z2068,(R (R Z5632 u32 32) u96 96),Z2068,Z2068⟩,⟨(R Z2906 u128 128),Z6732,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4110 u79 79),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1470,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1470,Z1470⟩,⟨(R Z2289 u106 106),(R Z5779 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3087,(R (R Z6877 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z864,(R (R Z4441 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u128 128),Z864⟩,⟨(R Z1763 u106 106),(R (R Z5123 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z6134,Z2607,Z2607⟩,⟨Z3424,(R (R Z7036 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,Z7071,(R u1 Z17 1)⟩,⟨Z956,(R (R Z4467 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1827 4),(R (R Z5244 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z6230 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z187 1),Z3726,(R (R Z7237 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1122,(R (R Z4747 u78 78) u79 79),Z1122,Z1122⟩,⟨Z2000,(R (R Z5519 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2781 117),Z6542,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3974 u78 78) u79 79),Z7427,(R u1 Z398 1)⟩,⟨Z1294,(R Z4874 u78 78),Z1294,Z1294⟩,⟨Z2151,(R Z5653 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z6768,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z660,(R Z4214 u106 106),(R (R Z7659 u64 64) u128 128),Z660⟩,⟨Z1507,(R Z5008 u79 79),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5856,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6920,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z7106 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4534,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z5282,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,Z6302,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3786,(R (R (R Z7289 u46 46) u64 64) u128 128),Z251⟩,⟨Z1158,(R (R Z4795 u78 78) u90 90),Z1158,Z1158⟩,⟨(R u111 Z2021 111),(R (R Z5592 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2818 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z462,(R (R Z4009 u78 78) u106 106),(R (R Z7460 u64 64) u128 128),Z462⟩,⟨(R u91 Z1375 91),(R Z4901 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2221 111),Z5689,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2955 57),(R Z6789 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,(R Z4286 u90 90),(R (R Z7747 u64 64) u128 128),Z717⟩,⟨Z1567,(R Z5036 u79 79),Z1567,Z1567⟩,⟨(R u111 Z2484 111),Z6002,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6952,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4598,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6370,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z323,Z3833,(R (R Z7331 u64 64) u128 128),Z323⟩,⟨Z1179,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1179,Z1179⟩,⟨Z2053,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2053,Z2053⟩,⟨Z2859,(R (R Z6686 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7504,(R u4 Z548 4)⟩,⟨Z1409,(R (R Z4940 u79 79) u90 90),Z1409,Z1409⟩,⟨Z2254,Z5742,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6847 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4414,(R (R Z7796 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1706,(R Z5056 u79 79),Z1706,Z1706⟩,⟨Z2560,Z6078,Z2560,Z2560⟩,⟨Z3375,(R Z7005 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R (R Z7187 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1100,Z4714,Z1100,Z1100⟩,⟨Z1965,(R (R Z5380 u90 90) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6462,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R Z7384 u46 46),(R u4 Z353 4)⟩,⟨Z1231,(R Z4854 u78 78),Z1231,Z1231⟩,⟨Z2073,(R (R Z5636 u32 32) u96 96),Z2073,Z2073⟩,⟨(R Z2910 u128 128),Z6736,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4120 u79 79),(R Z7584 u46 46),(R u68 Z587 68)⟩,⟨Z1475,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1475,Z1475⟩,⟨Z2293,(R Z5783 u106 106),Z2293,Z2293⟩,⟨Z3098,Z6884,Z3098,Z3098⟩⟩,⟨⟨Z887,(R (R Z4446 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u128 128),Z887⟩,⟨Z1787,Z5144,Z1787,Z1787⟩,⟨Z2611,Z6146,Z2611,Z2611⟩,⟨Z3430,Z7046,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7076,(R u65 Z22 65)⟩,⟨Z970,(R Z4476 u106 106),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5258 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6246,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3758,(R Z7253 u46 46),(R u65 Z208 65)⟩,⟨Z1126,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z2004,Z5531,Z2004,Z2004⟩,⟨(R u117 Z2785 117),Z6562,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u78 78),(R (R Z7433 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1302,(R Z4889 u78 78),Z1302,Z1302⟩,⟨Z2160,Z5662,Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z6774,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z669,Z4243,(R Z7674 u46 46),Z669⟩,⟨Z1517,(R (R Z5012 u79 79) u106 106),Z1517,Z1517⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5954,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6927,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4548,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5294,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z6318,Z2705,Z2705⟩⟩,⟨⟨Z270,Z3799,Z7297,Z270⟩,⟨Z1163,(R (R Z4816 u78 78) u106 106),Z1163,Z1163⟩,⟨Z2031,(R (R Z5596 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u53 Z2822 53),Z6646,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4022 u78 78),Z7468,(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1381 91),(R Z4909 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z6797,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4294 u90 90),(R Z7759 u46 46),(R Z729 u47 47)⟩,⟨(R u91 Z1590 91),(R Z5041 u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2491,Z6022,Z2491,Z2491⟩,⟨Z3331,(R Z6967 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,(R (R Z7166 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z4650,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),Z6382,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3840,Z7353,(R Z332 u79 79)⟩,⟨Z1189,(R Z4838 u78 78),Z1189,Z1189⟩,⟨Z2059,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2059,Z2059⟩,⟨(R Z2883 u64 64),Z6715,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4076 u79 79),Z7512,(R u4 Z557 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2266,(R Z5755 u106 106),Z2266,Z2266⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4425 u32 32) u96 96),(R (R Z7802 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨Z1729,(R (R Z5102 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2583,(R (R Z6098 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3384,(R (R Z7015 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,Z7193,(R u68 Z167 68)⟩,⟨Z1105,Z4727,Z1105,Z1105⟩,⟨Z1970,(R Z5413 u90 90),Z1970,Z1970⟩,⟨Z2753,(R Z6478 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1235,(R (R Z4859 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2079,(R (R Z5640 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u57 Z2917 57),Z6740,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,(R (R Z4138 u32 32) u96 96),(R Z7601 u46 46),Z599⟩,⟨Z1481,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5802,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3102,(R Z6897 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4450 u32 32) u96 96),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z911 u90 90)⟩,⟨Z1796,(R Z5197 u90 90),Z1796,Z1796⟩,⟨Z2635,Z6162,Z2635,Z2635⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R (R Z7081 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4494,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z5266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6266,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),Z3762,Z7266,(R u65 Z218 65)⟩,⟨Z1130,(R Z4767 u78 78),Z1130,Z1130⟩,⟨Z2009,(R Z5544 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2789 117),Z6574,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7447,(R u65 Z430 65)⟩,⟨Z1313,(R Z4893 u78 78),Z1313,Z1313⟩,⟨Z2191,(R Z5668 u106 106),Z2191,Z2191⟩,⟨(R u57 Z2947 57),Z6779,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1535,(R (R Z5018 u79 79) u106 106),Z1535,Z1535⟩,⟨Z2454,Z5970,Z2454,Z2454⟩,⟨Z3211,Z6934,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4564 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5311,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R Z6334 u46 46),Z2710,Z2710⟩⟩,⟨⟨(R Z279 u78 78),Z3808,Z7301,(R Z279 u78 78)⟩,⟨Z1167,(R Z4823 u78 78),Z1167,Z1167⟩,⟨Z2036,(R (R Z5601 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u117 Z2836 117),(R Z6658 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4032 u78 78),Z7474,(R Z514 u27 27)⟩,⟨(R u91 Z1387 91),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,Z5706,Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R (R Z6817 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z767,(R Z4302 u90 90),(R Z7772 u46 46),Z767⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5045 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2506 u128 128),Z6034,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3351,Z6977,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,Z7173,(R u4 Z154 4)⟩,⟨Z1076,Z4660,Z1076,Z1076⟩,⟨(R Z1950 u46 46),(R Z5362 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2736 53),Z6402,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,Z7365,(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R Z4843 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2064,(R (R Z5621 u32 32) u96 96),Z2064,Z2064⟩,⟨Z2897,Z6721,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z564 4),(R Z4098 u79 79),(R Z7535 u46 46),(R u4 Z564 4)⟩,⟨Z1447,(R Z4977 u79 79),Z1447,Z1447⟩,⟨Z2276,(R Z5770 u106 106),Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R (R Z6868 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7807 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1744,(R (R Z5118 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2600,Z6122,Z2600,Z2600⟩,⟨Z3415,(R (R Z7026 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3712,Z7197,(R u68 Z171 68)⟩,⟨Z1113,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1113,Z1113⟩,⟨Z1974,(R (R Z5510 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2757 53),Z6506,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,Z7402,(R u68 Z377 68)⟩,⟨(R Z1256 u27 27),(R (R Z4864 u78 78) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2083,(R (R Z5645 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6746,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4166,(R (R Z7626 u64 64) u128 128),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),(R Z4995 u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5815,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6904,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4456 u32 32) u96 96),(R (R Z7848 u64 64) u128 128),(R Z916 u90 90)⟩,⟨Z1813,Z5234,Z1813,Z1813⟩,⟨Z2646,Z6178,Z2646,Z2646⟩,⟨Z3469,Z7060,Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34037 ok34037)
