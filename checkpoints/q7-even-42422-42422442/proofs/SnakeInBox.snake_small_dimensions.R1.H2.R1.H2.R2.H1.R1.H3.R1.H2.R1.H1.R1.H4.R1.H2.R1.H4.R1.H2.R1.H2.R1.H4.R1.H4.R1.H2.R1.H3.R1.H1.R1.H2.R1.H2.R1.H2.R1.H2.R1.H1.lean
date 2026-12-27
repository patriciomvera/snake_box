import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s23621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163071557696) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 936823494652952584) (lf 133603213631667) (lf 133603213631667)) (lf 132505178595529) (lf 132506789224625)) (node (node (lf 5301854223) (lf 8264898036627138740254) (lf 5301854223) (lf 5301854223)) (node (lf 35737953443865) (lf 1098979471933243412) (lf 35737953443865) (lf 35737953443865)) (lf 16711885001) (lf 2056315)) (node (node (lf 125355869642884) (lf 7600959383852160712768) (lf 125355869642884) (lf 125355869642884)) (node (lf 1144019871287689398) (lf 936839987327369254) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16443547845) (lf 3162411)) (node (node (lf 128654404575370) (lf 1004399485335765034) (lf 128654404575370) (lf 128654404575370)) (node (lf 128107668971721) (lf 936849882932019256) (lf 128107668971721) (lf 128107668971721)) (lf 13429734148748914294828) (lf 3359103))) (node (node (node (lf 1351813) (lf 131955086458956) (lf 1351813) (lf 1351813)) (node (lf 4094107685) (lf 8560027918612425900046) (lf 4094107685) (lf 4094107685)) (lf 64327135043605) (lf 66528306045013)) (node (node (lf 10671562903) (lf 109961766567966) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780440) (lf 7010510435711887654948) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 2056395) (lf 141304358953151)) (node (node (lf 26940786663433) (lf 9371954905720602493000) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 1153022671085568042) (lf 12953526449) (lf 12953526449)) (lf 15503777959) (lf 3522881)) (node (node (lf 130304007577771) (lf 140751649767472) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053955576194228362) (lf 1153055657374416952) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8523751535) (lf 92369580261406))) (node (node (node (lf 13356032135) (lf 2031736) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091763) (lf 936826793187835918) (lf 105015777091763) (lf 105015777091763)) (lf 1777875) (lf 16712130803)) (node (node (lf 12416393367) (lf 9150449844055423057960) (lf 12416393367) (lf 12416393367)) (node (lf 4362575931) (lf 801730897652367396) (lf 4362575931) (lf 4362575931)) (lf 1585320401457348688) (lf 141303956250817)) (node (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649892996) (lf 7010591507102250238000) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136905372803301) (lf 3318163)) (node (node (lf 4228259855) (lf 17181597756) (lf 4228259855) (lf 4228259855)) (node (lf 100948774286038799349235726) (lf 1071984262045827132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788341966) (lf 112161460944936))) (node (node (node (lf 900812294652502150) (lf 8265006119719660945432) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9076653869361651826838) (lf 801731996492808212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973385289) (lf 136905775554793)) (node (node (lf 12819095695) (lf 123157516910646) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 8560145024297365651492) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 3473689)) (node (node (lf 128105521225897) (lf 17181597716) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 1153035865627951152) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3309933)) (node (node (lf 4362477613) (lf 6272631650169745866760) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092016033906830) (lf 1153055660864077932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107217) (lf 109963377180726)))) (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (node (lf 133053390676114) (lf 140746615652360) (lf 133053390676114) (lf 133053390676114)) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 113259295359110) (lf 7084369466302363254814) (lf 113259295359110) (lf 113259295359110)) (node (lf 106115288719529) (lf 130849266171924) (lf 106115288719529) (lf 106115288719529)) (lf 1007709) (lf 17114816699)) (node (node (lf 100616656707719) (lf 9371846814931498893376) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 140748628918310) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3211569)) (node (node (lf 26941055131685) (lf 122606955495466) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 1098979471933276216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507057823949) (lf 3473791))) (node (node (node (lf 1006706695) (lf 131955220676686) (lf 1006706695) (lf 1006706695)) (node (lf 7852204069) (lf 8560036925811680657422) (lf 7852204069) (lf 7852204069)) (lf 1098997070630109380) (lf 1117027414004498644)) (node (node (lf 12282159251) (lf 8855392005370522796062) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 765702100633337892) (lf 1531963) (lf 1531963)) (lf 6241820749) (lf 140204310388927)) (node (node (lf 57727112241161) (lf 9371954907919625748556) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1044928579018129450) (lf 1613893) (lf 1613893)) (lf 66528037642281) (lf 3293509)) (node (node (lf 11879686309) (lf 116010825252920) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504266) (lf 1098982770468175932) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 110621361578709332567834702) (lf 105563719991326))) (node (node (node (lf 9740061028098481635332) (lf 6715371531134182948888) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015777091735) (lf 140747018305550) (lf 105015777091735) (lf 105015777091735)) (lf 1777815) (lf 17114783987)) (node (node (lf 14564139161) (lf 9150593959243499175976) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 7674674287159932289060) (lf 1564735) (lf 1564735)) (lf 17248821457) (lf 1157564758318907584)) (node (node (lf 97318121824393) (lf 116008006352910) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 855780690384879664) (lf 13893181639) (lf 13893181639)) (lf 136904835899561) (lf 3473761)) (node (node (lf 2886000655) (lf 1099008065611399276) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967755) (lf 140753326932028) (lf 131405666967755) (lf 131405666967755)) (lf 62129856946257) (lf 131952670539816))) (node (node (node (lf 1400971) (lf 8265042148516679974936) (lf 1400971) (lf 1400971)) (node (lf 3825655833) (lf 1062942977795899412) (lf 3825655833) (lf 3825655833)) (lf 8120967257) (lf 141303956283577)) (node (node (lf 1843359) (lf 7527136375461634375738) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 1153035864822644772) (lf 4228309023) (lf 4228309023)) (lf 7852630117) (lf 3408159)) (node (node (lf 8560118009301034123428) (lf 1004399484933111844) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 9003074054247129382960) (lf 114912455614661) (lf 114912455614661)) (lf 16846266603) (lf 3457393)) (node (node (lf 35737416605737) (lf 8707601867903835865096) (lf 35737416605737) (lf 35737416605737)) (lf 62127843434573) (lf 132507192074417) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 113263120072776) (lf 2483101701) (lf 2483101701)) (node (lf 3825623061) (lf 1153051256106614792) (lf 3825623061) (lf 3825623061)) (lf 1080987069898670284) (lf 16577896691)) (node (node (lf 12013723795) (lf 8264979101420431556638) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 140751447654420) (lf 136901614297257) (lf 136901614297257)) (lf 679963) (lf 2089087)) (node (node (lf 126455112851590) (lf 113262583201856) (lf 126455112851590) (lf 126455112851590)) (node (lf 1441187619047702584) (lf 792726996932493354) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040927463) (lf 3359035)) (node (node (lf 59926403964965) (lf 950363986791481392) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1153025970560024632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080994218402152652) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 1736788) (lf 9597689991) (lf 9597689991)) (node (lf 7852236821) (lf 7010555459613533536270) (lf 7852236821) (lf 7852236821)) (lf 729159) (lf 134706416615636)) (node (node (lf 1253401) (lf 9150666011339979096094) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 8707628904894762926116) (lf 138001528610995) (lf 138001528610995)) (lf 778271) (lf 9445881518900173848766)) (node (node (lf 31338833158153) (lf 131955220676686) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565911115702276) (lf 140748897353770) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 108807751456828358694338600) (lf 3391821)) (node (node (lf 1062946280693907620) (lf 140751649833016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480331) (lf 1062957271447273532) (lf 15906480331) (lf 15906480331)) (lf 132507192058063) (lf 123155906297886))) (node (node (node (lf 92919001325703) (lf 7379517368183718068248) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015642841255) (lf 792723697592205332) (lf 105015642841255) (lf 105015642841255)) (lf 1827015) (lf 16577781943)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 855774093315112996) (lf 69823350956091) (lf 69823350956091)) (lf 1594336947366314084) (lf 3547567)) (node (node (lf 128104447402121) (lf 116009482878996) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 1071953475719888944) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3195235)) (node (node (lf 7449436175) (lf 140753461993582) (lf 7449436175) (lf 7449436175)) (node (lf 131405666967695) (lf 1153049060707205182) (lf 131405666967695) (lf 131405666967695)) (lf 62129856716849) (lf 105564659515436))) (node (node (node (lf 13624500363) (lf 8265069170114444247064) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 1098975073886666772) (lf 66524816023607) (lf 66524816023607)) (lf 8120901657) (lf 141303956054201)) (node (node (lf 123158188507288) (lf 109963645616186) (lf 123158188507288) (lf 123158188507288)) (node (lf 106115691405495) (lf 1153051257985663012) (lf 106115691405495) (lf 106115691405495)) (lf 6778560549) (lf 3522847)) (node (node (lf 8560118009301034107016) (lf 116009483075620) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614601) (lf 9002839868166017318962) (lf 114912455614601) (lf 114912455614601)) (lf 16040943819) (lf 3408249)) (node (node (lf 132504104607913) (lf 765686707470549000) (lf 132504104607913) (lf 132504104607913)) (lf 53331750395977) (lf 141303419347177) (lf 109963645616186)))) (node (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (node (lf 7852236851) (lf 6125057700878335901710) (lf 7852236851) (lf 7852236851)) (lf 1745107) (lf 16846315699)) (node (node (lf 2080579607) (lf 8265006123018195828766) (lf 2080579607) (lf 2080579607)) (node (lf 136902151184537) (lf 140753461166100) (lf 136902151184537) (lf 136902151184537)) (lf 1827019) (lf 14093884494345342271550)) (node (node (lf 26940786663461) (lf 9371954901322555981888) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575609) (lf 9002803834970951778346) (lf 12953575609) (lf 12953575609)) (lf 16577847527) (lf 3375425)) (node (node (lf 59927477755949) (lf 1062965522348212272) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 9002947957855609290808) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 139653010145376) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 828740400788733966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 974919) (lf 8121147447)) (node (node (lf 10330573028832560988180) (lf 8264961092519480180776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451705688242) (lf 792723698397610020) (lf 137451705688242) (lf 137451705688242)) (lf 1826975) (lf 141304358969537)) (node (node (lf 57728186064937) (lf 131955623329876) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 8781713122063677227050) (lf 117111478853765) (lf 117111478853765)) (lf 132506789404841) (lf 3391829)) (node (node (lf 7449485355) (lf 129757338239036) (lf 7449485355) (lf 7449485355)) (node (lf 1062963875027697860) (lf 1062963868517138492) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9372026984762366017742) (lf 139648580960286))) (node (node (node (lf 110512261243017) (lf 9371765728147973521432) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642742935) (lf 1062939679260966932) (lf 105015642742935) (lf 105015642742935)) (lf 2023575) (lf 13872496543863466164280)) (node (node (lf 10551960982613777367054) (lf 9150449851752004452406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 1062939679261163556) (lf 4362592287) (lf 4362592287)) (lf 1925351) (lf 3326217)) (node (node (lf 101716168319113) (lf 116010422517780) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 1153025970023153712) (lf 57729259986953) (lf 57729259986953)) (lf 8855486620552901755048) (lf 3309929)) (node (node (lf 7449600015) (lf 6493893499862860808200) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125297862) (lf 8781713142954398154832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129454063665) (lf 131952938975276))) (node (node (node (lf 1679493) (lf 9371954879332323426328) (lf 1679493) (lf 1679493)) (node (lf 8120705081) (lf 1098976173398310932) (lf 8120705081) (lf 8120705081)) (lf 14564368537) (lf 9445854497302812229816)) (node (node (lf 94569275629700) (lf 116560715481146) (lf 94569275629700) (lf 94569275629700)) (node (lf 140200551866551) (lf 801731997163995174) (lf 140200551866551) (lf 140200551866551)) (lf 15638241445) (lf 3309861)) (node (node (lf 102815948431499) (lf 140751649669156) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 140749434224690) (lf 114912455598217) (lf 114912455598217)) (lf 9224444023324234301610) (lf 3539321)) (node (node (lf 131954281685160) (lf 8707655911099364409352) (lf 131954281685160) (lf 131954281685160)) (lf 114912858317001) (lf 141303419347121) (lf 136351925076026))))) (node (node (node (node (node (lf 1106053) (lf 113262583201856) (lf 1106053) (lf 1106053)) (node (lf 102266796662930) (lf 1044909887320457224) (lf 102266796662930) (lf 102266796662930)) (lf 132506252353743) (lf 141303419117745)) (node (node (lf 113810124955787) (lf 92369580261406) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023593) (lf 104457765879828) (lf 66524816023593) (lf 66524816023593)) (lf 14564270233) (lf 8523833403)) (node (node (lf 1368103) (lf 8265042170506912530496) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689374) (lf 1044926379994873894) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16443547813) (lf 3244331)) (node (node (lf 1053944578930204810) (lf 950357389318963242) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311039013001) (lf 1044936275599523896) (lf 119311039013001) (lf 119311039013001)) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 1613957) (lf 1671244) (lf 1613957) (lf 1613957)) (node (lf 4094107669) (lf 8707601871202370748430) (lf 4094107669) (lf 4094107669)) (lf 102762974726248130400632900) (lf 8121131093)) (node (node (lf 10268893319) (lf 9371846796239801221150) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628641944) (lf 6494019616045590200356) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 137453853360330) (lf 141304358887615)) (node (node (lf 57727649128487) (lf 131954818023496) (lf 57727649128487) (lf 57727649128487)) (node (lf 17248559289) (lf 855777391849996330) (lf 17248559289) (lf 17248559289)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 11611234469) (lf 140752455073840) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 1044939574134423612) (lf 1679437) (lf 1679437)) (lf 7584211023) (lf 94568603549726))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957927) (lf 1044913185855340558) (lf 101717107957927) (lf 101717107957927)) (lf 1827033) (lf 17114800375)) (node (node (lf 101715094462601) (lf 8265060171711282511912) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026797) (lf 9002812838871671652388) (lf 35738222026797) (lf 35738222026797)) (lf 1585320401457315920) (lf 1157564758855909600)) (node (node (lf 92919941079177) (lf 9372063005305799114848) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276696404100) (lf 7674674293757002055728) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132506789388489) (lf 3375457)) (node (node (lf 7449600049) (lf 17180647484) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644900102929465358) (lf 140753058463804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983758) (lf 113260972589096))) (node (node (node (lf 900812294652502148) (lf 9150449835259330035736) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 9076653868811560468630) (lf 91263491948564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 141303956299961)) (node (node (lf 999903581552427150) (lf 9371954895824997842998) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 8707718976887310499876) (lf 4228341791) (lf 4228341791)) (lf 7315726437) (lf 3490073)) (node (node (lf 128104984289417) (lf 950352990869733412) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 8707908134668730171440) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3342701)) (node (node (lf 7583703085) (lf 6493992579054663139336) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1153055660998295662) (lf 1712209) (lf 1712209)) (lf 132507192107185) (lf 112162400469046)))) (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (node (lf 1089973376620322962) (lf 8560145008904202862600) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 113260302033034) (lf 8264961087021922041886) (lf 113260302033034) (lf 113260302033034)) (node (lf 106115288719513) (lf 134148203708436) (lf 106115288719513) (lf 106115288719513)) (lf 761883) (lf 16846315707)) (node (node (lf 127005875314855) (lf 8265060184905422045248) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260913) (lf 8560145025396877279270) (lf 35738356260913) (lf 35738356260913)) (lf 7986815079) (lf 3359031)) (node (node (lf 33538393350187) (lf 1062965521945559082) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 140749836877880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 1543577607) (lf 136353267253326) (lf 1543577607) (lf 1543577607)) (node (lf 7852204053) (lf 765690006005432334) (lf 7852204053) (lf 7852204053)) (lf 118761551708356) (lf 136355885498596)) (node (node (lf 10671546503) (lf 116558836432926) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 7010528450110397169700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 794719) (lf 9445881521099734106334)) (node (node (lf 31339370061861) (lf 136353133035596) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 1062942977796046890) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 3342661)) (node (node (lf 130304007577765) (lf 950367285863284792) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 140750239547452) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735787) (lf 109961766567966))) (node (node (node (lf 9740205152082650513412) (lf 7084306412609045069848) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802505339063) (lf 1153025967741452302) (lf 135802505339063) (lf 135802505339063)) (lf 1728711) (lf 16577880247)) (node (node (lf 119309428007049) (lf 123156577386536) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356244535) (lf 8707691955289546227748) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564909264) (lf 9482770504547611443392)) (node (node (lf 128104984289447) (lf 950349690858405902) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 882802288551755824) (lf 15503794375) (lf 15503794375)) (lf 128108474212521) (lf 3490145)) (node (node (lf 7449436199) (lf 1099008066416705644) (lf 7449436199) (lf 7449436199)) (node (lf 114912858300559) (lf 1099009158747635772) (lf 114912858300559) (lf 114912858300559)) (lf 62129856946225) (lf 136350717116456))) (node (node (node (lf 1663115) (lf 9150485864056349065240) (lf 1663115) (lf 1663115)) (node (lf 8120639543) (lf 140748897206292) (lf 8120639543) (lf 8120639543)) (lf 6510288921) (lf 136905641238713)) (node (node (lf 1581209) (lf 8265006138411358617658) (lf 1581209) (lf 1581209)) (node (lf 8523341879) (lf 8707908128071660404772) (lf 8523341879) (lf 8523341879)) (lf 7315693637) (lf 3440927)) (node (node (lf 8560081976655523119240) (lf 950357388916310052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 1153051258790969392) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3482023)) (node (node (lf 11216124835161333661736) (lf 747672308961034248) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 53331750412361) (lf 141303419363537) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 7852204083) (lf 738668406630416398) (lf 7852204083) (lf 7852204083)) (lf 1080987069898670280) (lf 16846332147)) (node (node (lf 115460667523219) (lf 9150422816960100646942) (lf 115460667523219) (lf 115460667523219)) (node (lf 136901614297241) (lf 140753058463764) (lf 136901614297241) (lf 136901614297241)) (lf 1007691) (lf 14093884496544902529118)) (node (node (lf 1035927981128999046) (lf 116561118134336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1441187619047702576) (lf 7010555475006696325162) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577798375) (lf 3391803)) (node (node (lf 59927477723179) (lf 1004407182319927344) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 8707746009480191049784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080994218402152620) (lf 112160387203096))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (node (lf 7852040213) (lf 8560081961807954444302) (lf 7852040213) (lf 7852040213)) (lf 974937) (lf 136355885383892)) (node (node (lf 31337759285257) (lf 136350046027806) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 8781415881189735350308) (lf 138001528610987) (lf 138001528610987)) (lf 1843423) (lf 9408965512754617893054)) (node (node (lf 57728185999397) (lf 9372026966613175435342) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 8707718980185845383210) (lf 117111747322053) (lf 117111747322053)) (lf 108807751488355205487591464) (lf 3359055)) (node (node (lf 3288686631) (lf 116011630624828) (lf 3288686631) (lf 3288686631)) (node (lf 14027432133) (lf 1071964470836232252) (lf 14027432133) (lf 14027432133)) (lf 140203907735759) (lf 131951999451166))) (node (node (node (lf 110511187370119) (lf 7527091320773662916632) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015642841239) (lf 801730896981164052) (lf 105015642841239) (lf 105015642841239)) (lf 2023647) (lf 2039929)) (node (node (lf 10551960965571011592206) (lf 7084387493895012302902) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 882795691481989156) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3178761)) (node (node (lf 101716705222821) (lf 122606552645652) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 1098975073886765104) (lf 15503777927) (lf 15503777927)) (lf 136904835670185) (lf 3178857)) (node (node (lf 4228177935) (lf 140753864646772) (lf 4228177935) (lf 4228177935)) (node (lf 113813078204559) (lf 1153035866970128452) (lf 113813078204559) (lf 113813078204559)) (lf 62129722695761) (lf 109962706092076))) (node (node (node (lf 1417355) (lf 8265096191712208519192) (lf 1417355) (lf 1417355)) (node (lf 66524279136281) (lf 828760191729549332) (lf 66524279136281) (lf 66524279136281)) (lf 15101272277) (lf 136904835801273)) (node (node (lf 3020234789) (lf 8265060181606887161914) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117051) (lf 1153055656032239652) (lf 140200686117051) (lf 140200686117051)) (lf 15906709733) (lf 3178789)) (node (node (lf 1400875) (lf 122606552842276) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1153022671622438962) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 3424633)) (node (node (lf 105564995944616) (lf 8707628889501600137224) (lf 105564995944616) (lf 105564995944616)) (lf 62127843418185) (lf 132507057856721) (lf 112162668904506)))) (node (node (node (node (lf 1122437) (lf 139651399532616) (lf 1122437) (lf 1122437)) (node (lf 3422855189) (lf 6272631653468280750094) (lf 3422855189) (lf 3422855189)) (lf 1990867) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 105563719991326) (lf 3691192343) (lf 3691192343)) (node (lf 136901614182553) (lf 140753863868436) (lf 136901614182553) (lf 136901614182553)) (lf 2056415) (lf 141304358985967)) (node (node (lf 31338833174565) (lf 136352327729216) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575601) (lf 1153018273038991402) (lf 12953575601) (lf 12953575601)) (lf 16040911047) (lf 3440961)) (node (node (lf 59927477723173) (lf 1062972119417978928) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 1153035866164822072) (lf 15772262603) (lf 15772262603)) (lf 1080994217999302828) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 7674674275065304383502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 581655) (lf 8523800691)) (node (node (lf 10330573028832560988168) (lf 9150404808059149271080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451705688234) (lf 8707655926492527198244) (lf 137451705688234) (lf 137451705688234)) (lf 1843297) (lf 141304358904033)) (node (node (lf 57727649128457) (lf 136353669906516) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 9003074050948594499626) (lf 125908377247941) (lf 125908377247941)) (lf 136904835915977) (lf 3539285)) (node (node (lf 4228259879) (lf 134154579509308) (lf 4228259879) (lf 4228259879)) (node (lf 1695823) (lf 1071971067906097212) (lf 1695823) (lf 1695823)) (lf 1144046262788374758) (lf 94569274638376))) (node (node (node (lf 756688309476966532) (lf 8264979098121896673304) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 135802505322663) (lf 1071946878649925652) (lf 135802505322663) (lf 135802505322663)) (lf 9076798002143725928598) (lf 13872496543863466033208)) (node (node (lf 86441664369572064459407374) (lf 105565330604086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 1071946878650122276) (lf 8523358271) (lf 8523358271)) (lf 1990887) (lf 3375385)) (node (node (lf 128105521160357) (lf 122607894986772) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 8560226095687728234544) (lf 57729796874309) (lf 57729796874309)) (lf 9150634525732254580904) (lf 3342697)) (node (node (lf 11142328842870677880846) (lf 639585917903945736) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8191291231262545068174) (lf 1153055658985029712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312605488242360368) (lf 136350985551916))) (node (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (node (lf 3825541145) (lf 140749434142740) (lf 3825541145) (lf 3825541145)) (lf 15101272265) (lf 9187586568371679461560)) (node (node (lf 125355869667493) (lf 9150593969139103825978) (lf 125355869667493) (lf 125355869667493)) (node (lf 140200551866527) (lf 828753594928267302) (lf 140200551866527) (lf 140200551866527)) (lf 16443613413) (lf 3326245)) (node (node (lf 129205167038635) (lf 140752454975524) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 1153025970157371442) (lf 128107668906181) (lf 128107668906181)) (lf 62129722466349) (lf 3187075)) (node (node (lf 1466419) (lf 828737102253850632) (lf 1466419) (lf 1466419)) (lf 123709085573325) (lf 132507057660081) (lf 1523770))))) (node (node (node (node (node (lf 1138821) (lf 123158187999296) (lf 1138821) (lf 1138821)) (node (lf 133053390700723) (lf 1062924286098374664) (lf 133053390700723) (lf 133053390700723)) (lf 123709085556937) (lf 9445818464107210014928)) (node (node (lf 113810124955783) (lf 9371720695450234617886) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023577) (lf 107756703416340) (lf 66524816023577) (lf 66524816023577)) (lf 16711884953) (lf 17114816755)) (node (node (lf 3691323431) (lf 9150485886046581620800) (lf 3691323431) (lf 3691323431)) (node (lf 1144019871287656606) (lf 1062940778772791334) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15369543845) (lf 3457327)) (node (node (lf 128655344099466) (lf 950360687853895722) (lf 128655344099466) (lf 128655344099466)) (node (lf 128107132035209) (lf 1062950674377441336) (lf 128107132035209) (lf 128107132035209)) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 13221798021) (lf 139651667968076) (lf 13221798021) (lf 13221798021)) (node (lf 7852236857) (lf 6494001589552452780046) (lf 7852236857) (lf 7852236857)) (lf 102762089264516544363790356) (lf 136905641320661)) (node (node (lf 12282175639) (lf 112160789856286) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 6567806592340562624548) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6510321749) (lf 140204578889919)) (node (node (lf 31338833174537) (lf 139651399532616) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559281) (lf 882798990016872490) (lf 17248559281) (lf 17248559281)) (lf 1908841) (lf 3195205)) (node (node (lf 130303739125925) (lf 116010422599730) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1062953972912341052) (lf 59928820162629) (lf 59928820162629)) (lf 7449960527) (lf 100066161770526))) (node (node (node (lf 1122313) (lf 2080894) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 1062927584633257998) (lf 101717107957911) (lf 101717107957911)) (lf 1777863) (lf 16712130791)) (node (node (lf 12416393353) (lf 112161460944936) (lf 12416393353) (lf 12416393353)) (node (lf 4094124077) (lf 1153019372147982372) (lf 4094124077) (lf 4094124077)) (lf 15101272273) (lf 1157564758855909568)) (node (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276964839556) (lf 8560118009296671146032) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132506789388457) (lf 3408225)) (node (node (lf 7449485327) (lf 17181696060) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929432590) (lf 1071986461069115452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974385) (lf 116559507521576))) (node (node (node (lf 2885804043) (lf 105563317338136) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 792726996127137812) (lf 1515577) (lf 1515577)) (lf 5973385241) (lf 136905775456441)) (node (node (lf 1302681) (lf 136351656640566) (lf 1302681) (lf 1302681)) (node (lf 8523341883) (lf 1153025969217847332) (lf 8523341883) (lf 8523341883)) (lf 7047258181) (lf 3522841)) (node (node (lf 128105521160329) (lf 1004396186398179364) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 8781695110963702595632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960491) (lf 3162479)) (node (node (lf 4362477609) (lf 738665109706276872) (lf 4362477609) (lf 4362477609)) (lf 44535523156041) (lf 141303419363561) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 139650862661696) (lf 1204363) (lf 1204363)) (node (lf 4094107699) (lf 1153025967338799112) (lf 4094107699) (lf 4094107699)) (lf 1008921229322191048) (lf 9445818464106941382832)) (node (node (lf 113260302033030) (lf 9371765731446508404766) (lf 113260302033030) (lf 113260302033030)) (node (lf 136902151184567) (lf 17180360724) (lf 136902151184567) (lf 136902151184567)) (lf 680011) (lf 16846250171)) (node (node (lf 100066833784966) (lf 9371864829330008408128) (lf 100066833784966) (lf 100066833784966)) (node (lf 35738356228145) (lf 1153025969352065062) (lf 35738356228145) (lf 35738356228145)) (lf 7047274535) (lf 3424567)) (node (node (lf 59926672416811) (lf 116010288382000) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 7674701319752812838968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 2617319431) (lf 1687630) (lf 2617319431) (lf 2617319431)) (node (lf 4093943829) (lf 8707628892800135020558) (lf 4093943829) (lf 4093943829)) (lf 134154915848402) (lf 136355885498580)) (node (node (lf 12282224791) (lf 123155906297886) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 7674611236765148987428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 778319) (lf 9445881521099733975230)) (node (node (lf 26940786647049) (lf 139651667968076) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940561512800755716) (lf 1071950177185005610) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 108807751488355205487820840) (lf 3424585)) (node (node (lf 15906250925) (lf 1062972119954849848) (lf 15906250925) (lf 15906250925)) (node (lf 14027432139) (lf 936856480001851452) (lf 14027432139) (lf 14027432139)) (lf 132507192090831) (lf 112160789856286))) (node (node (node (lf 9740205152083657170950) (lf 9150341748868272947224) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101717107859607) (lf 747687700647411732) (lf 101717107859607) (lf 101717107859607)) (lf 2023635) (lf 17114783975)) (node (node (lf 972878684850667656) (lf 139649252048936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592315) (lf 9002839860469435924516) (lf 4362592315) (lf 4362592315)) (lf 843877) (lf 1157561459784024256)) (node (node (lf 101716168335497) (lf 950357387439915022) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 1044931877553012784) (lf 13490512007) (lf 13490512007)) (lf 136905372803273) (lf 3514795)) (node (node (lf 4228210703) (lf 140753327775852) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967751) (lf 140753461166140) (lf 131405666967751) (lf 131405666967751)) (lf 62129856913489) (lf 1376296))) (node (node (node (lf 11476787339) (lf 8265060162915189489688) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558569) (lf 96761050169364) (lf 35737953558569) (lf 35737953558569)) (lf 8120901705) (lf 136905641107641)) (node (node (lf 1843353) (lf 105565599039546) (lf 1843353) (lf 1843353)) (node (lf 69823216672799) (lf 8781713118765142343716) (lf 69823216672799) (lf 69823216672799)) (lf 7315693605) (lf 3473695)) (node (node (lf 8560118005452542083208) (lf 950360687451242532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 1153052358302613552) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3252619)) (node (node (lf 132503030833321) (lf 7010510420318724866056) (lf 132503030833321) (lf 132503030833321)) (lf 62127843434569) (lf 141303419363505) (lf 1490998)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (node (lf 4094058533) (lf 747675606019375118) (lf 4094058533) (lf 4094058533)) (lf 1080987069898653896) (lf 16443662515)) (node (node (lf 5704458261) (lf 102265185058846) (lf 5704458261) (lf 5704458261)) (node (lf 106115288604825) (lf 1099008059235991572) (lf 106115288604825) (lf 106115288604825)) (lf 614427) (lf 14093884496544902398014)) (node (node (lf 126456052375686) (lf 9150593972437638709312) (lf 126456052375686) (lf 126456052375686)) (node (lf 1441187619047669808) (lf 8560081977201117233194) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638257863) (lf 3506491)) (node (node (lf 33538393350181) (lf 950367285326413872) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 8560226100085774745656) (lf 1663051) (lf 1663051)) (lf 8855504637150434525356) (lf 113259898847256))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 1153018271159943182) (lf 1499191) (lf 1499191)) (lf 729111) (lf 2023543)) (node (node (lf 10330428896601853558792) (lf 9372062969021915398174) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 1153014974101405732) (lf 138001260109995) (lf 138001260109995)) (lf 1827023) (lf 141304358969585)) (node (node (lf 57727112224777) (lf 123159530176596) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 8707800044979138199594) (lf 125907840344261) (lf 125907840344261)) (lf 108807751488355205353373736) (lf 3457359)) (node (node (lf 4228259883) (lf 116012436029500) (lf 4228259883) (lf 4228259883)) (node (lf 15906513101) (lf 140750642249788) (lf 15906513101) (lf 15906513101)) (lf 140203773485263) (lf 136350046027806))) (node (node (node (lf 110512261111943) (lf 9150404799263056248856) (lf 110512261111943) (lf 110512261111943)) (node (lf 135802505322675) (lf 828752495148040212) (lf 135802505322675) (lf 135802505322675)) (lf 2023623) (lf 66528306077753)) (node (node (lf 10551960982613777399830) (lf 8264979114614571089974) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 936838887815741476) (lf 35738356211743) (lf 35738356211743)) (lf 1925349) (lf 3211529)) (node (node (lf 97318121808009) (lf 116009885581332) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177416278150) (lf 140749300006960) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 7449600039) (lf 6051171642093026263048) (lf 7449600039) (lf 7449600039)) (node (lf 131405532717199) (lf 8707908152260916215888) (lf 131405532717199) (lf 131405532717199)) (lf 62129722695729) (lf 112161729380396))) (node (node (node (lf 1679499) (lf 9150593950447406153752) (lf 1679499) (lf 1679499)) (node (lf 4362543145) (lf 97860561813524) (lf 4362543145) (lf 4362543145)) (lf 14564368585) (lf 9445854497302812360920)) (node (node (lf 10773348923201055662084) (lf 112162668904506) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 140200686117047) (lf 765703200144965670) (lf 140200686117047) (lf 140200686117047)) (lf 16443580645) (lf 3195173)) (node (node (lf 3959791659) (lf 1062965521542905892) (lf 3959791659) (lf 3959791659)) (node (lf 119311039013061) (lf 1071954575231516722) (lf 119311039013061) (lf 119311039013061)) (lf 16846250155) (lf 3449251)) (node (node (lf 131953275011240) (lf 1153014972222357512) (lf 131953275011240) (lf 131953275011240)) (lf 62128917192781) (lf 132507057856689) (lf 113262180548666)))) (node (node (node (node (lf 11074084997) (lf 113263388508236) (lf 11074084997) (lf 11074084997)) (node (lf 7852154917) (lf 6567779558648170446862) (lf 7852154917) (lf 7852154917)) (lf 1728659) (lf 2007157)) (node (node (lf 3691241495) (lf 9371810767442782191646) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 6567788577942053109796) (lf 864792845495894168) (lf 864792845495894168)) (lf 1728715) (lf 141304358985919)) (node (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 828755793951522858) (lf 141300197744817) (lf 141300197744817)) (lf 16040911015) (lf 3473729)) (node (node (lf 97318390292645) (lf 1098994319367241776) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 9003074058645175894072) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 1153022669206519822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 974871) (lf 8523800679)) (node (node (lf 10330573028832560971784) (lf 8264979106917989695528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 137451504287914) (lf 1153018272636338212) (lf 137451504287914) (lf 137451504287914)) (lf 12986944728738600517712) (lf 141304358904001)) (node (node (lf 57728185999369) (lf 139652204838996) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276964864197) (lf 1153051258388316202) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 136904835915945) (lf 3359063)) (node (node (lf 3288653839) (lf 134155384815676) (lf 3288653839) (lf 3288653839)) (node (lf 61028331806735) (lf 140751447654460) (lf 61028331806735) (lf 61028331806735)) (lf 1080995317913796814) (lf 105564391079976))) (node (node (node (lf 900803497552822404) (lf 102264782405656) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925142) (lf 1098968476816801812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777753) (lf 13872496543862660726840)) (node (node (lf 10671546511) (lf 9371810780636921724982) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956063) (lf 1098968476816998436) (lf 69823350956063) (lf 69823350956063)) (lf 1990891) (lf 3408153)) (node (node (lf 128104447385737) (lf 14160461844) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 8707800048277673082928) (lf 44535120437257) (lf 44535120437257)) (lf 9150666052579047833768) (lf 3195245)) (node (node (lf 11142328850567661928462) (lf 8559928836122088685576) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092566125297806) (lf 8781713156148537688168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107241) (lf 1409068))) (node (node (node (lf 112161729888388) (lf 139648178307096) (lf 112161729888388) (lf 112161729888388)) (node (lf 8120639529) (lf 101159096746004) (lf 8120639529) (lf 8120639529)) (lf 16711950553) (lf 9445854497302006923448)) (node (node (lf 1026915284316102788) (lf 123157785346106) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200551833759) (lf 855775192826740774) (lf 140200551833759) (lf 140200551833759)) (lf 15906676933) (lf 3162407)) (node (node (lf 102266125508746) (lf 950356289538883622) (lf 102266125508746) (lf 102266125508746)) (node (lf 119310502109321) (lf 1153055656971763762) (lf 119310502109321) (lf 119310502109321)) (lf 13429734148749317144620) (lf 3219847)) (node (node (lf 3959873587) (lf 1153022668803866632) (lf 3959873587) (lf 3959873587)) (lf 132505178595533) (lf 141303419314385) (lf 139650460008506))))) (node (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (node (lf 133053122240658) (lf 1071931485487333384) (lf 133053122240658) (lf 133053122240658)) (lf 132505178579145) (lf 9445818464107210014896)) (node (node (lf 86871016292486) (lf 6863008537417445982238) (lf 86871016292486) (lf 86871016292486)) (node (lf 66524279021593) (lf 129749620326420) (lf 66524279021593) (lf 66524279021593)) (lf 761931) (lf 17114816747)) (node (node (lf 10847144912192706764806) (lf 109964048269376) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1144019321196298398) (lf 1071947978161750054) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 9003074085041038983332) (lf 3522863)) (node (node (lf 1417261) (lf 116009885728810) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1071957873766400056) (lf 128107668906121) (lf 128107668906121)) (lf 130307900154029) (lf 3441023))) (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (node (lf 3825508373) (lf 747675607495917582) (lf 3825508373) (lf 3825508373)) (lf 102762974726248130400632852) (lf 136905641205973)) (node (node (lf 10671546515) (lf 8265096195010743402526) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120665752) (lf 6789167521225479897124) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 6510321741) (lf 140204578824383)) (node (node (lf 57728185999399) (lf 123158993305676) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231119024) (lf 936842186350624810) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66528037642313) (lf 3227973)) (node (node (lf 15906218155) (lf 1098994319501459506) (lf 15906218155) (lf 15906218155)) (node (lf 12249052440094493458500) (lf 1071961172301299772) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8523735119) (lf 102265185058846))) (node (node (node (lf 40134926082057) (lf 86871619387416) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091751) (lf 1071934784022216718) (lf 105015777091751) (lf 105015777091751)) (lf 2023641) (lf 16712130743)) (node (node (lf 14563877001) (lf 113260972589096) (lf 14563877001) (lf 14563877001)) (node (lf 4362575917) (lf 828752495416639524) (lf 4362575917) (lf 4362575917)) (lf 17248821465) (lf 1157564758855778496)) (node (node (lf 101716705222823) (lf 140751649439752) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 8707691961886615994416) (lf 5302198343) (lf 5302198343)) (lf 136904835899593) (lf 3440993)) (node (node (lf 4228210727) (lf 140751649931332) (lf 4228210727) (lf 4228210727)) (node (lf 114912858300615) (lf 1099008059235991612) (lf 114912858300615) (lf 114912858300615)) (lf 62129856946281) (lf 123156577386536))) (node (node (node (lf 1171595) (lf 7600959361861928157208) (lf 1171595) (lf 1171595)) (node (lf 4362543159) (lf 93462515236884) (lf 4362543159) (lf 4362543159)) (lf 6510288969) (lf 141303956283625)) (node (node (lf 1581215) (lf 139650191573046) (lf 1581215) (lf 1581215)) (node (lf 69823216705567) (lf 8707800041680603316260) (lf 69823216705567) (lf 69823216705567)) (lf 7047258149) (lf 3359007)) (node (node (lf 6789194545579406164104) (lf 950356289404665892) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 8781713125362212110384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3244399)) (node (node (lf 7583834161) (lf 7010501413119470108680) (lf 7583834161) (lf 7583834161)) (lf 53331750412365) (lf 132507192074449) (lf 123157516910646)))) (node (node (node (node (lf 80273610948740) (lf 112163608428616) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825623077) (lf 1153035862943596552) (lf 3825623077) (lf 3825623077)) (lf 1080978823360118984) (lf 9445818463007429755056)) (node (node (lf 927828394254614662) (lf 7084387480700872769566) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107875993) (lf 140750239547412) (lf 101717107875993) (lf 101717107875993)) (lf 1007699) (lf 1144052310303654074)) (node (node (lf 126456052383911) (lf 8265069192104676802624) (lf 126456052383911) (lf 126456052383911)) (node (lf 11806208975238779568176) (lf 6789194546121779052586) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449927719) (lf 3506487)) (node (node (lf 33538124898341) (lf 122607358148656) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 8560145035292481929272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307497500845) (lf 86871619387416))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (node (lf 7852236837) (lf 792711603769704462) (lf 7852236837) (lf 7852236837)) (lf 134154714497220) (lf 1117027414004498644)) (node (node (lf 12282159239) (lf 9371954882630858309662) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 8560054952304818077732) (lf 105015911276715) (lf 105015911276715)) (lf 1040479) (lf 9445881521099197104318)) (node (node (lf 57727649128485) (lf 116562057658446) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565910847266820) (lf 1098971775351881770) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 108807456308923179341512744) (lf 3457353)) (node (node (lf 15906218149) (lf 1098994319904112696) (lf 15906218149) (lf 15906218149)) (node (lf 13758980293) (lf 1044942872669356092) (lf 13758980293) (lf 13758980293)) (lf 140203907735783) (lf 113260301500446))) (node (node (node (lf 9740205152083657170948) (lf 92369177608216) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802102669479) (lf 765702099425329172) (lf 135802102669479) (lf 135802102669479)) (lf 1728663) (lf 17114783927)) (node (node (lf 3959676955) (lf 100067101294636) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 1153022670682914852) (lf 35738356244511) (lf 35738356244511)) (lf 876647) (lf 3350935)) (node (node (lf 128105521160359) (lf 116008006680590) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 1062946276330930224) (lf 15503843527) (lf 15503843527)) (lf 136905372803241) (lf 3539297)) (node (node (lf 7449600043) (lf 140753327874156) (lf 7449600043) (lf 7449600043)) (node (lf 114912858267791) (lf 140753863868476) (lf 114912858267791) (lf 114912858267791)) (lf 62129856913457) (lf 139649252048936))) (node (node (node (lf 13624270987) (lf 112160387203096) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558553) (lf 1062946276330831892) (lf 35737953558553) (lf 35737953558553)) (lf 5973286937) (lf 141303956185273)) (node (node (lf 1843393) (lf 8265042167208377647162) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 9003074047650059616292) (lf 8523341855) (lf 8523341855)) (lf 7852564549) (lf 3490079)) (node (node (lf 8560118009301034123400) (lf 1004403882979688484) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 828760191998033970) (lf 128107132035271) (lf 128107132035271)) (lf 16846282987) (lf 3375481)) (node (node (lf 132504104607917) (lf 1153012773199069192) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192783) (lf 132507191877809) (lf 139650191573046)))) (node (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (node (lf 4094058517) (lf 78069352267790) (lf 4094058517) (lf 4094058517)) (lf 696403) (lf 16577880243)) (node (node (lf 1237015) (lf 7379562407478526738462) (lf 1237015) (lf 1237015)) (node (lf 136902151184553) (lf 140753326931988) (lf 136902151184553) (lf 136902151184553)) (lf 1007643) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (node (lf 1441187618913452080) (lf 8707655929791062081578) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15638257831) (lf 3350935)) (node (node (lf 59926672416805) (lf 1044951123838697520) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 8707800052675719594040) (lf 5302231115) (lf 5302231115)) (lf 1080994218401956012) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796967) (lf 801718803024461838) (lf 31339772796967) (lf 31339772796967)) (lf 778263) (lf 8523817079)) (node (node (lf 10330573011789929414664) (lf 7084369471799921393704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454634) (lf 6789194542823244169252) (lf 104466155454634) (lf 104466155454634)) (lf 2089183) (lf 141304358969569)) (node (node (lf 31339370061833) (lf 9371954912317672259668) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 8707908131370195288106) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803303) (lf 3375445)) (node (node (lf 3288686607) (lf 129756532932668) (lf 3288686607) (lf 3288686607)) (node (lf 15906480325) (lf 1044949469739221052) (lf 15906480325) (lf 15906480325)) (lf 140203773452495) (lf 1294366))) (node (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617327796375) (lf 90163980304404) (lf 100617327796375) (lf 100617327796375)) (lf 1630359) (lf 13872496543863466164312)) (node (node (lf 10551960982613777399822) (lf 8265006136212335362102) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 1044925280483246116) (lf 69823350956087) (lf 69823350956087)) (lf 1990885) (lf 3293449)) (node (node (lf 128104984289445) (lf 116010288283668) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 8707718983484380266544) (lf 1646665) (lf 1646665)) (lf 9150666052579048063144) (lf 3228009)) (node (node (lf 7449403407) (lf 6124958618387998687240) (lf 7449403407) (lf 7449403407)) (node (lf 131405532684431) (lf 8781695128555888640080) (lf 131405532684431) (lf 131405532684431)) (lf 62129722499121) (lf 113261241024556))) (node (node (node (lf 1417349) (lf 123155503644696) (lf 1417349) (lf 1417349)) (node (lf 4362543129) (lf 1071954575231434772) (lf 4362543129) (lf 4362543129)) (lf 16711885013) (lf 9445854497302812360888)) (node (node (lf 125905692598437) (lf 8265096210403906191418) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 792724797909237798) (lf 105015911309471) (lf 105015911309471)) (lf 15638241477) (lf 3227941)) (node (node (lf 10994736881380184383498) (lf 1062972118612672548) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107132035269) (lf 1098976173398392882) (lf 128107132035269) (lf 128107132035269)) (lf 15772246187) (lf 3506553)) (node (node (lf 131954281685164) (lf 792708305234821128) (lf 131954281685164) (lf 131954281685164)) (lf 62128917192777) (lf 141303419347153) (lf 123157785346106)))) (node (node (node (node (lf 13221568645) (lf 123158993305676) (lf 13221568645) (lf 13221568645)) (node (lf 7852154901) (lf 738668408241160206) (lf 7852154901) (lf 7852154901)) (lf 1744981) (lf 66528306159701)) (node (node (lf 10268893331) (lf 8265042151815214858270) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780456) (lf 747687702123823140) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 2056403) (lf 141304358953199)) (node (node (lf 57727112241189) (lf 9150593976835685220424) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559295) (lf 8707691958588081111082) (lf 17248559295) (lf 17248559295)) (lf 16577781927) (lf 3506497)) (node (node (lf 11879686315) (lf 1099000916437008432) (lf 11879686315) (lf 11879686315)) (node (lf 13893197963) (lf 1153051259327840312) (lf 13893197963) (lf 13893197963)) (lf 69826572574799) (lf 1245208))) (node (node (node (lf 11208417415) (lf 139654083887216) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 855761998687207438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 103367511432038938879508502) (lf 8523800631)) (node (node (lf 10268893321) (lf 102265856147496) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078634) (lf 6789203550022498926628) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457348696) (lf 141303956250849)) (node (node (lf 97318121824421) (lf 9150666047623862812768) (lf 97318121824421) (lf 97318121824421)) (node (lf 954875284611965060) (lf 828759092486406192) (lf 954875284611965060) (lf 954875284611965060)) (lf 128108608430249) (lf 3424599)) (node (node (lf 7449485351) (lf 17180549180) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465414) (lf 1062977062656868412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788374734) (lf 109962437656616))) (node (node (node (lf 900812293645844612) (lf 7527136356769936703512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076626847213796245654) (lf 140748494503956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288981) (lf 13872496542763149099064)) (node (node (lf 12819095703) (lf 8265060179407863906358) (lf 12819095703) (lf 12819095703)) (node (lf 4228341815) (lf 140748494700580) (lf 4228341815) (lf 4228341815)) (lf 133056612319460) (lf 3424537)) (node (node (lf 101716705222793) (lf 14965768212) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259970569) (lf 8781587024572645507120) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052578913616040) (lf 3244397)) (node (node (lf 1450033) (lf 801715503818244104) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1153055660595642472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363565) (lf 105565330604086))) (node (node (node (lf 1171471) (lf 6715371534432717832222) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 936849882931986452) (lf 8120639513) (lf 8120639513)) (lf 15101272217) (lf 9445854496202495295672)) (node (node (lf 125355601207428) (lf 9371954898024021098554) (lf 125355601207428) (lf 125355601207428)) (node (lf 864796144299327646) (lf 882796790993616934) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906676901) (lf 3211559)) (node (node (lf 128655344107691) (lf 116009617293350) (lf 128655344107691) (lf 128655344107691)) (node (lf 128106595131529) (lf 855785088431390776) (lf 128106595131529) (lf 128106595131529)) (lf 110016382146554406048989228) (lf 3416479)) (node (node (lf 102816619585683) (lf 882780298319200264) (lf 102816619585683) (lf 102816619585683)) (lf 123709085573321) (lf 141303419314353) (lf 109964048269376))))))
set_option maxRecDepth 524288 in
private def p23621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da63b587689a97191429b86749a8f193c6a38d0e8e47079416d83148e0f1c8c3834d498f061c643b786db062a197409d80ba99c310046074ccd89623332665c2cf01320c446658ce09a8f1a2417c8d291a8535161738c01895e3002371c4710dc534de69b865a99cf12bc6734d43897202b40714d418732128a695c4691a551b9e373878101aa125c34a46e381721b8c32d4c019802035265bc2f9196d34fe31b82d119cd34f606a8ccb062934ee1e8808a9a7333241894d378a6a1dc261cc41918711c4e3bf87129a6b105c19584229a67006c03e4c7598ea08f2385c7830e1531d663a870a8e7b1e0c39e843e9a63192432684de9a5f125c6754d2d8966102c23d84ca8e431c8c3904d2b97d21d2c3a687770c46196a39ac76b0e692fc631c826b17e134a65ef82ba9a4f106c2514d258a2e1562691cbe5001d348620484ca9a071c6438f87830e9a1b9c3a58d0301a9347e67480990e9e0354378c7230de134761178ac48e1b1dd43864d1b8e8e34663ba86de9a2f191432084de999b333406a4d158e321c7c3c1874d0dce1d2c06a848b097d339616b8ce519e13326664878099f712ac06784bd0e861e0c04c82e319f533f667e86e69a271a1c34284de8e73106c342861a8ddf1bbc39c83129a2307445a84d0f896e1a2417d86b288530ccc214442d883210b2686c4f30b25342e20c84289a131d343a54c05980a02e2683c0ab00c70d3422d406180c2000c0314cd38a82334a682c26f06291db628884f30ed9340e21a84be9a03079c18a4cff8b5616bc26f4cd9895e336267ec7830e8533ee37380d499b312fc3a187830dce1e0466c46dd84ee1b7266ec465082e337267ccbe9062233de3a587398e9a1c7a36ec41708ca026404a80b90db61b743c1877f0dce1ce406a848b084d33d6240854d0cf933ce3c1878099e312bc31f82d70d2933be3a18be899db02ec11180b699d712bc31f82ed0d2933a623584be99cf1a54672c7810f061c641884ce386920e4266fc465082e129466f4ce189620b3c06780d499bf02542138c1b17d1337621380b919b71ce43bf86dc99b3035421e869499af1a2432184b70d720bcc3564cd58a221aaa669c643096e14dc26f86870b561aaa668c4190c4e15bc26f4ccf8e9a1bba666c31119971b9c664c7830e31331e23b8678998b0d1c1b24cc3803203d2660c475085532fe199842a997b0a1423880ba997701a42cd451f8a42147c22d4cb98ae616ea65bc689196b193c356467f8a4219fa659c4d9196300d408846e38eee1d343714caf89e6155a384c7090de932b628b8c789957120422d4c3d8a3a15cc61e8114995315a46464ca78ada05fa652c4dd0b25328e28b814b18c9328603783d3193f021c01c845a8e5f1114223872e993b14442dd431d8bda0c740fc4c9b8c8e326624085530cf5325e0368180992b18541034c938c32081a394c7410e51324637e86f2991f135c1034c8d8762128a1d7c3af0945322e0cf8c8980d205f2641c5c71905321e1a6800e990b002c1034c838ac215f2640c4f50c2a19ac3154c7f88ea116a63ec4f50ab11db62ee85588cff010408946778cee111c33f47578eda1d5a63dc5670b2531e601d811498ef1a9c2dd4c758f061dba639c03b0302136408a4c718eda1d7a637c3b706891b96277842106611b4636886e498db13e43074c6b89f203fa634c04108b5319e288855898cb00ec08847098efa1c22631c10d021e002426c81848ec7140c07d46cf8d9e1d8a37ec77b0df9312e0d18c4a98c3061c6254c5f804a141407f4c5d8a06008407f4c5b8a22199c2ab4c59807a0f5c62bc51b06a931562c88c538ad215ac2514c51815e0982627c0210201313628186150202001c1034c3f827e313407e84d309aa30fa626c003000a044426c81809897008407c4c498ada0602623c0050201311601285050681310e01285050685310627c80fa8e031dec3804c3f822230f600481809877120c1c84c3988ea10b261bc76d0e4d30d630a820897c7009428280fc97c31d7c37bc76d0ded2f7e036859b8ae606022cbc59709aa166a046c7830dcd022e045800901190fb65ef83ed07e60f944144bdf87da205c1f4881090930a0c1388285109124164828bde87db207441083ed101d24165f085c717c521ae482827710d530ce03884a29863185427a8628985f110c220806f094530b618a87730eea1c6a397c4b3098e131435584a107b1157e3b5872e8abb157c269855c9857180c0fc4c0f896a303a614c5730b79309e2ba8180984b0af41c9c68d0d16137a1c6c393088a0e32611c5050201308635086ca8adf15c42b784a2983f0e74251856f07c1307624180cc98371d1429ac77f0e7114ce29a84cd0a6530661cf83e0982f12dc22d8c158d4a128a608c47b09660ffc60886a3099510de21e84370d29304e25a834907320fe41ed4c1189660ffc607c34907bd303634486ae981712cc20284ca98131a24603c619041117062b981848b7f170426c85be980b1b9c3c186da9807193c1814c018d2a2ffe377874d0f152ff622d865109bd2fee0c085750aee128a5fcc5630af92fde05380e297eb13d42aa4bf384f20b041884bf183fa08f25f7c47104e6196a5f6c2d517cd2fae2e685c9177d2fa6255845f094a12fa46ccbe904ee09a446c4be990c6099c42a4be7813a03525f2c06b0945) (q (ReplayFast.packedGroup 6 0x144e28a851308b50ea639883a89c77196c5f7846310e534760c4875a96fb063c0ca8b1a95e72bcc5be8d1d16f12df610c821d15bd2bce5798b7d179d38e627f81af020138de25c84b7060d38d604d80b89c6702e468d84be9b7f188c2548dbe90b318dc31c88589c630ae461382b69893069c6244b7d842a2df2717c17b09bd38b61a48401072138ae16a809d0efe0c4219cc339198138a614686471c2933f667e8e1297ff0bbc2d08bff1ac5389e10086309b4b168434c4c7380da31ca1e2cda5078933b605b8ced017608441554e25812a388e13480b89c4301a40c04e1f9a5e1d0a70ec23d0e161b6a70dc3fd07b9386601a8d649c2f081c006800700f938563608cf49c27129425e4bff97fe1a62708c5111a25383e22c80e29a930a3435686b11a92383633e86870d0a382e28884f509bd368e1728da29c13344c3554e078aee01c40c04e058e1e1c346678be78f0e2f9a66cc0cf05ce1a0c66c454b8c6e196a29fc53f0a96137a701c4fb0ace137a6a4c6b91a91380634482b89bff154c33e4dbd85ea344c3564ca9819e36f21cdc39b19520ee26fec72b0df537ee2a786769bf316dc2da84de9bef13f41a04df586aa116a384c09d0e1137ce27a8bf509b618aa6f8c501067937be35b8d489bdb342425f4deb8c2618aa6f4c6890d65379e1a483d886c710b4215861d06520d8a6f2c7410e5a0d8a6f1c0510146372a6f0c5b30d55377e2838ddd80460cfa6edc34719f53766242854f053619f26c1c4a508be0fc41958d829baf0be43594dd58d6a190c33e4dd38c861aaa6e8c2010c35373e2228457019937362a484de9b97121414d80cc9b9314141a24dc78e6a1d226e2c2e1019e35d25f8c2e117e1370e01a81688f131cd43c486989b8314442de4dbf9a6e105a6dec2e71ac536ee01183409b73019c03e4d91880236426dbc0ad0c9e0bf412e4db5821619442914db38c8e19f26d8c01f00b936be23a8627066e342a6d6c64f05fa1aca21cc4390cb51c2606787089b5700c402e4da985f6369e34486ac9b0b1a246c24da58e6a1bb2031c03900c5368e2d086969b4309fc05c8693887a196a249c0bd19e60efc24986929b3f125c34a4d9d97ca01f2697c08d19e62f9e6978be69b3711cc2654d99873a16b41ec47518ea21d526cbc4db0c51365631b86949b2715bc1ea83a09aab09cc6aa4d9186920f6a6c7c09b04e602ea6c6c52d09a313443aa4d8b8736128a054c0af0151362666780d89b0f11f435f84ca9837306c2114d858d560f242514d83884a14d43a284bc9b03029c0074d7f88d6109a6bec501068118ce1cc83d88c5b18cc26b862c8e131a0c1708c0083d703d438481ea9af70e5c1e04d6b89ce03d26abc51d0229341e27b834098a30424628436386c6195a681c7411a06341c194861d085d345604c8d6a86c710e41b14d078a4e197a681c72d0e82149c1b184390cb933ee1cb83be99b7336c2124ce989ee0cf2669c6470cf533461a483889987007c2154c83815e308e01b845a983f0cec68540a98152003a3c1c62519a11dfe2558d148efb12ac681477b819e355a3bac46b19f51b7635a8cd2896312c436e4773896a307a3b2c02118451d761188ce88eb713c466144c38972341a256c4e31905035e25880d6884f12ac26143c1895a0f0220bc417084d108e20b8422898312ac2604695895e1a5206dc4b101b5034e25880d281b312c406c4697895e1a5a349c4af0d250f1625683c4877f12b41df43c3895a0f0a268c77d09a11c963be87248deb1df437a47518efa1d7221fc775087d1d063ba87728e631dfc39847118f061c4238bc7170eb51cae38b872a8daf1d0436b473f8ef61d92268c75109a110fe39f843e9af318dc6a2c683019e35126bbc50d020d35d604e80d58962035225ec4ab097935ce30a8091048a081a214c47508511a66257869897df18e45f74bed89622fb266ac4b719a935662428d589983106466046e5802e1b9264dc291193535c628e8c28981b12dc6064c19896a306230dc41b0c35024e20e8092899712cc265442f883210ba215c41908550f6e25a83da87bb12d41ee43d9896a0f621efc4b507bd0f8625a83e08d6712dc35946ab896e1aaa357c4b70d5d1ab625b86ac8d6312dc3584d6f85ee350a39cc6490e7130fe0ce8c3e981711ec6054bf789722fda6b6c4810a9a19ea071c4b901c535ae04a80b897272e742108b929ad30d2c22d4d678a9a19d26b2c01b00b533563268cd499bb025466e4d21896a0d2422d4ce9845608cc5634c7186e6116a3b5c42113391c9e63887268e9b12cc690474b820a2c2236fc4ab19d21d2c3a3874d0eea1ddc36f828788e20a1c023852b0ed512fe25584be9ac712c404c80d48e5b1dd43964d619a3602d26afc46f0175357636f87750e360c423b5c76b017534fe25786831a7d1e063c184af0f021a526adc67f08b5336666c8435086630026acc647052619f26abc4690d060b9c66c4d558c72197265ac4b905fa32d2212c417084933763118cdc9a7b12c469e4d53893a116a3b5c43d0cb90d9e1a383668e0b1dac38281dc9a93190c33c46e785ba18dc14184b1013211c46a486e69a3f12c468f4cb7813202e25f3c4b105da2f9a399c4b7196d02f63c18732816b02f421a80b49aa319d439c8cd29a9f1c2c38c4429883210a265fc419197d35363a78721062d) (ReplayFast.packedGroup 6 0x3bb2797c58509bd370e6e1805c9cff39fc3034efb9df62cda796c2f31b4d3cae35e82f3064d3ca63118c1a9b4311a425f87470e8234646d04c1b87e20cac60d84bc9e4f12dc3448c3305753c9619187329b7f09fc6df4f23882a0f62790c1a3189d3c7e01a81149e3b37ac315820105713c6e622842e9e330fc440b4f1788f210b278ac9810d293c4e25386d09a37346c3684f11858234fa6a2c0991a8936fe6df843d19b933260f386370b420b6c6644f0f873e018c0434bf18b462fc2786c003000a021a785c47b07fe338a6a7cd4f04793c261608cca9e0f026431b82dd1e0e3c160468cf31e0933ae16e8ccd092e339a602c09b0172301436d849719e633aa69ec0cf059e34f2783c2850e323c1c1884cdd89523372783c28508e21dbc36d865b046237323c0c63705ba0c5469e8719092e1e02782c2dd1e07365424b8d629e032f242648bb8972f2e7c2648b969dff023467980d7092e365277ec5390a8a344a58bcabb1c862c5a516c6231225288e5228a23031e28b277dcb1f0caa2cea6bac00d083a35d277cced508f23bde6be842c9deb027c0494ef38412097a69bc391071613dc1a2465f8062006c02f404f87ea0fa4413404d809a000402746598cb210cc32f446d88da12a419586231a6d18be26a862e9de3193c32482069b7f11c404a8dbe98b713d462d423b845608ea721c1891c8535562388d549b1f11c46c74e1982923862657c511195d39ce00e8e729ddf01b40be4def88fa37ba772c47308551e1615587150e26333c3c28ee49c670f7c1ee83511c653bb635e83269dd719343248d1319fe1aba63fc41918fd3ba620c8d9389462f5e0378d92806f00dc1b68354973b2e745eb8225045e2b2a5ebcb85178e08a456c4b9d973a2bbc1108bc697ab2f545ad85cb17ad3b9e0aa80fc9dcb033c771c2e71dc31a5476fc43d01a93b7674081b099fb193c67e4ed588f210aa1d4c4a707ce0e5c1d48e129da7055c6204e9188ee10aa67ec0a508b5257e67e80d492b702b4130495392a6257c110895a9c1b028422d4dcd850a396268fc6b51ba5334674885910ad21aaa4cdc40119a1263e29e8dcc931311f435b86431bde1ac470686ac9303122424b8d1e92d31bc43c6869692cb25a44c08989032a25924c0c18b1da925a64c78969031e26024bbced312ee06540cd899a92ef25a40cc897698df008c27e8c6e9db7273c4e2819b12f526b60cd89ac989301a4624461b8c36137a76cc03500b514b6231852c99930c5466486989daf1dfc18a4ed5831225ca769c9b9131e065c4b94d4d9a9a2fa2768c517021d3b3e28b8247021d3b360678d629d97153c3644ec987d63a1275fc1511d7d3b1e37c86d700913b160258ec38dae1be2760c38500bd3afe28b803502253af628e810e9d7700ec0864eb98ac215fa75bc03502193ad601a851702211c2631f87089d67129466c425d86060972758c1491d5f00d4756c51d02213aae01681069d53173c753c5090a5d161e2c384de9d4b01b42e04e1388be384a751c7c307ce1f02750c51d18c93a7e242867c8477088c1138adc847308ec21e82389d3b004407a4e9b808200ec1ed41a18ada068464b4e9997c215fa74bc4cd099e15fa74ac04b157f1cac36c4a739d2a29cc1168abe9d2b085c10a8a549d27169c34b43c38b460fbc1e14e918ace1642747c5b1069e0f62746c39907fa1624745c33b07713a2627984fb0ce93a1e23383eb09793a1623384268927119c1a383eb0b4e109c24987429b471a0c6d14e838076396a6f2c46d0a4e3792740c06903090d0600f84f706fe0d0273fc5b3081a183a73ec11f02462ae2657c5dd195d33f622f8cfc9cf7086c5334e7987f6132a73bc295054539d62b9817e9ce7055407c4e719ce239cc561822b14a539ce114822714f139c65b88a7304662afa737c4ff01f531e628e8c789cdb1e6c1fa87929cd711a425f44878786121c25e4e698d5e1ac43268d129c5b15447164e6388ae029c0558e6307b5399e25384bc9ccb0214731c083001d39862068e5f8c1e0f4430344d189a214ba72ec4d50b79396e08a864d0a3a1aca70fce1f097d0ea61d487449cb311c405c4e578c2a395627d862a8c2f081430c86170d59394e31585010855394628f81149c73104c65f84109c670e7c0074cbf88ea32fa695c47507212396049800e90b306042b9856d0c1520be011842a8ef334c43584771804238e239dc06701111b4623584be8c6b14bc231c7170df5105e25083b8852b20bc3bc829501de118c41886350c46129404a84170a6a1dc439d86d11b4118d631a882f052a0a24073885710ba0f14423463586460c644188295105e1de414482651a5618d46d388588c5f1374317482f852e20bc14b82950f3a0a5c3bc84a508be0a24132809511ca026c719477981de0a5c3bc89409c7737f4196477981de0a543cc80ef0ef2039c456477981de0a2414a893504ca238404a80990c46118c05c86d10ef218e471d4e4f8a5e012c726c6d70eb1392e1e8841097e30e5c1e143c597e20f146e24d8181563602724c3e5177934de69b842297e302745f84d758742128a1e2cccf0e1d036e1e280da980b02746028d749c8f1a1c3594e458312065c0ca8b2a9c87063c0c88b4e9c83140c080446388d2118a71fc099180a358a71ec489097d118e231847110e50dbe1c0836f08b5))) (q (ReplayFast.packedGroup 6 0x3ec67d383109f5f3c4c32c4f9f87ee109a3bbc2c719c91dbe3b78f9f0eed3eb63a18e849a3738fc65b848b1a353bde77b842a918719644614fab9bda1c7a7d3c4691f4d3ea667b8be89f4f1c6438f8f9f99e634247cf4f9183ca0c527c3c48b1bd935c63a787211f0d1c3e13c846905aa38ac7c882190e1d0afe16c8d0084c7193c17c8de904c635c415f490985de242278ac63705de3c527d2c4d90b2524362ff86cc91d323a46bc890c9f4700c40074fa19062206419588229f3f38f46ca4f9d83ce20f27cdc33b085d340e1fb8d029f3300ec04346ef8dde03526edc3e51bb53e5e0f3879a9e0b11a416e863701323c144c08f8d8e863e346004f9586663b5247ec2c111f93e4e22584a29f1f0a14665470f8c72027411e870f1a12333c7c74bed89162fb27c8cc750ede1ddc0468d091f1f2fb47c6c48b097d3e2e62c845a9f0f0b3c5f94d7b87ce35ea3efc5b31ed109ae13587de8cb320dc07686589f0727242514e2d80b238b27bec1a319b93dce0c38d9c9ed3193c17c8de8867b13f419e446d8c7209c42364f1188f220bc77c4f09814a0a3c0664ccd85fe1ab265ec0a500b20a3c60e4b7b96f62a3c10d8ae4985b188c49a469388f210b430e8279019e0b3c1608693086a3332349c2cf019e09e41608bf3199a1a4c38d46599e92196441b4bf184f23c425ccc47b07fe132a32cc57b0f3d14a62948658972f30b432d49c98d123c9c15d87e58aee0e823f0c39309451a4e3a086928e3b1d04371c2790cb515ee784880b1f061b8c32989c90542272438e8f710d120a1404c82d903ce0c5438c808d017a03645f8807f0af61f8460887e48af70a141d1857b0b2e07dc5a349c98e660be438e8f7108f61a24142809907460b640f383150e36346465e804513923dcc70082bb03fe05e42648077190e34da4e4c3a30b2e3df40fb8b568e3b3dc441e46e390160a1404c83a30ca627247b482a10dc60b640f3871d062a1c6438d808d0e82346406c8dcd03a23e0431688cf04622e642e68658919f2cfc0cf8b1c8fc30aec0cf8b408dc7171414283a30b2e15ec5cb83f30dc61f822bdc2850af61b8c4674f6993923c247c1868910160a1432782f90d66167438ec2d903ce0c5438e87691ed220627bec57b0fb927267c1880b0ca627241508f8b050a034435d8f791f0e02047be4f8b850a1b8c3f44f8988e610b27c3c2851ef21f9637187e493933c247c187330d7620f24cec9bb133a06644e44f8588f60d241ff838a9f07202c783884497332e642648ba09ee71a24259841909460ce423d864f05f23dcc3598f27057615cc1d04f8188e620bc7a14f7f8c6e33aa7bec08b14793c2640587fb050a3c227a7c28508e218dc16e8f4e9ef701cc0544f798d7616cc2018f778e5e132a7bac64f0d553dce32784b31a420d241ff80a909960e7c251869b07b13dc635d8d2c9c3b062456f4c3398662fea63ac63904e2196a2aac4f30aa92fbe32686b28dc70b5404c8f6b062218e404c86e30462086470e8e588dc718e404c8bef18ea1b8a7b7c27919913c0e0468cf31e053db6251806b07413dae31c84710e321c6c38587411a3208f45f7821f01713da629383f30bb52fc61f4808117e12dbe7a084a294e729cc5638b6f043629f27b3c62312713d9608a834f0a3a0f827b1c51f0225059e0b38cad02e13d8603380871ebf000c03e4f5d87c217ac1ed4f5b80ce3d5a477c32b11dd31d610b8c749eb306a47394f578062021a6e4c0251b913d5619f833d188a007c27b81709ea717843554f519c0a0bb411e4f4f8cb61dbc0468cf31b3e358a7a6c067010d3d2e1d3805502e13d2607788369e8f37ac2514f45821a043c01f851e9e8711cc2168d7d1dc93d0603881849e7f06545784f3d842a2b325fac21716e516460b881670a2e2fd22b5c56b09fa128c34685909a0f0ddc6834f3b8d120aea2b5c4fd0ad616421a6c34d00aa0e3a371c0990dc53ce626a84dd0c553cde018805a9e6b2e241168acc9e3f05a478f81709e63067c66e4f298a02008c1a2425584aa094c22d4f1b8c9e1ac2733c1ad0b2d394e22184a29bc313ec27e842e9b87135c26e85909b7b0d341c84d8f87ce399a6aac4ff020130161768c0499bb01a403e4cc182f20aea5f3c50301fd2e6e17782e311fd2ba661c8f1a91431bac5f3485d96622c6c0ca8ab48e6339cc56f40bb817620da36fc6371a8912ae729842c817702ec3db435987e2228205dc0bb107a1e7c36f84691e261d1c68c8d8f0e82355431c809d0e861d1439884a7095620641f883588dbf3c4c3a3874117de187411a8653187239dc23482731e261d1c68c8cb70e822fbc2538e1f10ba1af41188b8a8cbb0bcc60640bb81761eda246c22d15d102ee05d879e874f370c0b8433788d2129c79440bb907a1fb419b827f0dbe3c4c3a38d19013211a405d87410e8a1cc43a184a7095620641f888450c6e19741acc35906be1cf424683a68dbf3c4c3a1808d094e0e8c17a86bd0c9e3ccc35885b3081a33041f886df17360a243e64cc19e6223c219bc3370f6d21766df893c8ef71af46f04337894e194c3f68cdd1872330419b8f351e6e194c42e862b0ef636f443e4f378c3a11a43298f130e8e1d0413f865b0c6e18ac4228dbd8c96136c35e8dbc9e6b0bc478e4cdd8f3e026413f8cdd10613cce35e87329e630b8c7664eed85ea) (q (ReplayFast.packedGroup 6 0x1f6c24a859106420c8c4a28b548b232e2c5638325032e2cfa24ac22d033212541908323157912565678325156d0f0e24a83c3085e0edc5ce832317910f0e20c8bff06462f244e283c2892b08c41168495085e0edc5774495883212541918af112f60f0e6f083c2892b1b0c56743a788d60bbc68d40b781a212ec078807b00f20cec65f8265016e3a443c383b7074e088c059822713ca2b7c02e8061064a199c7a543a7892a16445468a57063e0c945368197074d164611089230332297c1928a50892b29641108a86816f034425d80f100f601e419d80b70446089c4c040b7897601ec03c849508d6026405b82ef0da10cee7208f9b020102de13d80b7008a164430e8225045210bc19d8a568b23099465f8a91151a2a2c1928e4114da164452b81970f752a461328cbf04422a442178a5d06770cec0804a919c82297c1928a510b2206643dd4495892a088c115822715222b647208bc69523089c111877113031b0c56f449584ca1254543822504422a547208a58892b10646f08771076e254c21783c39bd63232069c0bd011a020406984950785248e72082230442297c18f8325074f3904132827b064e1eec33383a68e3b02ec25d80d101e22104491882d17421b04146871c9247026442282ef1302248a246ca91177a12341188e4117b52e863f68b43919a21124a2c19715bd24f620e841b040d12362468bbc926718fc16e859f07de1a643c58d09199e2fb4260492f8d6a1cca491ce930f1602046c446d18db6346404687470da10f066e383c0890f0fbc04085a3090e0362179c2f300f60352488c4a51275234e6848ccf0da31b442458d62919b11ac04c82ed0c7e387c4c0848b18011e5631f8c008f0f11dc216476f8a9a0e3238ec4b507320ff4747871d1a4e15042c486770a020ee238ec68d0b5a1b8a387c09901b11b8e25a839907fa3e4c319469599ee109a349c4690edd195e22086568cb7260404c84690c6e3c0c7c64657888630ca295c0211ef90cde17188d281ab1a2425b82bb186632ec2268de88177035405d846909760344078880b10460b6425384bf0e9e1c8429487cd0e1e1fb465e8f1110320cdc418452985063e4216ac27105aa0c5206acee901aa034425d80bb01e235c45f486931061035606a8795077e1fea1b2c099050a34f21b1c5b31c35035606a8e771dd21e5405d865309761b1c1b283630a561d1c3a0862d127a251413c8623174214a414788cc8a530a0c29443638c6e0b74293874319e63bfc6ca869900fe1a042ce86571ece167c1b184b51685195e23486371222149a295cbe912790d9677480d5108a0d94293cbe910610d9616e84690c6e1d0c3a38cf31dfe1d0434c807f0b3a386c371808106c7188c49740d58f2a39dc77480d51e2e18747ca846906ca149c1b18f9f12890d8e7ca8f170c3a3b5419483650a021064329874706c614ac49984b507323d1a295c3f71bc9149e7ca8f170c3a206c1b2c46906ca20647cf883c86cb11a431b82dd0e861d1c67987410d32195c1b2852710790d962d0892281ab39dc774879501aa21121b1c72d08f211a41f5834706c60d9429580451e121f3a06aced506523c5c30e8479014a11a431b82dd1e5a035425f84890d2a1c743c340d588d218dc3a18747011a33cc77f87410e5a365434c807f0cb6125c2ce826501aa386c066843b008a0d941f5882c9e5b3e5440c4f2b88821074028800e96a72f1c597818d16a517de2fb8f529e4f0b14476405180a23c2278ac1ff1de93ba605d880a877f1a2417c83be9d1b16cc3664e778176034425d80f086c71cb43a0847906c537360298c1c971b02646e64423894a108a5a1c3991f260f82488c71d0e8d1e5605d880b0e1e1fb2249c9071a820f161f5891084ff02043ca40bb81d61e7c13f80eb078a12ec06885c50176208a1e2c27f078a2d0c31b8b8d1a8220b465f84931031386e1cc8e1a968702643488b429a83106425a839907fa3a3c7464b9f896a3502525cb8b173e064c59043c5908a292c13f80eb0d7a194c1e2868905e63cb432e8e010576111c32485ab040e003425581811cee07bc79543c5878a1fb2525c27f0d7a3ccc32782f50d6216cc3fd80d101160b8c5258d79810220b213fc83d04fe340e075879e97ff1b0c5c5427f84fe2ffc4224b81977a0c8c5c04bff8c6e11a478a8bff1f0e1e2a5c6cda110612d0e3fd8d79108928ee74a832c8eeb14bc19684398e4a1d521dfcdd705760e5603d8cba84ff1dd41798e0103f603ac3cf883d013209fc3f6863904e60efc41183951f5d0efe075879f04e618e404c84691f720e563a1870b05d208f213fc0eb0f3e1a2417982bb096e1ccc6eb8323064a16742b9827f1b4220c420c8f2709460e544118ee907420fd41e48b8d147607045a14395872a09fc2348fb907321d0c3a3882d017a1d0468183ef077e187421c477581d61e7c41e8fb50ff6208c25383f50ee93ed63fd84691f6a3ee2681c46904fe368441884291a0620627dccbe91f3e20c47dbccbf10313ed60678743011a0b8c6b143f987320fe46f34e8d9d1a1f82693c4df0726349a25ec48b0979121e376808d0e6a1d0c24343c5878a1fea049c1ff0125348e22780a31a4533ee1a7845a8f13167c3c48cfa9dd73bac35647078e0e1d3a6d0c4a5012a188c6d0427d84fe09f44254fb398be10ba6ebc64f1bad) (ReplayFast.packedGroup 6 0x371e5dd8bc10ba62f126d2cda51c8a390c5884da595722b640c68aa882372e2c56f811b16111d762f48d1a8e931d243ae8f34998333040074d9f8b5a379a6cac5e71a35362e070808a9b130324060845a992300447558c9101e9196e177865a89830fd426047858d06033c17387849b0b3eac1894d71886637b2325c46b097e1d3c390864a9ac70b441884ccb8502332a6a4c4031b0d350649187189a7f362c26f4d3d80820442694c15100bd346e36e86851a3d34060f382cd0625326614d8c988efb03dc612471d8e321c743be8cf30866367a672c26f19c933de5e48adf03222cc234ac27708d61a541884cc593221a8c4d04cb7850a34fa5bbc58909bd2b0e27986769027190c35847c58a2e31923cbc7970f8a011c4094a7989ee0d0a33fc3a506ba0cb2089c449049a044a0bbc56302ed044e33f8113007e116a117c3e1081d086610c8b77192e08bc10a8a78843308645618add043e2b02561c21704622b0a10cca5314ae086452e4c9796ee29d410e8a8a96ef08cc116821b16ed316e004800500b5307e2e58eb89803172475c4a859802005400c8a849803295c00b8ad28abb19cc1c0855c9713004c5c4804a97ff09bc71a4bed8b6634c47044bdb80621cea562c63f1ea129ee120820294bf2f6c53d8a5f042e2b1253dc22d042a29ea5edcadf151a086c5bc4bd194120d7c5da4ba18a0236ea330c48108fa1052315c4f50cc218aa5cec39d07c1205e005800d01111e262ec8361102d0fa61f4878897133b0c3ad4b0d98be03fc27c838e95cb0bec6d38c0d08b22f7c0714abf89ca0d7c0268abf065928365ac8b0d0246048408c8bd1141a29c45724b818c2a08125b8c4e30a1a0d842e9852e96db057c5b0c0c500b52bbe0368184959f364c7074acd8d1234a46874ac980ce016c77a800e830715d40c14ab7956e2b0c5bb822116e12ade55b8add041e2e2255bc20d1e792a6e2348426952b0bd432786b908ee3522548c47d09952a0e2b6856905752a061ec83dd06a2021a53fc4850cf129f63188e910c5529c600e8c6a94ab295410f8acc94a3147c6fa4a35861209e446c423f8c7e08fa499c57502fd24c620c841b0c61249616d8da4923b0b4c68048e78d121aaa3b4c2470ed1236e1af832c91a30abc2e04795834a35523b4c14102191d2653e8a81045e2952382c6430d6a3762325c2770621176e2b68c968b3f026c7b58310859f01d403d8e3081af033c16780d6886f0b7421b44bd8a8e14ec689443799e6023421b443581b2035c21a84bc8aef189c23b8c1e8847117c21145278c963742292c5e518b5125e2bb8f40890f12d46c243bf869e0f82131c6150c61036e0678cf3011a1a0c77140d3813a1e5205bc06d1f3100de05b80eb017600dc34484971082202c41e80d3173e10644188be90e9e1c8415f83bf01d6202c13387ec81a720f40f38643090a12dc344882d07de036c2ce84870e92034c3b487ed0bb6029417c829304c61494130867b0a3a1e0c72e8e26890f2fa47428f2d1061034e04e80d30e85036e1f786891bae37a43f682c9013a121c06980810b4610c43a180db0916130224bc0370d1202dc07580bb0926210432186b51ba6376435687330b3a0b2440587ed105a1f3404e81e5020a020406c87050dd9124e2d986e2806f02dc07580bb0926211425d86c9092e2104242880b0a4e029432382931ab219e427a80371c4e18c412f84db0836137434587770b762e7c7ce8b6d0b4224c201bc0a508323b5403d80cd1f3a07dc4d1845b0a2600dc1c98b9e8a4f23447ca807b0fda1f7446d8818878734bc1e1449789761b2406883bb1082121424b80a50c8e0a4c6ac867909ea202c2938e2704be16fc7ce877716da167c41e4777829607e2293c3bb0d9238e403d808b0b7e07dc7ce8a3516da0ef45b04497901620f449987ec8927211405d8841016e121429380eb092e124c0528647052635646ec86790a6e1504713825f022200d40664527816e03ac25d86c7092e149c422472d8a8219ea293c0b701d6124c293874f0e421cb416e807b0eed1cb605b80eb1015124e14980a5090a3b547ca832900f603346a08045105a124c764881889271d1c3a7872d0e42124c16e87778fba0b1c0f083128927241c24984671989125e3bb88d1108910de06b80d9092e10da468ca510e86149a3bbcf9500f623443bb8d411059234648e892511a2239c46dc267058e119c715477791b629443a18a7109121fb43ee82670eed29c6743881894a334bc3f648db91b6241c2498d2f1f59237617782e911b926061a5838892f70ecc215494585422e2a179c54f0cf902de05b84bb01a20bcc0784923811a33cc34b8699092e3b7a3bfc5030c611c7616e87190e3e1dfc6798d091c7a10da2c8c26719c91256322867c87871d0c26040b78f3e02dc42243a7844e2a3205bc71d09760344078807b016e1f741d383c308d632dc68c87470a4d0e9e1d383c3812a20c21d3c3a707862a3452b83250452083c5368a8b14ea065c30a8a87091b13ec31843c3844a08341108a5d14be294c192861514a218c40cc84fb14b10e9e03c807b1c821dc41d38a8d063e0bbc54143a7844a2a5454d8199064a29c205bc0d1097603c403c807b197e0cec05b83a71d220ecc1e18b81091a0c8c564822d14fd0f0e40c83f710790e9e03d8079067602ec25d83a70786)))) (q (q (ReplayFast.packedGroup 6 0x3840788de31e99305e070831b12e603c40fc816102c6305c60e80391e99305e60b8689063607dc03d89731b1612d46c9831b01c23c34078868903f205840b18d8b096a348c0668447121a239a60bcc1701c20c6c4b98c031b16019c0fb807b082a2a04250890d0d55305e18d81f71b1612d4353807b1b2525ce18d80e11b16019c60b84c518620c0c39783d512e530c660b847308fa1314070806700920c6c0fc815702c207dc6c58973033e128415e8a5d986208963a4823b0442089452e4c1781c2019c0438039007a0c6c0fc815703ee362c25a845b0a26300c0cf8a63060a095461284f50431298e25a845b0d42305c1e584ca92ff25fc1b7cd3b06dd25fe1ec84c91ee90e0635384a286df1a8c265404998ee328c531804912fe072c4c3404994c616740248381063607e40fb8d8b096a03840338087150200f401c807b09460dbc158868b0d1a263c29f8df3192d2bee2878c9086df0bfc181864f182e0dbc262841494c70e0418d81f901c2019c02481611b16298c69d89731352089c4ae404998ee0e0418d81f902c2058c08b81f7030e328c6c580e1073e0f54043802720060124531cb87044e2a22024c04913d6072c4f8404989da004474e86f90dae298c0e58b1d14ce02cc0244a6395f6089c5315003863607dc0d68b2b160a072c5e24c778636067c0fb4c0398060bfa1c0c0e10636362c25a81f703f2055c6518a9f0702019c4b8819f00f62aa44b98bd703962b6a4b9c4b515021444251856f18ed0e066518a9f01c234ec56d8381010e01b40e58aa887030c6c30081f91b1625cc4b890030aa60e041ff806318422b7a801c31b0c0207dc7ff84c915bd4006323864306093ffe03d84149ffb0acc2514fed83ce20ca7f4c35b1bed3f1e422880b0f6e350616e8d40865f0d7c1974f9f8bea399a79ec06707a23cf23a8c4e30a1212b43a8852e8e3b17bc725445985ba1c72089c45902252b3617d8acc957f004c55f4df7803237da7a3c0191e8d37463278dd08cff13ac33f421d894e0872198c4f106613b4e3218fec9d9f159c7e34d9f873a367a737c14f1d9d18ae308862a97af12745eb4e37803a3fa25b7c1a91da51f960d78e6e80e301c43f24ac58ae62dba04ec09d1589119e2338f9e84fb09e413e433180320cc2634ce37022a00fc6344fd382a232c271dcfd30c61149e34585269bef13c471d875a9a57008c63783b71a5637da7fdc4ed01e93e3626a8f8c90530f9c4144e6d9cda1e6249cc09512713fe637b8ff789da3a722b2c5650d2d39c632186b511cd34161698d049bff190c35a8da89a8711d46854c1b96622d540c68bc8956f0bf46a14a5589020a5c6ff421d88be306a109cab71ce2084c10e8a549feb199c52f4ff388fa1afc3a64ff184ee358a538c15d14e1126e24f849b08b52f862b084ed0afa2f8474e4fef859a23fa797c58b1e5d32ae27a8caa9fdb11f435b86749fd706747734fe982b22f9a711c09b1c453f9e5f386749ebf019c7af873a9fcb153c3034fe393ca048454f4e319c62060426e8206847307f411c4f6784de2472661c1e70c3d320e1388f6680b7320c661805a9fc3128c1d68d9c9fbf09dc6a042f38c8e0a441794e058c8e153c148867c9a730a146644cef85ea193c14686b91fa21ab2310cf5319dd08fe04e8e05047d0bce23e86bf05e5187e69c869689a3188430f84d09a2b09dc68a4fdd85fa3c6a528cc6914a13f6e3ea83f10fa53f661c284149faf019c5404eb582a23ad2701c6450c82183c701860c9fab2f843ad48db8026236a7e9c4770cf93f463218481097a19f27e7c11502dd384632188131c221ab268dc6431a363a7a6afc0471abd3f3625b8ebd1e8a127c6e94fcb8802379a7d9c7631f653f262058d9a9f8f13cc2ee85929f8b159c2f185949f872a040454d078766341a7e0c4f71b753efe2e9865506c204f42994fbd88b6093c7b143af80460ebc6ce4fbb830e3eb27dcc6030d993ed60c380f89f5f061c3b24fad89f2313a7d2c187003a03e27cdc1871ce5030e01980c300b534960a58d249dcf00747734f9588aa19d27c8c6750c8e19041034f8d89ba18c27c3c1530ced3dae26e85989ecf026c7b54f5385ba248a7a8cef9067d3d2e2408647052237fa7a3c4f1065e37f66fe875a9e8311d40304f3d8076022279acd8108b535463218d509593121432186b51a3619d2492c03100362b2231bc63712493cce35b8f118c86369a781c6750cf2263c14e43918aa60e4271fc5130ab1358e7d482c11ac51e0604a8e3e8ae302641428780874315c41d04eff89a6144431886749dd31204690439189020e4246dc4e511b5114634482fb05750dce228844508ae112c289816306e61562771c6370d312fbe0878ebd17dd35062d08d41057d3b7e05d86589d97346c3024ec9979a2cc4761c1cb16113a4e6638ecb0cf535866b084be9d0f1a742514e858582225273bc7a90cb220023f5c27904ce1faa721c06f0111188e4598623115538e607b8d12910f0b6416982cd110d2f9625b869b17ca37b42514cfd896e33f271ac0a3184538ae2698fa4945b21043118830923728b448d40a1814a028417f4d23813e348a6f6c56f07920e826f2c60303ed378620181f692d325a406c4dd9856630ca6ebc46f17fd374639989331cea1aaa655c5590aae191c6554dc79b8e2fac5db85c71771) (q (ReplayFast.packedGroup 6 0x144050828f0ca6362c1e584b5094618b44e9428f9b1602841e580e106360a3c0f981f90806100407883fd05f218ca1fec0e10636362c050828f03f2100c078849f079e34ec02484b50606300c34386851b120ff45f68a6b0a450ff607880a514ba134c6328ef2851f038452e828f02a604fc1fe84470892097c1588c0687fb0a3c02480e1014234ec6c583cf1b6a127c18d83fd060633f468980f101ee37821fec28f02a6012407080a11a76362c1e78db506360e4c07b81f7080603c40528c3101e10dbe3298c2d0176188a147cd8b01420f3c024836f051e1a940b6825904b6126a147c36f0092038405080510ca60c6c26280f1051e11e40b682510c5a084a1b7c0a101c23c3418d8d8b00620dbc06380e11b160c6c78680a100620dbc0528b6d18610dbe07883ff00b9035e47382fe80a3362c05083cf01c234ec1f180491e1a0c6c03f805108c21aac473849f05fe035c20180ed07fe1314531836f03ee07e4352825900ba36d471c816c81af127c0788d5919fa11e44598809106a0ff43a1808d01ae1fe2230c0511b1602841e584b5089a30521fece1312750f562308d3480a30c6c07083d500a240043da405181c20c6c18183051b1602841e58049096a0ff402880f1080613140fb81f90946113c3a4825104823d6c3bec1a902d901461fe83d501c20c6c1828d8b01420f2c1e78d3b009212d46ac80a5116a1df422d841913a2168402888b08efb362c25a8c2e87fb0f54070831b060a0c0c6c580a1079e012425a849f05620ff40528d89182e126a1fec30501e21314352867d0f690f56070831b06060c146c580a107960f3c69d80491e1a12d41ea84191ffa128c15883fd01e2100c23983ff03ee07e46da86a51642116c057825900ba1df40b64b2185924004404879d10863f7c41d46a58492092c24d43fd814a11e424d824b18610f561ea805181c20c6c1828d8b0142100c07880a50092356418185fb1e1a10041fe833f07960f3c69d84b50c6607cc6da828f0d4a0144784808702aa18b42838b208c67038418d8305014a0c0c6c584b503da197c31980cd0d4b11042238a8b094518ce070831b060a02941818241049603243a443d581c20c6c1828303014201240fb81f907aa03c426280671eb606a47cc808702da00e4120824b0e910f56070831b03ee0c1405080ed1ffe0c6c65e81f8853f01ec0fb41a18342379a050c0490636362c070829f07aa3ddc07880a11bce120c0d0cce3073e3d5a050c0e10636012414f83d518ee29747868d8b01421154601864f0d4a11ec319839d1df23d44698862d034207dc0fc80f71b86141a0d0c0e1053e028418d8c0314ba3bc402483d50d4a18140d082bc8143038418d8049053e0f5452e8d8b0d56239c250868518120bfc05083d9069e344c6e786051e5e13fc27d81f3051e084a6e7c1f9051e097c0a48dce98ef400454888e701e2356417f43d5853e012418d8d8b01c216cc35481f918ee03c42da83d505363a7a2dac48300b2338a1eac0e1063631dc0788d8b053e16cc0fb8f0d07aa01ec77c43d58636362c14f85b303ee01ec14f8f0f05f20c6c6c585b303ee038463b80f103f216d435385b707aa012478684b51ea23caa6e1c1a11b86081c15e4f2b8946349c49e80f7057a18b40d085069e1f038418d8c7701e2362c14f85b303f21a9c1ea8f0d096a0bfc713c0671e56128a691c80f07ea205263bcd8b053e1a9c1ea84b5099630be22084a288f7115435483d8853f0384024831b1b160c0c182829f18ee03c46cd8a91099611ec2248447088a110478684b50c5a149c5458c2f09462e7c6c98f99073a0cfc29184df1b3a06b40d4850695170ac45454c97896a112c1e984a284ab12d412a849d07b131de070831b060a029414f8d8b0606012463b8f5b0562094478684b5019a11040338b9f1b2601f40d681a90c0a05b40fc4c7781c20c6c182829f182e0294618cf5b0199305e05280e1088e2a2e12f8a6b80ce3e6214fc0e106360c1418182410492092c14f80f101920a3c0f9874980f63c340338f31010e0af401e849a853f0c6c07080ed1522366c14f42878e823464143429f860a090431682a702a6086211dc2ff1eea0c0a024cd8b009217a430080e104760e647eb423b81c2362c18d80490bea18042ff85e918ee30c411d85410a6e40045488a6b01e20bfc1498a7e847703846c5831b009218042ff85e90bea31dc6188c171e1a31ac10c822504820a7a112c749044a08ec52b8229151530c6070831b009218b43ae830318620c1263bcf0d096a10646cd80f11df23c5c2418fcb0c563c3a618c0490bd217fc30085f519460c6c6c580e10a8214dc8008a9114d603c4713866b014a097a60ec4a11fad305e2a785390a8a18b453582ff06063bf47ba4a6b96422a041ce8a6a964301b403783930af229ae5f684df0a4e0c1252ec00b001a021a4bfc36f073e021a4b9ca6b13ea02cc590436f807200f43978a6280930c6c0fc816102c6362c07089730882113c225849d093e0334078804905fe25fc181404981c20c6c4b9844103f205840b1844f019a03c424e844b089a362c024830506de0f6426488e6809325cc24f831b03ee067c15e81f902c21064024815714ba1524713822494bb106452e497380920c6c0fc815702c203844b980f1183a305c1828cbd1be6089260ec31b03f2) (ReplayFast.packedGroup 6 0x4d45e1484d84fa09dc13a884c96db11ac6b04b6184fa23625a2c011162f00b42868e4e95771114223852295632cb40e28a2a90bb21745588e1d16a92ac65be818b15792a8e6d28b171546062c0cc8ab095472aec0c98aa2962f3694722819b162d2c860ad8c40959f11147ca48af97be381c1ed41698c0e30f40b443d589520f52349c60b0a22183a2a5c6930a9522464488b9b05ca22ba514cacf145204ec4eb4acf824604844ee4a9b89f213fc72f4a8b803a3552448cb9b112129e60bf817d09aa311a531c5670bba327252ec503189d27462698d968aaf13e42ab46118d0a184435949af8a3e32c2041c083183126ae15b8c9305751f263e483f50f811ab632186ac910f335c151485581463732425c4a10d4e0f82185cb83168a0c2c5c74337910e0cdc16f82e9111d0cde19b88889093212c424828104da21524c5c44d159d261e24086430d6a359a4c2c6c11bf607c4701867c93070a5c4c7867692ff0bec700496980620f4445b48bb8b8e3ae245bc06d0111212e45b884b1092213245bc8bb116e09cc46048bb84de212445d48a385b60b6445149638d6617b435640f589ce04d407a48d1926219d230dc8d10c35255623b845a923f0514750491189423a2a3bcc6850d0e33fc3bc472f8e5e27aa45ec10b04c122d623b88b50c4e19d245cc817181122d627b84f51a1522ce003805e9163075c58448ab81be0bfa453c64308fa37bc44fc4f50cf9224e45c81fd11791cbe3978b0289570b34449447388e612aa44cc67b14e20892445cc79161121fe62f880d8a0629f23fcc1c903a22c1a3bfcaf703ae2d423a4c12916991cbe09a8a9e8c6b1a0c168831119ce35c438f420b883610741578241041518ce06280608bf300242e045598836382a24dc9af084226aa249c143196111b620d84190efd056600e815916c1118639487610eb23a5c2974449887214ba104c987093e106c20e820905760af41038241130a088c4aa42098836107410489871306085c4aa43fd8b8a07e21fdc4e7023e143429743598bce392a18ec4f30be6156214fc02314f10a0e2f185670b79095617d86c684a700a402541a1803610740338fa2812f025c4ba819312c5025e0cd818f131501be2208e5280a31424008813506c2012631a80f4807301446c5831b007201241fc85ed053d01266c580390092038418d806f01e23d6c785406f9b1600e41a480510092038478684b5063603b4241806f0796180c615825500b20e3c04b8c7f068a140464c86cc812f4004610406f890616d418e81a0807301440708d8b096a0c6c04b806f097603c401c9001090a094c12a83590506126c1eb8fd685070144070831b0072400404b806f097603c42428d8b04a612d4251844b05060d6422483d38bda1b221acc60308290a0e35186b51e45095622780a51d0e0c12129c4b5093a328201cc097063601bc25d80510d8e03847868097063601bc25d80f11df201446c584b503be0b2435086a30d3a094c3018449093a0e7c1e980870072116c22e825500fa07b414182f9108202ec74283fa8507210405d83fb05060c5438f8d0915360d643d64283850609c443f42558592095405d83fb06261c7c6848be911550fee05d889a84ab244425f874f0e420c4c404425380a20c6c04b806f09761b3204bc0511b160c6c12980970d8e1b3434e8492812f362c1cc8051063603841fd80970d8a17b47eb42538636094c7f9829e84a7038418d805104aa094c181425581c20c6c078900104aa0a4c0528a8b01c20c6c0788d8b0732014478684b507fa389c18e43fd85f20c6c6c580510dc61b2212ac0e10636014418282538d6a0a7a037c0511b1612d418d80e100de0c1435086a30d3a325c04b80f104a620d435a8485082a0f6424e839f193d094e070831b00de0c1404b872f0ca6207c1fe8edf1116229c2368898812f362c028869d192e1a8c07084c907b212744bf406f8c661184037805105f20c6c362863308c201bc0708f0d012e3d0c316409788c201442f685f9012e18cc26384c9009203847868d8b04a63d0c19f42538a4e12d42838fd7093a0e7c1ce83d3010e00e45fe40978c66118403780510992038418d8d8b012e17b460e846100a2362c18d80e11e1a18cc03780970bda132425a8c9707b212740d48d9c812f0be4362406f81c23c340768051098e132417c80490636362c164807f0d7e40040fc82910cf6095404b845704a602a4036806f057a0f64340859d0e921fe434b880c8ff31e2c66780d90f511d263a4883d04ee3f1a3a4c84712d221f212ac2f91b1612d43a48c9704aa116c498877d89a613542dd474981c22a2a230c63305f20144070831b01e21b1c24282930e9109566c580e1192e118412a825e8e9302940708c3087fb0ff448f46338c6620da397c0e11e1a0c6c77c8f4301e118ce02880e106360c0c34e86a3180601247868d8b0d761cbc26480ed03ee07e42308dab0efa12d41248067010e2a0401e8d5288c33e640378449992e0f621fecedf113d028640f87b11dbe20d2028c0e10636014418280a11a760bfc473844d0d12362c1e584b509450146028828f81c23d32028c28f1b1612d405083cb00a2038418d80491a7608ec20181f703f2128c226844f098a00ec0188749035209040b6405181420a3c6c583cb096a01441b7c41909450146070805106de))) (q (ReplayFast.packedGroup 6 0x2512041c0e7010602b469a82fd1841020e20a80e501ce020c05580851c96342c357864d0d0e04545778ec881572eac0718ce5149202ac2db811503a62c22041c34901c2037c52482731fda0b7c5e68083173a07440c28b3085bf0b241a489c1138a1aa46908c7f08ba0dd44a088e110ee24d464c827108422ed2139c8d7122a2184139894484ff20cc2088bbd009e207a05ec8ff05be238a050c6ef05da02845cb827f017a0c0c1ea44ab813219641428f7f10490c0e18182d917550f5669680ed07aa0bcc70143d581da1e7404c888f101102f60768d2d10be0c0c5d583d5080602f21eacd8709561e3c3d38cb70f7109fe5cb80a11a5a03b42e28f790116292419e80bd07aa0bcc13f80810fea332c3e143d58f261fcc2c740bd8f1e02f4179806114121eac02387a0817b022c524878f0f5a1ebc3da87a70f560a141668b8b17560c441238719161202f40eb8dda867b1ea40408802860f21241528b8a8143028470780f10e0a20145cb8d5910a61d745aa42f591862322176c2ed0dde0bd447b80ef0ca617144488bab060e38a41468b8b01d6305c18d8617022e35846fa854f0c3a11dc5e18f55176a207c47780cf09ca0cf406d86830e6e0f546548d450dd21bc431d863d0e261e346c6856505590f5643483d510e50cf649b832b12410bd607782ed112222b447980cf01d6305c43a86df1d9a250c37486f10d061c4c3c68d9685db03bc37782f501d61534176840d0ef6153c14b81f1130a39fc23b833d10622ed440a832b103d1dee0308a090f32205402387c685db190c2d9877b10261a1434382c906320c6c60b82ed0c2e153c4c18dd51cfe11dc246461780c2282409b87c68a9b190c67a8e290a9a120452a831906422f0c7e6861716aa2c245bc812311250bd607782f491bf020440e42f581d61ec443a88f305ea237c4a042f585ea0b8c5d548df8cb2237a447c65911d1217e44e888f06060b945d547f39f1e3b7c3f9479d90be196443147938f3a19643c9492983922c22479c8f30cb223ea43ac87510d91b7e76f892911e61b7c436488b836606dc0dc888a972f0cdc5cb4e399dbe207a377c6ef01da20da47bc0ef0f611bbe7a486ee91bf237c170827305d923be47788f68ddf202c3db82d90ff6033c3cf80991f3a1bba1f6c3ed081e2ef2701c06114121e4670187909c5f2e2c56f811b02623ac450448758cb221d2707c3031c1d329626b8ca48d1f15d43474e2d830e07da6fec4d71ed50bb617683191bf9389e0e38b1085db2e2c18f8b7e81a70bb40694e1d945a2f3a707c8911755382e1b080b49c071ef402387fe9bfb0c8c5d54d9f8726367a6fac6c11c09235617282eb11a937b60f786c1064d22f616982cd11a9194632888bc9b9f18e404d8dce910b0b6c4424de783ce1eca6f0c11915bd355607b8d549b9f0b4c11e488b979a222c5244dcd9dfa151467f86b29b8719545a6485383ca1f1a428c8510656214a5cbc2ff175520fe0f3883e84e318e41388b9696ef2ddc1dc4d9f9c5e0aea3a8c5c70ea108fe176823e9aa31ad47654d1b9aba2022648c11d1921341e24e8dec84d709e4135484d8612213245dc4e3117521261848848865f13941974113889e044a5b8c12916e103d600880f4914f1adc453467f802619fa3b4c03b0ed133ee0118d0697af10046cf449989322f5a2cfc2790b3d333635a8d1a8f0311943c04cc38d6a3542506c117141915ee058857a939312744e44b7585b63fba57ccaf9146e075c5ba40a38146116a63cc7651dc926063448d6f1b263da249fc649199916b62d6817b18f112d625a865119f5223649f8cc312851cb61248e3e8ccf11dc313872c8aef0b4c446405b8832016a202c81717ed0cce23e8c0b080a0ccc21486250cce26042bb4bed89722fb269fc5b31a3d2fb63238bec87af00f41eb88b68aef10642bb83931a7d36d6323847705223a4a6d2cc530b25330e3418cc29b2f0ab40dc86969ae3120c71645338a6639340264d6785021c8a6b0c2911bf52fb65f68d6e84bf34f412f4c0984de302269ec45b0a3e34f263ec67918fa19f2446c2db1119330e2d082db1985338635d874c907716cc670458f8f6a20ec35d8f79011620ac0408a488b0f163c2c34d5d83ce20ea6aac4d30a8a3c7a6a9cbab061a2e2a3edc1e10fb5325e0f68c9692b7193c17e895a9a6b193c17e8d0a9a231abc3438aee99ab33546874d0b8d9a1ac2675ca2f1a222c423bfc77f145d339670786b099ab0bec707409f8526121435a8643096e153433586dd1aa2106c04f820299a32e3c0d8409f8016027c6fa4ccf98ba06c264ec4db193932866898dd2993f335424f8512993b13742de4c9984de35745ff4c978b1615143074c93813233aa5f6cbed08b531e61ce857898ef190c7448cd098d7128415c4c478cee19043184c318a2219f214fc60f053e0ee23bcc7791dd5305e60b8b5506362eaa60bc31f182d30be4998dd298430f440714a7f8526191c53f4c1d85fa1de465a4c17864a2d225bbc58316ed19ee27c85030cf53056624885c98130b5c235831118123392491c2ef0b42248a604c4891f55262e344898a930b153c4c2498b89720bec6d4898b1819301e0388ffc94a3096412d8a509807093c1268a5097fb37cc7c44bed807a112c2518c971c850cc66fe83309737081c10c4b8f804231aa5beca0915be) (q (ReplayFast.packedGroup 6 0x2d54074817b0806022c0e08a4882f70bcc6cd8c970d2618b42938d9e82133de40844179861234b407489c1138a05e42c58585034e2cc40bd830505e6074c262840314a2022c135cb0904b7072452441d39b36074a043cb3116aa34b40768adf00e601dc6dd8a85176a347437c86d7036e29240458dab010e100c5048027177a0d74025417b81da1ccc3448d310bee2a4418341799a5a27044e281791f0205ec17981d38c5a38720bdcb3111162d520bcc2b302f205ec60384031b362a442658c970c161a4c223862d0c35042e07482a903da07c4135825b03a62f242fd8a830b32366c54884fb0215074e1808b3103a63d84524426b83da34b4074825b175609ac5e485fb0bc617d45418599177a30345e184fd11460d6c5da426b97560c0459882bb0d12228c135819104fd0c064e089c5056301a45fd427f95be31141ed426b85b2221212dc1ed055227044e280391bb2292459881d31792178c114c1d11799074e0e9819104b62b7a0e9c065022e05dc0e4870316121bdc0a5813f02922f0c56f8a0909c63a72084c6891f0502be41b80ef015e2d54041883701d203b40848b990116292419e8f971bce074c3998f4b095635720e9c0e91732022c524833d1bce03b47cb89c1138a0e7434484a300e2272415e82c9090e35742bd859f0fc504260578b55010620dc084822907da03a407689c1138a074c23e8a910c8e0a4433c867d09ea14f41358a4907961f82135c4f5138227143f089c5073e341c12cc1c5179908a63998b5501d203b47cb883f1bce09dc7838b8b0522346a084c3ed015e2d54041883701d203b44e089c50212130c34484a307e60dd40e9c7a91a361e742bd880082130fb4041883701d203b44e089c5073a1a24251839107e502be41b80e901de04242b28109010620dc07781f7030e09ac11a83010e6603a407689c1138a09645d582b109461a2c34680af14923c346d581d3178608a45e88909112d08a65c58c451afa2b7c1148bce83a7263c5fe8df30217246c5e740af87da07dc0c3823506021ccc4e089c500fe1ffc05781d3188a3f046d8856b15be2f0c504816d179203d408586fb0b761b3c2568bcc83a7074c13f42b181de07dc250819f0575096607781f7030e08d41808b8b1382271401c8a490ffe09641584109810620dc07781f7030e09ac11a830117161ccc07480ed02122e642df808b179a29241e389c1138a301c1eac1d11661042607781f7030e08d41808b8b01d203b408483c7975609dc16c8846821303bc0fb8187046a0c045c589c1138a00e452481090563128c7fe82b116622de412d820f15bd096e09f8928821300e452481f7030e08d41808b8b01da0964084847d0c8e19f43bb83d5161109660fb818707da00e40578a49046a0c0407689c1138a15dc6228fc1178636c4504816d06c2096c12c8bbd098a0f1c22d457783ee0f5413fcb090eee052413f43db82aa055c13f410984f221aa057c23506022e2c08b8003004e02bc08483511612010c0b1815517862b7c6bb86ff0dea1d6c5da82291afa2f3a135c083106e0f6c07484c304d615965cc854d81160cf452444c3860a2eac46e888905d62272135c3ed010620dc07480ed1382271434484a304d60fce34483f284d70dd41508b8b04d623621edc0e901da27044e2839d0d12128c1ed8b991392301c15e8307090f374c2a98ed30742003464a43db93822714074839d0d12128c1f683db07e71abc6d383c9088e132a1edc3ed01d20e7418480ed13820e421eac1c9033e2cc21cec309060a2eac16c857687230c1c1baca912002121a183c309054228d45c5430386ae1032180c15f02a605840a38a0915be2f0c58484e70a1a324216fc4651a2902861e88c2881070284074808284df06f458440bd830e01f2041c08301420b7c5aa80bd06020c0c05ec0bd01ce02b452480e501c620140de826f0f310b7e050808305be0c0c180cb7506010c0e073891911d60b94180c0e117550bb600d8f3685bf028404181df017a039c0568a4901ca038c16488050fee1e6441c86830c3e075c137cb09048e09dc5c540838142020c07382de8107020c05080e7100a09bc07088bd175509be07280e704de2d5452481bd111607145848b31179a17e46ab426f84de207c40a82ed081a392441342ed949216cc5e681d103ae2cc4584849707c20d447b2426f900a17141ab87e70f3209bc5c582ed022e15440a3815f02a62f0c5848a0915be139c5a242ed93820c1c17686430902130a176c7e70f8e04343a5427f97a22f0a041c0a101d2020a125c57515dd020e13f80a11066092c5de82ed0692039c402808316ea2eac0708a49181e0f6c1ce84970b762cc428e892885db0bb440f40bd81ce02f2176c3f31a4509ce1f9881e8497105404180e7138202f405680e50496191c3308d20849702f420a8349138a245c7f68b7506262eac38c8cf304e60bb431b82851716092c63f89371b7e2092176c88d11f509ce42d8da310f102f61808bab11aa02f2041c083106502ae08b816102be054c0a38bc314122b7c58484e71d3a118c1fd408381ce039404180ab177a39b416f881f177a0fcc40287e71a463fb4137834916aa2e2c0fc815f072102ae0418643138210543308d21015a037c06e80aa810703940738083177a09cc16fc2fd1756201416687f684e739b44028835050a) (ReplayFast.packedGroup 6 0x4ac097811917162f0c5848ebf04b3090c52f411580363b02054cbc916aa2b7c0cb802b00ca02a41ab8259177a175c1b48bb50682183c3ec8bc915be2d540cb80a906ae2ef41b48bb50682183c3e4805506da0df42eb81b106f629240de836b1612303c28e81150ae632e43998edc86f72d540cb8bbd06d22ed41a08bc30bae006c4e089c506d60dec5e684991d4a3d6c731845b0a32262c65c437b832e1d421b4c3a51bed09661ab819709da0de41c28bb517861d6c2ea86fb0d9e1c5c29784cf0af902a65e48b5515be065c0548bbd0bae07ac307837483d713b41a08bb50eb60e9407ec6fb0d9e1602054c4bb082a103400d8b550152181c2d881eb14922d540de8b09196205341b440a98bce2f340df8b09006a34a2015c02b01fa02a207cc11701f103f60d480211e6201f45988067149203f449441778eca2ed207ec1a9004201f4004813f01fa134c08840a9805601945aa8a09179202a45e185d504b22ef43078177071a372423a8ce306d720a4410425996aa0d6452481b7166201a40d1859b04b10d665aa802100ce01f40d18b3103662c2479e81b9179907ae730841481532d5427c80a903d629240db8f21166107ae0338bc916aa2ef42eb802100fa068c598883d16aa182c48f817b83662c220bbcc4504fe2ed41d2880e81532d5425d80a8815706e459840a98152292401081b71efa2cc2054c359179a06fc5848517028a3192015ca091792019456f801109da00ac5aa812d032e3fdc37c86fb0dae1c5c055835704a629240548bc30baa3aa41fd8bcd16123cf4307883c815300440cb812d1fee1be436b835704a62924033872909da12ec4e28177177a175c33f804b009a07ac5da802d01620c2401184f706d62c246568345015203c40708c7f049e354a0bbc011032e04b47fb86f90dae0d5c1298a4909760d645e685cb032e04b45f040ab94122f2456f806500562d540cb812d1fee1bec38b86f90dae1ca42768011097602ac0bd8bc30baa05dc5e882531d520fec5248bcd1e7a2c220bbcb55004605dc59881b1036e36e4524417780d22d544e089c5082a10343038e5f079217045248ffd02ed0da65c583a715bd05ee56f8b55025a2f240cb8ff70df21ca40558b5500ca12ec20a85e7179a06fc58481c514921f140a78113874e2e2a055cb5517922ef433f8bb51f822f0c307878880572b7c5e489c1138a00ac0c3819105622cc2015cadf09da282425d89c1138a02ac5de81131fee00ac37d8cfb00461b3c38b8bc31e622cc40bd835706d200bc5e685ef0e3a104452483c9039207345848bab0a3a1dcc251884b0b7505ee5de84bb082a17145fc411395be28244e089c5022e2df408e81310c022c245c58411082a145c2ae8113069213d422d402f8b8e3a9a015cbb5177a12ec50484ed0eb61bec38b837b082a0d5c7a38e130e86117c4df89c302f62f0c5c4802b005200bc524873d0e3a142c5e685c70a5d05ee5c48029005a05ea1bdc5c50c0217bc5e18bcd06be3a9a055cadf141227044e283e309862ed401180ab022e2df408e81311f820dec1b58b09171634dc28b811318fe13d61278f4481570f8c50480111fee1be437d86d70e2e13d426984f70a022f0c5e783610ba62dc47df804b16122e2c01380ab022113d60118a091b760d141ab84750096009c014802d14922c246518ce30e75130e56f84ed141227044e2835d074a19fc6fb8729022e2df408e81310ec22c245c58c010a2e2f3408985e91da20444121804119562bca256c1b70366292458481431d4112ae2b6859880db01b45fd4487803a1e521f9c4ff03563b9a1f6c5e11c950f6e38e826b9d6209aa1e3cc6514910e7e1ad832c873b050c757437586ea0fd478c4391830e165a1bac82107ee203a183c4fd1b7509fe1b0835d17863f045da41d38b2a15b442e417b9492328c584410994122b7c5be811d09e6349458440af823e2f0a041c35702c605241bc8bc316122ef42e983fa80cb20dc07680af021234b40308a0900ca020c5aa827f0f760784076817a810f27044e282b11835020e07781f280cb20dc07680af010604246968061141201945aa827f03a6162c0d387e51a5a03b40308a0916aa09fc074808684ff27044e2812d024204dc09d8adf16122e2c5e18ed10a2e13e4126824f0ab611f469e41d3810620dc057810900ca2d540e981a3166206dc524827f055303a4045427f9a5a100c72f8a9b15221a4c2ad41d397922d540c380ed1a5a01845048adf03623fdc37c872901da34b40308a09138227140748f811bba2ed433f8bbd0806022c6038a4902ef07045d54065835a07bc0768d2d00c201940d48a0901da2b7c5be81310c022e2c54882a680cb067c0d48bc91662061c0768d2d00c228241548adf1fee01cc379870102ee019452480e900723e645d581c7161105e60db8a48821303b4084817902f703bc701417981de2e64074854c821304245aa81e50f99042607781f8815f20dc0418109015d042e0338a48821303a4085810902f203bc2a687d10806132c2228d9902f616642a284ff0c1a32ec42e417b983622bc3054179821227044e282b10212042c5aa80e9166205e460d877110b905e644587a30faa0bcc32c87da8213042407480ef0a9a100c54881d28213042c07489c1138a05e4084839d05e605ec2c58f1d179e3e24516417b9756))))) (q (q (q (ReplayFast.packedGroup 6 0x190c70641079892005a07ec5111fa5021e00b804b010e061c5458c14810f2d5400b804b010e03f459887e5028605ea07ec087002e121c025408780fa2ef400b8b5500020e8c56f8087178604bc065c3b71fd22ed2043cadf16aa021c52480cb04dd021e5aa8bcd002e012c00083a3010e2c2408c83b718922ed45988df706ae041a043c065009501f60e9801680cb05443e24017810e2f2400b807d0c1e2d545e185d501f9005e03e8065009600041d183b3002e08a65aa839d161206cc5988179834632ea00bcbb517862d545e68017037e2c22043c187010d005e00e8bc9006a050c02f83571f6a138c45d875f186e005a03ec06514e2012a032cadf00ca01f43078bc916aa2ef42eb819701f901965aa80cb161206fc5e681bd149205e40328bde81fb000403d87d881973ad4025407d97922d5456f819709da012c00083a307662ed400c807d1786175409780fd1ff501f656f801917922d540cb84ed00fa2c2408c8ffb0df61b3c60f8bcd02f225a4054c1bd149101f601a81510229012e5aa8001141201f405480cb030e074c5de83a3076e1f945da811700260d740258bc30bb2139455f8b17161205045c580b31519012e0098117164205145c58b09005a012c36986d50dfa1c9419684cd09de3aac5e78235046e31345bc40cb815201f40658b54835f304c2de40cb9412074c5de8001076e06bc3f28bb506ba032c1c687d28197051458481bf01962f320e9c3b5000102a65e4807d16aa02a40c38c1b19762f343b281d283d73ff477741d3976a13ac504800107463eb45e1813b02172f4446d8439005d02a65e48b5501522ef42eb80650fb2182c307807d02162d52054cbc900fa28245aa800107460ecc5da84eb00ca02a45e185d502762f4423088da81532d545e480a9179a042e62081451612032e65d817881530ecc5da84eb0746307c3af8c37037e236c5848bc30a2e051462081a3166206dc1e3407d9412000403e8b5515be04b400883a3076a0edc5de8bb509e20d746fb832d030e217439586d904a602a203ec00107462d545e48adf09da065c5048011025a3fec37d86cf183e2f3403e8bbd0bae15fc2b18395166101f600083a316aa2f2456f84ed032e2824008812d1ff61bec3678c1f179a019403e8a49036e32ec598407d96aa2f7c79e817b1661019603d8000805700ec45b400180ca000406581ad0056006c03e80671e622cc408585e31ccd032e01580cb0fca050c5848b5500363df40bcc1b3166105661dd8302819700ac0658bbd0036056466e807d10ba019c0358fdb0faa0f9c1fa87d71b221f620acc02b034e2cc45aa81b7036a29245d580e11eb504ae2d9881a820f072c0e88b091492054432f40cb96aa006c0658cdd166206e45e685e10b2d032e25d81a7166206e45e685e11c9605e2015c02b035a032c3f284ff027e3f140108f7d1d91032e56f81071786139c5be80cb177a2824008802b035a27044e2812b071a008c27e8d9d0ad21662095c36103be12ec1ba83071a46178c5da8bcd0a1214bc3aa872511b60cbc253845f0f7e07c462487ff1662073c6c241079f3e00aa065c02b0bf6399a015c771005502ae00984e504a63934754402b941227044e2802b0156032c1c6802318de13f4695834b0692314c26f859900e6321c61c86131ae9032e5e18b5514122ef456f80110bb204b42738361162e2c243df817118922cc444581b5048e2eaa055cb5515be13cc06580ab030e12ac42e40ab815613cc4e089c518a902ae09685dd0aa22f3405587ba81972d545de837504fe17745e68c150fa602ae0d380aa805728245aa8adf097600ac5e180cb06ae041c60a80f4820f139c09680110df21bec36b871704a63aa452483ed1799032e56f84e714122d540968011082a17845e68307176a2f4475487550eb21bd436b875b04a6061c42e80a98bb62922015cadf16aa13cc2f9802b030e074a015ccfb176a13c425d85f3082a0d5c09680111d3a1be436b825314920fb45e681b918922cc2000c065005602a47ac801b179227044e28adf0002045c0838bc30266047c5c58b090186386401a80cb04b23d8a083c4bb15be041c5de811700363cc4598819109da158c4e08341176a00641d2812b06ae0e1c19687290ec230042bf8bcd07de38bc40e80c31a4218ac3328bcf1a8628b2095c01b1e622cc41ba865f0bd2042e1148a48820f045c00d89c1138a04ac5e18133023e2e2c58480c31c3200d4065805f1ec60dc4041c24f08b500065e4801b1e622cc40c884bb02b22ef40f58bc304d600043e486051d622c240e48a491e6e03947ad400182b22ef400d8f31166206441ab8369176a057c0a4808300b22e2c58487530eaa143437e86f502163fec736800104d2041a135cbbd00363cc45988fdb06ea07b4302865f04d507ae0b187c90b8a07aa0acc01b1e622cc40c884ed02562f0c0ac835706f22ed41ed875b179a0d6637d8717005d056600d8f3116621054085865f00be292401a89288217006c7988b31029207b4584807d0392042a095c6011fb102a6015806516aa02a40958a711786048c09c8b09171600d40ac4017865a005c546415d8186017c1b883831f7904ae5aa812b177a006c7be8b3102ba183c0d987c902862c220aecbbd16aa05743e484ad0c1504ae5aa801b1efa2cc41ac817881532d540158adf0152) (q (ReplayFast.packedGroup 6 0x93a048c091040511ee5db8a0106be2eb223ac4770c4a19d2230c0691a6511261ec847b069e382221cc90307ca243a0bbcd3102ed03e627d8ac2818f031c07c8af682173aec75e810b19d50a3e01d828e822304445a68b3f027a27da07ec0fd157227dc09a8b4c880307144ed43fb830e0602050c5e701410fe60598a8687e73fdc2318b708143144405043ed80223b1c7fb40338066308a0aec6650ce6030c638815c818f03e40638ab887b730dc37243d588422a221e3c0090e6617021d5c4f918cd03fe58e8b8503222b1a012c505004a03fc0f68100874f2b6c0c88b2c873f00ec39d439d873a2ebc1b089fe873b0d6c1ae8a0286e70dcc5df439593ca28140c889f08423083c560821114ad083e107822714e90b3e1678bb884f709f4426827b10c50e1e5918ad103222e921c1c48505390da61b4872e86ff3034688437d9ce2092c6e9437b87c210321bbce71185d0a0e1418b0486e72b5c0c88b2886d30da408f812913c90dc650f819114550db627381350a5a03d2031c0630e750da656b8a03023a2c0a197c41912a90cb60bd84b71e361ac42238f448607197c2008bda860326d425142cf964e064456a4283953e064457a427f8ae637020d7c02100f606bc353898916423904769426b8ade3db2063c11d13ed02fe06380bf08b5096e3128cc684b3136c28c8efe849f3ff45624237926229f430984a2845312e479a41f79b02038a0f5c08b1b523a920e9c36f0c59071e50f8a370436285a0d7c02100f63f820d6c2911b6506ae00e8ed882fb01ec620417b889a127c35541778a4638220b1cdc906ee366a0b0c6771ba6190c3428e3a82bb017c03084851c69054609189ea829703840784113937626cc210895c8223044450181371705044609d813913f5042e55881b9036e291a084c0350036057207ec0fd13ca04ec56b40fd825e04b450140f99fc604b408c89ea805b3f5401640cb8a12143c58140ab877616a2025c4ed1d323fda016c4ed183d00661af80aa802f0e4c0c14001802e006402580010356178c27f8c7a8003006400b804b0bc600044e089c515be00b408b8e2f019628247588b09023e2f0c27983730eda32bc1c3866508b6006c06140cb95be159c2f18045023a2df40848b090a22328c0d7402d8096006400b802d141203f45988eb11612096c0d685e302163d6a016cadf0096000407c8b0901962ef4016801107460edc5da84f106ba28ea07ecc49009503e656f80190096005c000851d05060e640658e9b0222051c08940cb83a6012e00c801700022f240258bc301962b7c01081a901f2032c56f81a901fa39cc50440fd81962b7c0d483a301fa2c240a581511779052e0438b310392052c524415196e21d5439288db02ed052e2f78d3b0217039c0fb40fd808a147409f811117c6009c5da8bd111b6004c74a40cb810e2cc42b183a3032203f45048eb11612047c7588b09010e2cc40c8856309c6072452480310e760f445de85d30afe1d7c37b80ca81fb138c1d180f50df21bec39486cf11b615fc5da85d307662ef2025c019002e012c58480871662096c04380fd1661041e0b0832103f103f601c81c71755021e2b9807c8097006400b85e90002052c03d81f48033005c0008bcd009600641f98a09010e2f0c07e8b090252142450483a3076a0edc5de8bb517a21734272844911b503f600b804b003204fc3f2401980962f340008adf010e2f0c07e8b09076a0edc00c8bbd176a1ca42e6835b0eb20fea00cc4e707460ed41db8bbd176a00641cf40fd979a021c5e1850915be139c025801700020e8c0a88b31076a0edc5de8bb50b9a00641ad832d0e521d640e8852f149203f45be4087810e012c00b810702163b22083cbcd194629241ea85f5020d0546624804a8217005c02585f5010e041e2b68d0c810f012c0d680168097005c5e4804b030e021c0838b3103221cc2043c04b030e2f345e4801700020e8c0858301166200845b78bc309c6054407c808682a32f8c09f8ec282172b7c5e4804b03222cc4083c1870601021e504810b1769012e5e68bc9002e00041d1804b178622ec3af8c37010e041c50481511d923fac2818505179e2ed43728a8c82a300740aa89c1138a30fc01a8b3103a229246328f3700be3adc05284830a3d041e0438bcd00020e8c45d875f186e1d5c00b89c1138a236c5da810716122dc40eb8bbd1d92075452483ab033a07ac5d54107802e04fc0d48be2810f2f3400083a311761d7c37b801715be03d45048087166207445248ec301fb0524018873b07f2197a043c001074622ec3af86f715be021c584811f01973fec00a8a8c810f2b7c07a8a09002e0524659807d833e3882025c04b16de005a025cbc9179a005c000804b1412058c56f83a3010e2cc403e84ed0062197c08a835706fe2ef45da8c0100321c9c1964087938227140cf82b080972b7c5e6801700962cc47648ca300fb0744524404b802e27044e2819f00962c240eb81d514922eac70381ea809701a400b819f0002052c3dd817d1da204c45c5824704860b3a00bc017010e08a40254017802e305456f8b5501fa2f0c097807d177a005c00083a3019503f656f8017010e03f40c38ece81fb00040258017010e041c5988b5501fa2c2408c85dd0a220e8c4e089c5076e006c5da8df706ae07242aa8a4918b236ac2428a631eb6) (ReplayFast.packedGroup 6 0x5a2b1c5630fb91cf60c38c788e6f367c3ee45878b0e1f72398c1871b491cbe66887dc8e57061c5904169830e05a2394c18714b91c9e0c38a788e4b061c644471d9e5e1f7238ac1871ebd1c4e0c38fe0875f061c1d7470d830e1d8a381c187189d1c060c38dd08dff061c6f246fd830e2b32378c18715c9060e0c381828ddf061c49946e9830e381a19dc18706751b960c38e4081ab061c06a46df919e1f7236cc18718651b560c38ca68da7061c66e46d1830e3102367c18717bd166e0c3859a8d73061c42c46af830e3bba354c1871c2d1a4e0c38d468d17061c639467f830e32ea33dc18717c519a60c38c4c8ccb061c6134101830e04020d1c1a30fb906a60d487dc834f069c3ee407b80f61f7203bc0770fb906960d287dc833b06743ee419f833e1f72039c0730fb903ee0c380fa83e7061c0f945858b0a1f720f6c1ed0fb916362c687dc8b33061c2cc40f781ee1f722c5c58b0fb9164e0c385928cc3061c5fd455794921a8c51f41898412155c0c5818912e1155e4c6818f12cd101e1c684070d99145e28b85568cb72e1432a8bbe8c8b064c58945db8bb619140c98b531b862cfa322cb19161e195458a41818d7a02e432e85ab0301053e61e814f0c0d18f631682248c77062c77d45db96c6176c5a346378c6e2bac0c78b368c6f066c0c98aae84fb09f442688c08c5726543b589568c3f137479c8e910c610dae251806f06de1134498889f0c59013e1b5804f0c3e0fbc40f461f809e207230dc17505862cc230bc29103f1084652f82190cd21b1a106c20d042106c60d88aa30fb9182e2698e5c8bb719545b445d787ee0c9455145d183362af22e4c1f9169d13de27b8c1b1636064c5b542cb876a132a0fec2cb03fa0c4438c871f0e2234242e484be86730ce465f8db88b9f026c71245cb8042297419d8ae888b3116416e83108b231a0c1608590885b1e0c21645c98916122415545819d1a1b1a174c1df05d20dd22adc199031a2ca45978655163913de60d818b03322cf221cc7b71af216cc41e43f799ee0fdc578819315690fde0c7819b16790f161e28b5b16c617245b243c5878a174c2e68b66878b16045ae437597aa17442eb8bdc85d3173c2ec8bd885cf0f1421c42a38326286a139cc89154507d605c81f484d31894293420f86ea20541398832841b29cc1078223041a294a0f7c6451861041615185da81b7122406940b981de096c05c8836819f01dc7bd40b98c162104681809908d607bc42280b90ff6336406780db05ce1a0c25384a50db61d0c46988231062109c38a847707c632fc6768819008e0fdc3e6855b107902e605c8d03013207bc422810505e200dc6f68823107a3c4c491874283df02e40f78cd719de2a5441e87fb0b96206427b883084b7039c3db41ef820a07ba05cc0ef0fda20dc07387b71a062d0c41b87ed020a185c35c861b01ce335c12d82051a0611ac13480b916e607f444a82e90da102e604d826917162fd405c461b8c2e039c66b856b1a0611ac25f8743011a1edc2e58ecd0ff5185e420860b81ce16b22fccc2d1281125629e84948bcf311c33e42eb93a6271c210896080ab01546de42a385d60a8a2edc7ef05d21ee22e5c2e30ff515f6240857c8b6f16c44ad426184c2264c4c88d3c8b633da47508d6e8ad7129441842e1812a2db214bce390f610a3626a80f70ad508e605d8836820b04142d882970f99041607385b1051a0414191831906421fb43fd87b704ca371417086eb141a1c3408182388b63039c42080ef0b5b20dc2cfc0bb0f6d165e253882285eb3a0466742ef86960d3c207410581de0412087c10f1da23d14269864511a10a2e6988da6820b041441b410d821e043426d8c84847f0bd4440410581ce1edc11f8105051a3c94420865b108908fe082828b0f3d04163f68105047e1edc01b846b0b3e2334253892c847f04140588597110d041608280eb10ad041617785ad0b2e099411f8299109e041443e45ad81d6211a177c59719ae08fa151c2ef0f4908fe07582a2820b041411f459f908a387c3f6459781de039c2cb82971081165e3db80bb0cb201ec49345058c8e14122cacc490771033661a80cd001622ca0f7c1ef1dd9163e30e889901990f161e287fe8b03171c5af457d8c8a35a2282c50504c115de71889aa8ad7162c76e45659d7a3b44303410b98c6042a13dc11704f504260a681088a9b11342a6420f8442083a1bec6b506f9006609d8018805f138c017416382c631122b1c68d0b5911d632084748357050c0d5425b8c82096a183c3b7060d14de0568bec813f14dc04f455d8ae6186a199c4b30665156e14b89848aab04a458b454d88822342296c4b913010b9608e8afa855b0b94156451f894e361222cc2dd08b1146611e821f1cb1116638c8459011a33cc24584891dc1142e40c80470f990c5e18b8fa91061141620c84771a790dde35a8e7506ed13de06783f712bd12a6254883089eb37c46748676895311bc25480950656336c68a44f1819e1e02267c4cf10f50ab634182ac89df19ec62744eb9cee2022267c86f0cb2211a266c9dd13ae047c4ea435989ce0d6407a44c386c23b1407a447b800e2e6a1cec39d08f512b603988e4849b038c0784083849a020a1b5c36b106510e621c890a89572b6c50f81d1155110e621c83f107ce2402243c44508aa3a22127c4b70d4e))) (q (ReplayFast.packedGroup 6 0x25bc4b684a2848b09141908c490ee202e4122832310b909163b8822509f602e42cc856907221dcc72a8631126211ec23b882f1b7638542298f72812319cc22d824501210406010877d0201078e0f081e3100d173619280b90b9a186436085cf0312259427d8e551bd632343b946198b9a173c05c8391076e1d2c27d8a7c8b9f0c8c11245cd864a06c22c4c075001d161608283708ae335e43db43a18b9a0e822b1c4d50e0512b63e487c6870f060c2514043889e112c20e804286e312b41c342a394460dc40cd82a2859f0b3c2b1819303362ab22b1cb35031e2b9a2afc9e1032627a2151c2a3144504f65df8a05027a2e1228ccb39178a063c57644cf8dd23ff426243738c6e0dca262c6e90dde128a260c00d000e02f207dcfb501f6001c64744af9c4e2d22243c48710b912b62568193031e2b8a256caab03362cca06bc0d70d61121e3b884f684e3026c18a82710e321c6c3858d190a3110ee16b83150e321c7c6798d091c7a33c221ac06907f50f661408d5e878300c439a43978d6a190c23e8d871b2a19f2179c6b50c861dec40984d51d12140c2f7822882fb06243b8817c81b334fc25086b50b6635441ec848705e502061cb83e705b2020437680d9086a10ec1e044918d6e374a247c4a70981033649780cc88f7135430f446f856a195a146c1ed051911260f68764887f008423d42299d0206c2009c01304510ee623285ce86cf186433d43478b0a158a187c61509bd059603b84ac82bb05940ae42f3889239a216ec2dd077234b4074803309760c3c41187b71032196404c846f10823524179882d0fda0d1c1b38491091e034a1b3c4af0c7e10fc45042dd81da1e7c26384cf105a0ee40768d2d00c21f3404c82dd077234b41408367062a15c438d4367877234b416e85890e1e0a0404c84b3103211bc0238d5f128e27f436d86e11ea634bc2af83bd141e0d9c262812313de300c3f645898502026437585719a32357c40c44cf8066352426388410dce3b7c3e044c781d21eda1dcc6bf01d20ee425d847f8f6e19644204409905602043da43b98d7e00cc07480ed114a24ac25d8f07099d00ce077880b1fe62104019830f00f603a43db81e10ae100ce0198844861f03b43cf417d841205f40c58193133105f64c6818d136d023608f89ec806703a47f9884102fa1aec7bc8ce1088e17c403d863d088212cc019808d0d56178c14fc6d907ed02360ef83090d121bbc1dc808d05921ac42f183f6811b0a141878719011a1edc6bc870e806705f4670847f0066111c22284090d76366c7b88c43027e055c14f84a10d0a105c5bb85e30a450a7e35d8ce108fe17c4019807b0966111c22080750cc205f40a9863d050a1aac2f18a4a82fb102435d8ce108fe00cc7b88d9b00f61104259817d0db20a7c26384ff18d9131e35d8ce10812366c23f80331ee201ec0be844109661b64381829f88121aec670847f0066110425984c7036105f6250829f0b1205f231ecce108fe1e7a2f8c0ef1015010e021800e898f1624646817d8ef23bf4353860c806701ec07781f30066131c20485f10fca05f430745f181de00cc26381f30f2621721e7c817079d06460948a18806701ec630803300f601d467080ef096617c420c8ee51f120ebc183863d0d1a064231ec6130d1e18f207fc0ff0e9a2a9c0cd8b1e8e9b063c0c98aca8cf70ad4347463d83e606c22f8c0ef1fe60a9c31e419183e606421dcc80b05861fea0c8c3fb036100ce03d874d081203bc2598cbf0be206443ca81f309661024019867b07711e5625984090e9a32fc2f8807b0bfe05f41dcc793036106560ca896712ea06644b84195877206540cd8998877326dc0cb898c832301ec25984090e9a32fc2f8849d077219ec3ca8097812e08244db819112e11e5603d80ef03e61e4a2f8cc6f0be20e242258033871a0e246b2845500651e4e25980690cc20fec26e84d51fe610643148c49145a26722cdc6e90b362a023c7c077056a12b22bdc7b90af6210a3c6c78f0f261e344f14793832e06644f2478f93f227a40ca8a048f1b066c4fb43cf80ce00ec00743a180260f3a0fec2c103f909f61e483a084f709ec13e473580360172376c08d0e861bb439a8d8f086235ea1c1c677070619d21f2c87110da0f94434478990621ffc195c32b10011e062ef8dad0d8d01060208e508ef71ad43bc477787e20f9c433458790961032086c2430219092625b824104921ce464f85868eeb031407841619a621aac0b08dea8c8b362407845d58482330a27ecc5309fa1662216c4770859156635a86ac8aab1ad42d98fdc84bf1ad47ee8ab7196a36dc2d988b8819b193c25b80a50e0a12141498ccd0d6a37542d58a7f19ea1564066825e89c7138c28681290a5d0f1627f859286eb0dd41e28b5703162cca1e2c1990c890dd65d28b23031a2d22174c3c505d217541ba44e59a2e0cba1e7c4e506b614243ba422989ca0d7c2aa4227844e2a1a0c3c41d102e0f3c114417f830e05fa158c1870561053e0c3814e8ee7061c6fe4339830e0ce22e5c1870b9501b60c3806c8ed7061c7d94273830e09ca17ac2f50fb9195e0c38656819f033c3ee428d851a1f723b2cd550fb91d8e66087dc817302e43ee4761830e36e21bbc18706ed15de0c3857689df061c2774759830e38aa256c4ad0fb911860c384608e97061c6524017830e) (q (ReplayFast.packedGroup 6 0x6c401086e51f760d520c5ca69031629ba1aac5db063a156c31d865a86332d4c18c8b68863b2d4c0cc818b16750c660c98b188493174c2ec8b4e830f1734624818683071a240c14187864a029e0d8806904fa02e2006c1850b82391a003c6710cc612e40068007083a029c2028bf7030e348412441fd8fda07f43fd42f3805605aa0fec46b03f90bbe0af81f281b70f0c24580da85c31fac40540418082116a165c1450a2d09fe62c80e284fb25dc0ca866084b316e4174424f81ca1e7a0d3c0950f3d023604681a6849319bc3388f8b0c11090635a8812808f1e4416e80471035066e28c81770326066c559422f856e035c15d421b81d200cc25d821a831f0e542af819b031e27ca023c7cf008e1e7a10dc79f09d60b742bd8824842b27044bc819b1399080e413882b01761eba046c08d16160474505408d826a02320f7c40b0edd069e0d38ae0838f20dc3f688451062117c21d41a7954204a44f341a595aa180c56f4177874e146206bc689056a1b1c1fb40a1894a0b82021c0ef0142010c35b847d096e2a440f78e7901ae229c4c48931007205dc1e4838081af07bc06b81c70429035e23e86430d6e028407681a503de185c14e81a700862a44074820301ad083648988ed09e2226a101c61d1a760f340fc829104061ab4164879f1062202c25887b684071a244258b81066e2dea0f7c043034a07bc101820d04060694305420d993a18c2101c1ef0d6e03a402186430d62239c24886850d0e18c4269820305fd07be35b847d0142069432188b503de328410a820c83df1adc32188b508fa028402181a5096e07e40d3878309b207bc28d84e51ae6297a10ac6b7034a02840fc829101d2190c06b420d892a07e2101c0a1034a1adc0fc85bd0522229c65041c780861adc32188b50c4a37e20d7c20d14e5069e0a9856882c7071c0b18959045a25aa0b1c217042a25420aeca711c6e19f2050c15d00861adc23e84cb02c602840d88069034e080c12c81af04fa093c7998090840709040d88643096e22d43128df904523c4460383ad1ff906be0d3815d014206c435b847d034a39e461441a782ba02840d880690d6e190c47384910d0e06120bbc4910942069435b864308fa229c33e8fd11942145411740a18d6e11f42658043034a190c28180a10cfa069c2488ca10d0a1a1c318887f0e7a05040bb807b05dd069e021847d0d6e140c26584b7034e39e41ff83c9188a08da0d3c04308fa190c35b80a10cfa069c62e829101de06940d084b708fa190c0b186b70996103c03180e904d615c434486a7066e28c20d3c1630d6e11f426584b7035d0286021850302c61adc23e84cb034a12dc050853d0aa6328467d81a7035e103a0d3c3c9046d028602185030d6e3844335847d099605740d2864310fe1c3439784db194231f413f80a11821058e35b849f0d5a0b240bd8cc501de06940d0415d834a1adc23e82cb18ed056e48382c111e102461208228808737bc76981a50d6e190c23e84b7008605740b1815b0a7a15241488e111a263284120898f0436106c39c82030122002c00683550aba39e40d342418ae6159c0d8421b8d6e3b4c0b1853d0a9232847088def02b605740d2847d131e16f439c8e79055e069e63b81b082c703b40ae80431da6069435b864308fa058c248824118ce335c39984d509ae3c0a0b1c15d00863b4c0d286b70d121a1c0b186b708fa132c3438689093e05740218def1da6069425b86a7063209240d3821a84930c6425b8c7709e61cc418e82491156144a120c1a50922319c3b683ab09aa08a210dc22905fe13e439641a7896e037c114851309f232820b1c8130eda0eac114415d9bde3b4c0d2810680871adc0d28ed3097a154c6f785471c220c640fc853b194211f46058c770c8612dc0d381b102c60084021815d1f0a09aa0d3c0690ab9069635b8a9101d200cc7bc84b71b2a3b4c0d286891e2224bc738808b0b5635d464a82bd180e11b42b881a6838f26944b8821b12b9069e4a7894d042a252a0d2c6b715223654769847d072e3dc407780e900660bcc17f82351c0a091c12081c70e4a06947c08f291916069c23d822887130b043fd41a5834a067443f84dd05e9071e0e386b715223654769847d1ee200cc3218f81071206c4744848d0bc2136c65041c78d6e3dc4076806101d23de40458a911b2a3b4c07780330bde07cc68f868510fe3e0431884e1038e0e2c1c78215149a296c0e58a4e871f29dc4ef8a5305ca29821c5c217045a2a9454e81c91439071e0e387f9095639ec57c438998ba2e3c769434d81ca1eda154c647052602942428be90e8a14d42c7842284e30a1423482d304e109ee19081f28087010c20c8dc91f5e01ea104c055001d06867ce880a82fb173c4e64113828a1b42029c073001d010e225844100862dbc0d48f9b071d010e30c804302fa02e2021c7710042186424f849d0836112c2208053071e0e2c586855109f214fc0a28703034615e40218e4b07a20aa2021c0730085014e30c844b088229c41c4817d0a5608240d08021083a1134039800f00a60d3462e811309923f9c153827b1361044e22780f101c6187c089862b093606dc4a4449b844608c410b849b134e090414e461f883220c20bec52b02f9186620e844100f60084630870309f20d342c445cf833226822b4c1570cf913ee37886d48723) (ReplayFast.packedGroup 6 0x45c4db89b9022a2efc08f813302122c1202fc135025a0474036402b818a2e12011c4a3056a131200ac01500462c1200ac209002a019c0d8801f136e26e401d8a6b005603741e58051894619943c7824a804709f400ac015140a007c1048ad9009202e412a819f0df62cac38b81cb160a328c5df84e70a12080c0f68bc9004614c43298fb907c63c02011c35706be2ec41d98023067e3d0c20a404983b2082a00ac22f03b2057c1fe8ad9150e00540ec82ef003e01441ab8385177e139c284804880a3057c319401f84122b642ce8bb900a22814018822f00ca060c0ec815f03360bbc5438bbf1b8e005427385091ad61bec38b852f06ae0d6c02f801f1761060e1048051140a08bc113818304fb06fc5a74227818a0bb2032cad9044e2d3c0978119177e01945824227822e2b640cd8bbf023e2c1475d82431249066e0ec8107833607e2036cb4f177e328c582405195b201b40288107044d01465dc859d177e371c2738050820f09f45a7819b020d01b613e8b4f15b208240ec81f300da2cac0e58b05028e089a036c9b7137201b213ec20902da070c1478ba48413291410481c5169d09ee0e28a44844f089c5c2425581ea1d6c5df8cfb176104260848b84845f2e141138ad884171bfc5e44209948a26dc4dc820b05620824522420b833e08260e88b2a840730ac5e441e783e607661928bc8838f1b440d141b3970a19bc165419b8bfe2f220c1c14d160905d60a081b31609004e5df80131f5e2ec20b6c1bf1609038e090813b160a1f145df40d785f6113c22686fd01c501d604d81e71a0a0b4c6a7406f8bc20efc206406b8cfe0fda02ac7b70ff61c243f6401780d6005c13e82eb06f607cc2ff860301ae01d403c805500fa1c94374866509aa165403786c7096e03541c3836f083a08241a1405585d60dec30182cf0bfe0dcc06b80750bda09f4035801704060a8c0e3816d00aa0e647e5803906e203940c183c106c2063a0b6c255045d015600b806b04fa0bac1bd81f30bda17fc30180d7012e01d410182a3038e12e45ed873b073e0b3c1b9818f06c2202c0ef816d04ca07640cd81750fe2169c02a84070ffa2aec1d783351a2505d600b806b04fa0bac1bd81df0bfe180c06b820305462f6c1678373031e0d840f9839f02da09940ec85ed0336142408b85c50586082c40a8835085216940ba883109a22cba105c2c304060a8c1bd8bdb05d617fc03581f3073e05b41328603059e0dcc0c7836103be353441880390672082a0ecc8271006076440887f508520b0c18b420385d60dec30182cf0bfe0dcc2f6819b01ae01ac0f9827d002e01fc1de8e1b1056200c0e881d703b21fd41618b2f15ea19540a38b1c83b31b1c228820281af0bac1bd86030bda077c13e806b002e130406b8f310ec2066c16782a31c660ef40ec822f0d8e0bec10141d990561fd4413881d10060b0c23481d90a3d035e260806b06f60bac30185ff0046006c1c68219044a035c3928373059e063c1b08a7b04170dc40c1c7f1059a1ffa06bc06b06f6089410c801b00460bac30185ff04fa005c06b86c7096e09ec1e1820b03050f0e1c68373059e063c1b0881884f7130413d437b802e01ac13e81b112ee065417586c7030701a40c186d885d70fdc03482158cca1ba410a8edb094509f6019827d1a5a3e046ee84b310620fdc03482eb0cc109f603580ed002e1aec10d427b9de2258a035c5d700d609f20e3cfc30732022a035c3210449005e0358017036209ec33f8608802f08940ef8265002e0dec35a86c103e60a443c381c710150dee035827b0c0a021c1fb429985320a6c0f9429f878619da035c3c90c0609ec0358675089a114c14f80750cc20fda14fc6750c82191c21f8f3107ed01ae13d83c90c062b3c2f7847d09020a7c03a806700d60dea14fc44308820f24301829f0792180c33283f684f70f0c2a7827b0a9e1b441e4c1b104fb01a413e43c38a9e1b44112430787ca1ddc43741a7834e20c20fec27703f907be06282a082d3146c3c1414f952e2a642e38a92808f004426140178d7e11f402180ef0786005c26583ff0bf607cc0748e05060a161439280690aed005e18383c30d7e00cc0778069008e135c26d841b09ba1dcc00b817f029e0f440b481ef044a149c076829c83df18547fa41698d7e00cc259826b0c0d011e18383c90046006c0f783c3008603bc0b4814f0f1a03b402343d188061ae20b4c30702d2107c35f803308fa15b4246859907a2191c744430782d2107c1e1803303621dcc246840482d31afc0b4840b18de3f24183440b806605a43b983c308fa1014215848c880b0ffc35f847d04323e442f98d8687ff00cc26043d1887e0f220b4c3c303620f240118168879300cc36941698786053c77283c8829f06c435f803308fa153c7028169029e11840b543c9836200cc230878d03de03b43cb43c398c21afc39e847d0086153c1e181530e52352c38184d509fe183c30384030b850f0e2a785e70a0637ea1d6c56d0b250cde16483370d12258a1d5c1571f0d0e9e309887e872f28a45124395899a284c08e8a14871f039417f438b8c861de445a88131e220e2c04885e9130e141c03d8ddc87171ab434280430ef21b74281898700f606a473f427f84fe116a1c3cffd070d0bc605c86af05e21a2a1c0c5fd08250c760cc819314c90c6618e831886ab)))) (q (q (ReplayFast.packedGroup 6 0x1041d1805f031e0d841d0802f0ea61cfc2d483bd05460e7c14181cb03aa2c94591869d075d017e0a48bdb0546075c14140418a12001c2b081170e2a0a8c1de81d70b521d9c3ab802f06ae0d841ad8ba1031e052457f4023802616cc011883b06c601040f881ed002e13045d0805107ee1ad47dc85ff1c66006c1ce881880a312dc034807d0dd21c94027c66509aa13741b78e710c5101060118363107616cc00981b100d2013c02887df0d1201046f48c0d088e1154326864907be3d745ce84df0bfa31ac0b58e5b0006002c77b8c951bbd01060098023009e06c41b1883b0b66010422a864d0c921a845ce84df0a8a39fa020c06900a206042d98cd5096e239c02083df1eba17f424e864502e101062d9806900a2239c15787df19aa12dc222845708960d44020816b0bfa166c0b240518b66061424b8575173a0f7422a83510d5600342fe816b02e2091c7b2404f836201a41b185b3096e11840278185092e15d47c98b9c809f02e40d885b319aa1dd41a386890fbe16cc2248d310d6600c615781ae804716cc0098067004602e40f681b106fa00c43ef8347009e3d5c6878d3103de1122027c7df00a207b40b3804f02d501463448e8305f602da027c347017216cc25b85390a8a34c426f8d0f08363d341a886448063008c0f681b10172019c2d9824b092e00c47ad8a6b1f8605ac2fe823b06fd00c601181ed03622bbc24b824b0b6636b426e81ed03620df425b836f0c5e081410c402380ce16cc1dd81170d22171400380230d5e05dc0d883f70ac2180c2ff82cf06e614242d487670eae00bc1ab8361031e006c7ab803101ca0172011c0670b661a240118f0d0dc602f2011c4b708a225fc06b86e9004500ae0188c5b0111004e7bc80430d7603a4009801981161024524401381d21edc0748f790d7600cc25d86590116237c5244007800e004c00c800700560c2407680131792007e35f821a8027013c00f800700262f145e486a301de1b12027c007174a00ac16c84c6805717c4003401f800e03bc021880b003e00ac5d2804985b60b643dc402b80262f144db89b9000e15bc00f80ef008620f423e85bf0b760c1428884b5177e3c041248e2d019d007e074800680331aec5e44007800e2f2418f8ba5064a2d3c05c8013178a07040da8a450d9e2caa00ac34d0f3d001e00a8b4f000e07844054015802a001e5e48007022e007c2e4801901ca001c08b8bc9003e01ec0098bc500562efc2928049140a04840968137160a06cc56c4049978e01841a08bb11a8620c42108a86805704bc09d81230055007e0098bc50bda17945a78bbf0276048c097801f0057281458281ab15b100660038bc900262f1407880190bda17945a7801f177d00660788bc90d92001c08b807b1792004c5e289b713721a8c34d869f00562ee4107804f09060d2400c402b80262f145e4869f0d361a8c003811700f626dc4dc84150822120c1e6801999fa02fc0fc8bef140a2d3c0908b04800f004c5e28bc900f6001c5dc85eb136e0062003c00701e201ec5e483e30056083c256804f0b6a154c366402b800e03c403d8bc900262f142f28bbf005601dc7a88ef9176220c43c4835b0f56203c40a83a90c4204ac408402b80262f145e485e5177e171407880b106ae00ac02487c7052e01642998a0480930d5c0588ea300b2281429980bb0f5e0f9c3d6402b81e235c43e6400781ca2f2403b8073000e00ac0098bc50d4607da015ca4500262f144db89b90ade2f241e98b4f037a2c1428e85c30b02004c5e2851d150e26e421681a6800f004c5e289b7137215bc03d8bc901ba364c34d802b1772001c5a785ed0d96083c2be85ba800f26dc5e4807b01ba004c5e289b91b261a6c0158bb901c22e94405830d170a012424c80070d8e198c338806304fd001e0ef80dd01c201cc03b89b7137239940428051000e2cac0d88175054d0126365820f009e198c774402b8bd6392a00fc13b027200ac502401997ca1b2200ac013178a38b42f68bc88027004c00f8015003204fc0f340198026007c5a78019038a06e40e181e3148a2cac1788ba48033004c00f8019002a1674089860880272c1413e801f03ce007c00a8049140a00645dc815717d6004a024c01f00be005200fc01503522d3c0d180648033038c0248b4f003e03245c280190f7a0c345d281bf160a0a3c13d401981c6202c0248b4f002a00640a2816c803301245a780c9170a0c345d2806d140a00545df816f051e291400c8bb1076614ac03240c980922d3c00a80c9028205b2064c3e31e02007c07187bd04ca01245a783e30f8e03243cf846b084e1d3c39081c30621032600f80e30f7a09940248b4f136e26e406080c901ca1e8405d8459037e1f2c3e78b050c860a4c6ad40e397920c8c5c280eb00da28141fc879e80db01240368065169d01b600a81a3002a01245a7806d028605b2036cfa50029017e0aa81e68093005402f80490339017e00a8b2b00da04fc0e58b04803f005408b8c4b1656007c0e88a44803f045c00f8a0500be038c5a7405f803e281408b805f19462c140928b850642041a02fc01f140a00545df813d02522c1461f87691656073c5d2401f802a045c00f8b4f00be2efc0e3806583722caa02fc117003a3cdc09c802a803f07640f981a8802b2b64104801f002a017c502803100c901b60ec820280cb) (q (ReplayFast.packedGroup 6 0x281c5a8812d0f99003600380130022009c00d802300021af43488029005a13b400b81b10b8a1584006860901fa00bc74e804b0de60e8c39f81c500c62d341ab850901561032006c6bd005200b42e2800d005f07144fb400d80d22f840968131018e2cfc7688e6f0c9e3da4006402d809a2ae2014c5c5121a17b47dc81f300c207cc0288029140e276c0e8806c805307cc09a80f50df61c5c0148a4714820d840174029826a07cc014802d008e2eea016c1f3026a2f82011c6b50001006e008802300361ad4584806b1d6e32cc49782288037004400d8035005a3ab4020401b8036008c013801116122a7c51386bd00762bdc0978b030bca0714583403b961217b40f9803a8037008c0138011003601ac2f686b500be00b4513803b960e07440cf8af4805b12dc75b8cb10c9e134c26d85210076258c24f802d135e020c67e82570426016c314402d80e22744016407188f23d02035cb091d623adc196803b848e09440d7401b8046004400d8b091d6e32cc39982288037006c01180270022013c0208a2700762bda020ceb719663da4114403b838a07045838ba71d6e32cc17c82288047009c01d802300360104027806503ae06f45a84065948e06fc517404f8d6a004c00b81b100d2009c00884b70b5616cc048869b009e01ec11f8065129e3db2032c40900b302ec3d040418046009c0548b548047040c01380411492008c04381c91661010601380110bda017c0208a47033e0724596404183ae067c0e58a2a807700ec02080590bda0104013801100be014408f8061943e2b6c0e8807080a3290c5e081d1033e2ca2020c027002217fc2f48bcd1492017c0e88064807700ec02085e50206009c3bf8119009b287c0e28ada808337845aa403b9cfa2d3408c8ad6804f0044013803b0206013402081b100ce01440634041804e00ec026801100be02e4020810315be046c08f8bc3151a08cc5e78c8114bd013608185b3009a17b42f48059815e2b7a01dc027002200ec2d98ea1161217b4026cbdb018d00ee0138011007606c40338051018e1f1407e403b804e004402f803b0172010661585ff009a01841b440278022001c013804100be02e402c803b185617fc0268061153e2c1c5808b0313d60d841ac406180ce3aec6328f99073e3a3c2508dac80772c2475d803b1fba3d3202fc1f30d7a0fdc32e872480b3010401380130d221714003805900c20f8c3018601034a2f345048bc30ac23fdc02586f30df60e8c39f871700be056427140618082009c03585ff00c101c60cf8aa880db067c4f8406b979a072c032c19f1661018602c8041004e001c0cf806103962c9c5548b2907e627c2030cadb17762f041f98a0680bf158402f4059802201367ad80e505d901060138011000e16cc2f685e90bde3a8456f806b17862ef458483f317b62822013c059004e16cc072808a804f06c402680590162019c00b80110d2217140038051008201840458f4d0776009c03283ed140d01962b0850f037e16a44fb8ff90ecd0186072805880bf143c2d4404d80b202c40338013002e06c4008800700be0144032804c80a30c0c5ed8f570cbe18245eb854300a1013602f8b070ac22a7c58486910b8a27ac7fb804b0de61be439f86d707da1f1c026802707e2022458083bb0bfa032c2d4405f8b663a845ed873b153e27ac01383ec80b3004c00b81b10022017c0308ea100b1018603080659d7602dc2d8824b1b59018605c8b0715ee070c0a58afc80bf00441768013002e02e40d88173000e040c02084ed00b20df402f8b5113ee0b9411a82a516c21b7a02fc0b9037e052c0dd8ba680b3005c05c8011096e16cc048808b0d1237fc153895b16c201ec4d4826a80832b7c55c81bf15b61a8c0dd8ad0805b0864121822480472f344588a488023004c25b8023008206c40348017017200440488689005a01dc03d807106de013c032805f068a0cfc2a280610bd603c42518059089630ea032c689096e1a8c030405f808206c400880910046005c03d80710d1212dc02f80619382128a02fc0410022024434485590046005c0d884b700f601c41b785e500be18b4283405f896e16bc2d58d26809f0bec0fb402d8b56022c03082fb0bca15141454011804601040d8802d00c218240278013002e045c003807700f610341ab801100be0de40318065038a287a032c065038a290a032c4ed005e1d5437a8e9d0801018e55c8b4d06b227da02fc357000e017c55c8b4b169a1d6c231802e80bf071402f406197b60bca02fc751148500461ab8b5100222f6c5238225029a06f4583401195b6045c0b58a07079e3fdc0088a470df21b5c129402d809e004c02080170046045c0038551005a01ec7e0805f17762b6c5e58bb3074a0f54198405f8aa2010400b807b1f82008c0d880711dfa045c25b85c5000e017c03089b3094501861d2830080bf158402f8add15aa2b4c2748c0114ae0f6c3af405f89da15fc3af86f7150a3fea016c38119f610345aa8adf179a2ed41d1802c80a306146988d0e809f010402786b51fc9013e01180410362005c03d807100d212dc02781850d12074a027c4b70aea0dbc3174017836201a425b80170cfe1ba4392804f07f501060f680170082021c028404183da005c0f88023022e004c25b86910b8a001c1fb80970bda1ad47dc85ff02ee0b3c1b985610a12) (ReplayFast.packedGroup 6 0x12142408017005a37fc0178cb50d5a0b24005845d106212946c281e100f5002e0058023106100be0168dff002e1204242847708ba1ad4021802f0ad6002c25f8745081a14d45de8831060e02547d08424805f1a1c35a8dff002e11dc03d817f005e186c47c402f8d6a005c6ff807b058e1214343817f090e077c6a6826504ee099c12f885680170b0400588f8805b1214014c043004f0004078400b8002056c160800b11e9008e252864b19f2099413384f510a22ed200bc001090a010c00b80219bfe03c200bc001002e3c9c011401780f6000400b80d90902010c1738020802f36542408477088a1ad402180171f1a19b401680290bde090468f807b004e161a016c58b0bc2058200bc0011b2a120424286b50c86010c00b80290b1616342fb87791a2612840a5806e8053120435a804300f639fa00bc0011b2a1ad433b8265090a11dc32185fb03da0e2c1c182c905fa005a013c001008612140a582408043000424084771bba1ad45de8bd302b60cac0008912803f1dac0798ac6803b000414e40198fda02744224017841a2192005c21d0462360a003c643096e005c65040018016061c0008321001602e40038c490016000405c832110b9000600580b900020fdc005800100d2085405c40018016312400080191cae089200cc033056e006415e4007803a007c0038ade803f007c79f401d96aa007c5b540198066002c05c82b306362172000c019064a000401080b903e21d6401980f907260eb418d82ba80330064010800b030e0072010c00b014e0c9400582eb01710006000800b030d00060108001001602e4193801d032a25dc26781b0803b02e41228c49076a0edc00e818912ca0e6a010c00103e9007607c85928003000400cc0330d820c9c00580310d82002c05c81b112ca091407c83b1076e08dc11240018d82002c05c829f0002091407c85830bea345c33e847704c606ba000c6c1006602e414f8cd70002002c05c801901fe1ba4034866506d626b41c840198172088c1108953035e00644a883670db1002e0058c610171002e3b8800b003a0c7c05c8021004e133c0be89c0804f268c4e28199139d00863b8800b003a0c7c013401d8636002e019800b017200740f883270e561dc4303867f005a0ada00ec033017200fc00e80290066002c05c82b7005a0c9c07581550f3600044b9802f1496064c0598a96803b02e4019803f001600ec01080350da63cec15b802d064e03ac0aa801d020202e201fcc4905761a341e2403b81722dbc3958326806b03bc0058033017200a415b802d064e039c01082bb0d121c0c394833b0efa0eac01a8904805b0a2401d402980d2158c1fd401d817200bc525814f01661e7a005c03301721c0c26a800b086a0ada005c0b90b961ca43b88faf00420c8c192800b0d820074369835500520c641158231127600b45c9401d81ce03bc05c80350632267400e82b0806b188c01b85f8803b272c4cf81991379002e05c85cb0e521dc407580e70e06135c26a84d31f763ebc077803f00420c8c19286c3006a010400e893d040e1aa4005804709de114c02582b50ee204141ba404b973e1c4c12c4047890201747e7401d83fe191c6698c9b18a211147a685bb003a003a020c8330f3611ac21387471a320104669846f127200a2020c6a90fd200dc1dc88a8806b03bc36180e7064a02e41f18035127a1aa420b8b9f0b720ba40208832806b0c8c0ff864719a631442c4803480831aa401b87b2807f035405c403b81723ebc33480fb085e0a5201ac6c10902083a003c197000d00ce12d80350ff60c7c19280b900661b543b885cc806702e416280330e4e0b8c1ba4035800202e416287fa806702e41398325138a270426283f6805f02e400089f503262842014c029000e299c0c68a6c805b2c740c68b3e80530c740c5402789ee02e200fc1990ba100761748c190825006e31c82708033088c1108a590326293a00bc35308b600fc291401181de03b400886bb003d004e342893e8023004402180e9006612ec23f8822802334b4076879f01d200cc40582dd103620943dc84a9006634b47c04009801a05e400986a30b6600340108009002e0f3c008401796222d240e68a2e8013002400986a3002e06dc0da8556802f28ac0e08b22801316cc009800d00420f3c00486a30d36001c00b818d06ea06ec57a40178b6616ac25b80f719fe106c00b4013801216cc0068b55002603dc3bc8019166206dc6c58a48803316ac07b8d3119fe02e42d981eb1492006c00c8b8b028209ba00cca4905c22adc00c82790679006e2a7870508ea069c546401382f213da004c00d001202e435e8c4b09ed00262d987cd00123a845ed8013003604ec0a8401b8036048458485e51605006e50485e51405004e5aa8af713ee17943a440098f9a0034009801b0bca1a6c3518027169a002457b8129024e27dc59f801d0186031412640098b5e009c5a48a2f09263ab40888009021a073458882b90b81009e0f2880a80372d5452481bd036e2c245988565078e3ab200bc07b1ed900462578af6801b004c0038011004e006c01180010d7a00a400b800d0bca03f403b804e801b004c0038011004e006c01180010d7a00a4016800d145e276c0968065144e00bc3e580590f8d00be66a8ab7021500360098011004e006c01180010d7a001c014802d001a))) (q (q (ReplayFast.packedGroup 6 0x1214149803b004a0be41c48275167d008600687b7000220dc01080bb1081008601c80031f3a00343db803905b200843cf8003107a000405288371bc6372c65e80571032119c3a7872106260e2416386891e2a0be43b14021801a012c000c04300010036010884101ca1e7c074800d00110086001883d05fa03a441b8ab700fe03943cf80ad0c9e12dc01c8f9d00420a444ad810300461fec1668033105a00d402084670692206201ac0390ff61d3c39083891a0100ce1f785a31afe1c1c0ee402380fe193c25b8f691e7616740b983d703b61c1c02040218072000c7ce82fd01d220dc072879f156e02b432784b70f9a00ec1408021059a1fec3998f691e7616c42db83d70cde19c4197845b106225f44cb81290141008617e8ab7015a193c25b8b4113222d645a4867108b60e247b483d71e75001e3e680070ca6000441b859f0ca6000441b803901ca1e7c0108528800f194c01c82cd05b21fec3db80e5000d0086238871b0e3e0a1c684881917d212fc41884a7197e208a006c013004e00e43298a2d00421fec16686530026009c01c82fd145a00841c4800d0d0a1a043fd864f106e1e7c1428bf30c962eac5bf86950e321c6c24584a7006a00cc3888d190556208c6e68cbf043e2e8c7058818802703b407285ac801300e413c8653016211c40098023106e009c6d088310a96211417e80210712192c5d58ba9001a1a542538035001218446f58e5507c6244441140238072194c07480010f6e3d3c42240138072194c009802301d200040244023816200e441b80271b4220c401082db1089008620c869300f614b2009c039059a1fea000c011000220f2002c8450f3e00e406880050ff6015416082930c8e02943c281fb0079001623b879f105e03b476a8627007220dc01b88231b76008422c82c700261fb400c80db03f60fd41f38005107a20b46b88be680270a4c78a88550025008613382750fda32f43e64001800203a4076879f0022210401c87b70042013c3fd402181da1e7c01c8841050a38040fd80210fda08040118b8d1a321c6c15f4023812a0132010c039050a008a000c84101da1e7c00882c9007203a43db804f0ff60be43f680010041013e7ce8364809b11cc418404b8162009a023c09b0e861d1c3858d19047a085c711404188ce2fa440c8c7f1061000600081a0807f00046da403d8002097201dc00103f100e6000880a806b0004366403380020a9a018c001054100be00086c6805b1a6434b84331c7900ae0708a3880530a146e740098bbe0022012c00103f20982011c63900e9008664182d4801f35bc05684b90c8e0cbc01e87870126019c748800f00f22e8200bc001058e2d245bf829103e5004e03b8052801b000465a8dad0d9a1e04004c5ed0011001e0008006801700041c986670d9222d2003c2a70b6d00160008211035d000e00280031bfe1c14014400580021ad400580030a9e06b43828043000a202c3cf81fd11f9001600285af0016000c2a786b5035a190c003828d0a9a1de463485ab001a2d54584801315de02a2009c6b5001a2d5400580030a9e06b44458b30800f003435a8006800b000400586b50c86000c2a781ad0e0a003402184b71ce2090468f817b0c0e183417f86850d0e3a2426f8005000f0ddc24340058002128403d814b01be15f403740038002003400586b50086005c001829d000a004c00382411a3e181c30686850d4a01ec38e834b069e1032003c00100161ad4321801700060a7400286750e6600342d580071d12000400b8003053a1ad40218c1d004d004e3808486800f024438682f4800b1ad433585410baa3842001c017001a002c35a864300062b2433a8cc30b6615042ee80131c21000e0668017001a002c35a8643096e19ac0018e711a3e05ec303860d17021a14744848d000e3b544bd84fd01820592001c5ab0b5e000c00b866b001a002c35a864300860014744830f14bd00162d984b70c1e02440d88da700d219fc03d82af1dea103403b8163190e028c0074003802e19ac066800d00161ad432184b71fce317c3868503074e057400180051262374c69f80e51aae023c6c48c5700f60e342f080090ae200845148397146604a44ec40178016375432186b50cf21b7430a81af00162e3c6ea4013813e0abc0d88c610e5d003635a800d0016190c3ae867d052600a435a8e050c8619f41498675096e02b417e8cb51fba155460e8ab7093e09fc2f7850100560e32006c001001612dc35a86430eba19f4006829b021e1714329801717862c24062850d03e62824009836d15bd005e005800d00461ad4321875d0cfa0a6c14c8013002e01ec010401380021ad400586430eba003433a80250a060674748880d04c6039426d8c250025008e0008d3f0b661a241c782408043000440580430582231446588c7117e02046ff8882802f002c35a86430eba19f400684b70536043c00085c501ca031419b808d00720bfc4738439072a133411681911441003600086b50016190c3ae867d00860a740f68153028e0034163880a801b000400680f10bc613ec764400b8002002c00b84850086008c01088fc8047010c00586b508ee24d42428877012a2a32005c001090a1114021800b1a7e16cc250824102960f82005c6b5005e1ab4164802d196a37fc00b8481090a11dc0058023058e01ea011c6b508ee) (ReplayFast.packedGroup 5 0xa443e6800b04ca000442280390ff60e2416886831ac618d41888ce71062129c38d843d1046346465f83d910310016004884100220012004c00304ca00044228039001220dc0088cc91079002600586530162000c0048030801b20c45f4874f0e42359a004c001108a00e4001826500120b6c7d840098002211401c82db001600241188001108a00e478287b717e21fec17b8653097600bc547400b8f3e004c3cf80ed106e000c149829b0fda00543e64003801600044228003108200e416d800d107a004441b802f1f4e006c1428315172207840708a3d038a3b8c3c58d0900f6165c735401b849e002a006c003108200044228f6f0071002e00188410002211401c800b002203b441e8d390f3d002e3db800304722102001c003000b20f4000884500723e7416d85a1000a09dc18a8d410e321c7c3db8cf31a1203a40168836800b000442280390f3e001407680e5106220dc31087b6800700044228039002220dc00687ed00061e7c002848510622fa43a1874f0e42002c3db8eb3086e1fec154832900361f342a78571006e266c7d0401b8002211401c82750e45002e1278003800620c40008845002220dc01c800b1fe21fea005c00b002220dc001883117d21d1429a84a508d602c400687ed0c8e00e417b8277034e337c05084250c3a35b440c850b06be0d742a78d61172a180c185400b802220dc001883117d21d1c68c803905be1eda001c0b10022009c01c827708ee106400687ed0c8e004441b8001097202b41978003007e05a400d82f70a6e1944005401b8072000442282db0ff60e2431a831116fe2e1c24587190056074438882ac800700e413b800d0fda004441b8001108a1f3400d87fb071218d400f8002803702b425c82f70a09005601c826d00022114002883108be079421d400d800221140088837001a1e7c00d80051062117c70f8014800b1e7c00080e51e2e00143db401b80022114245848901a60d32006c03900022114133863f05ae0044003c83708d6302402382c7097e000e253807b1045000601c80070fda099c006879f0026000c41e8001106e247438f8d0917d2123c23388311e5a208a009c0131081003600387ed0072000441b846b00361d0c3a3874f0e161d0468c872117fe3d9c41e800d08d631d410f80288037000441b846b0072001c3f68be91afe12fc41883e3094e208c010882d197e01ec40c81e108ce006c41e80d910810086000883708d612fc253882317d220c46bf83eb1f6d00360018840800f003401c80010f6e20dc16c80210f9a0794003879f013211ac1408ed6800f0084003884100721f340f2800d0f6e0b6432780a50006)) (q (ReplayFast.packedGroup 3 0x343f680030b221fea001c0071062000c00288368007002c2328001108a00343f6863f00720b5c00182651812011c5f440078002211400687ed0c7e00e416b800b0006099400487b701d2001a004c003001a002c05880091082007400088450fda18fc01c82d704ca233400c88a1192620dc68c8217002220f46eb8c05016a206421880450aa60ccc785882307d220b2006c00b01620014013800b000a20dc004884100060a443e68001108a00e40068001108a00e416d801300122104134841905ee02b425c800305221f341328039001e36bc2be873703d2005a007c0130012003c4204013800a20dc00488410006) (ReplayFast.packedGroup 0 0x88450072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23621 : (runProg 6 (evenMask 217) (s23621,get4 s23621 0) p23621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h80 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u23 := (R (R (R (R (R Z4824 u8 8) u62 62) u72 72) u87 87) u126 126)
  have good : Claims4 f s23621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4860 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1293,(R Z6850 u94 94),Z1293,Z1293⟩,Z2081,Z2885⟩,⟨⟨(R u23 Z320 23),Z5203,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1430,(R Z7255 u74 74),Z1430,Z1430⟩,(R u107 Z2276 107),Z3105⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5754,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1620 u87 87),(R Z7533 u94 94),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2556 113),Z3517⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z6404,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1880,(R Z7735 u94 94),Z1880,Z1880⟩,(R Z2760 u62 62),Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4879 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u26 Z1318 26),Z7077,(R u26 Z1318 26),(R u26 Z1318 26)⟩,Z2175,Z2960⟩,⟨⟨(R u107 Z545 107),(R (R Z5283 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1462 u90 90),Z7403,(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u109 Z2325 109),Z3244⟩,⟨⟨Z995,Z5810,Z995,Z995⟩,⟨(R u80 Z1668 80),(R Z7596 u64 64),(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 Z2617 113),Z3619⟩,⟨⟨Z1125,(R Z6490 u64 64),Z1125,Z1125⟩,⟨(R Z1939 u97 97),(R Z7768 u64 64),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u23 Z2796 23),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4901 u8 8) u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1387,(R Z7139 u94 94),Z1387,Z1387⟩,(R u107 Z2226 107),(R u107 Z3028 107)⟩,⟨⟨(R u80 Z597 80),Z5379,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u26 Z1520 26),(R Z7435 u94 94),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R (R Z2459 u16 16) u64 64),Z3308⟩,⟨⟨Z1017,(R (R Z5866 u62 62) u126 126),Z1017,Z1017⟩,⟨(R Z1780 u97 97),Z7644,(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2665,Z3756⟩,⟨⟨(R u23 Z1156 23),(R (R Z6598 u64 64) u94 94),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2018,(R Z7788 u94 94),Z2018,Z2018⟩,(R Z2838 u87 87),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5016,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1411,(R Z7204 u74 74),Z1411,Z1411⟩,(R u43 Z2244 43),Z3080⟩,⟨⟨(R u80 Z758 80),(R (R Z5700 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1584,Z7463,Z1584,Z1584⟩,Z2522,Z3436⟩,⟨⟨Z1033,(R (R Z6230 u64 64) u74 74),Z1033,Z1033⟩,⟨Z1856,(R Z7677 u64 64),Z1856,Z1856⟩,(R u49 Z2682 49),Z3816⟩,⟨⟨(R u23 Z1203 23),Z6780,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2048,(R Z7851 u64 64),Z2048,Z2048⟩,Z2869,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4865 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z6855 u64 64) u94 94),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,Z2089,Z2889⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5248,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1444,(R (R Z7262 u74 74) u94 94),Z1444,Z1444⟩,(R u45 Z2300 45),(R u109 Z3147 109)⟩,⟨⟨Z970,Z5760,Z970,Z970⟩,⟨Z1625,(R (R Z7538 u64 64) u94 94),Z1625,Z1625⟩,(R u49 Z2576 49),Z3546⟩,⟨⟨Z1096,(R Z6416 u94 94),Z1096,Z1096⟩,⟨Z1884,(R Z7739 u94 94),Z1884,Z1884⟩,Z2772,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4885 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1322 26),Z7090,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R Z2202 u110 110),(R Z2993 u126 126)⟩,⟨⟨(R u107 Z554 107),Z5299,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z7414 u94 94),Z1466,Z1466⟩,(R u45 Z2334 45),Z3255⟩,⟨⟨Z999,Z5831,Z999,Z999⟩,⟨Z1731,(R Z7600 u94 94),Z1731,Z1731⟩,Z2646,Z3639⟩,⟨⟨(R u70 Z1133 70),(R Z6534 u94 94),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1967 u6 6),(R Z7774 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2808,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4940,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1392,(R (R Z7144 u64 64) u94 94),Z1392,Z1392⟩,(R u107 Z2230 107),(R u107 Z3037 107)⟩,⟨⟨(R u80 Z610 80),Z5409,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1572,Z7447,Z1572,Z1572⟩,(R u80 Z2481 80),(R Z3314 u126 126)⟩,⟨⟨Z1021,(R Z6102 u74 74),Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R Z7652 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2669,Z3761⟩,⟨⟨(R u23 Z1160 23),Z6694,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2025,(R (R Z7793 u64 64) u94 94),Z2025,Z2025⟩,Z2843,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5024,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1416 26),(R Z7223 u74 74),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u43 Z2248 43),Z3091⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5709,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u23 Z1589 23),(R Z7478 u64 64),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2527 49),Z3462⟩,⟨⟨Z1037,Z6304,Z1037,Z1037⟩,⟨Z1864,Z7683,Z1864,Z1864⟩,(R u113 Z2712 113),Z3829⟩,⟨⟨Z1212,Z6789,Z1212,Z1212⟩,Z2052,Z2873,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4869 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1310 26),(R Z6880 u64 64),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R Z2099 u72 72),(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),Z5263,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1448,(R (R Z7282 u64 64) u74 74),Z1448,Z1448⟩,(R u45 Z2308 45),Z3211⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5772 u62 62) u126 126),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7569 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3589⟩,⟨⟨Z1102,Z6462,Z1102,Z1102⟩,⟨Z1888,(R Z7747 u64 64),Z1888,Z1888⟩,(R Z2781 u126 126),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1326 26),Z7110,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u43 Z2212 43),(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z565,Z5307,Z565,Z565⟩,⟨Z1505,Z7419,Z1505,Z1505⟩,(R u45 (R u43 Z2395 43) 45),Z3262⟩,⟨⟨Z1003,(R (R Z5848 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1756 u33 33),(R (R Z7604 u64 64) u94 94),(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2652,Z3672⟩,⟨⟨(R Z1143 u94 94),(R Z6566 u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1979 70),(R Z7778 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2819,(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4993,Z175,Z175⟩,⟨Z1397,(R Z7190 u74 74),Z1397,Z1397⟩,(R u107 Z2235 107),(R u107 Z3045 107)⟩,⟨⟨Z724,(R (R Z5508 u62 62) u126 126),Z724,Z724⟩,⟨Z1576,(R Z7453 u94 94),Z1576,Z1576⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3339⟩,⟨⟨Z1025,(R Z6174 u74 74),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z7657 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3767⟩,⟨⟨(R u23 Z1164 23),(R Z6706 u64 64),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2032,(R Z7811 u64 64),Z2032,Z2032⟩,Z2850,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5037,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1420,(R Z7236 u74 74),Z1420,Z1420⟩,(R u43 Z2252 43),Z3097⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z5723 u62 62) u126 126),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1599,(R Z7485 u64 64),Z1599,Z1599⟩,(R u49 Z2532 49),Z3467⟩,⟨⟨Z1041,(R Z6314 u94 94),Z1041,Z1041⟩,⟨Z1870,Z7695,Z1870,Z1870⟩,(R u113 Z2719 113),Z3859⟩,⟨⟨Z1245,(R Z6809 u94 94),Z1245,Z1245⟩,Z2060,Z2877,(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1314 26),Z7068,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u109 (R u107 Z2129 107) 109),(R u113 Z2937 113)⟩,⟨⟨(R u43 Z519 43),Z5272,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1458,(R (R Z7291 u64 64) u74 74),Z1458,Z1458⟩,(R u109 Z2319 109),(R Z3236 u64 64)⟩,⟨⟨Z990,Z5782,Z990,Z990⟩,⟨(R u80 Z1657 80),Z7576,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2612 113),Z3614⟩,⟨⟨Z1110,Z6478,Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z7757,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2785 u126 126),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4897 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,(R Z7128 u94 94),Z1381,Z1381⟩,(R u43 Z2222 43),(R u43 Z3009 43)⟩,⟨⟨(R Z588 u16 16),Z5358,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z7425 u94 94),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3297⟩,⟨⟨Z1007,(R (R Z5858 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1772,Z7627,Z1772,Z1772⟩,Z2661,Z3708⟩,⟨⟨(R u23 Z1152 23),(R Z6588 u94 94),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1990 u110 110),(R Z7783 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2834,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5001,Z187,Z187⟩,⟨Z1403,(R Z7198 u74 74),Z1403,Z1403⟩,(R u107 Z2240 107),(R Z3074 u64 64)⟩,⟨⟨(R Z749 u16 16),Z5669,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1580 23),(R Z7457 u94 94),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2511 113),Z3359⟩,⟨⟨Z1029,(R Z6190 u74 74),Z1029,Z1029⟩,⟨Z1847,(R Z7666 u64 64),Z1847,Z1847⟩,Z2677,Z3799⟩,⟨⟨(R u23 Z1168 23),Z6736,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2043,Z7837,Z2043,Z2043⟩,Z2859,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z5050,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1426 26),(R Z7246 u74 74),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u107 Z2272 107),Z3101⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5741 u62 62) u126 126),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1611,(R Z7513 u94 94),Z1611,Z1611⟩,(R u113 Z2552 113),Z3495⟩,⟨⟨Z1076,(R Z6346 u64 64),Z1076,Z1076⟩,⟨Z1876,(R (R Z7704 u64 64) u94 94),Z1876,Z1876⟩,Z2731,Z3864⟩,⟨⟨(R (R Z1252 u72 72) u87 87),Z6825,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,Z2076,Z2881,(R (R Z4856 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4861 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z6851 u94 94),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,Z2083,Z2886⟩,⟨⟨Z341,(R (R Z5206 u62 62) u126 126),Z341,Z341⟩,⟨Z1431,(R (R Z7257 u74 74) u94 94),Z1431,Z1431⟩,(R u107 Z2277 107),(R u45 Z3121 45)⟩,⟨⟨Z936,Z5756,Z936,Z936⟩,⟨(R Z1622 u87 87),(R Z7534 u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2557 113),Z3521⟩,⟨⟨(R Z1093 u81 81),Z6406,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1881,(R Z7736 u94 94),Z1881,Z1881⟩,Z2763,Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 Z1319 26),Z7078,(R u26 Z1319 26),(R u26 Z1319 26)⟩,Z2176,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z547 107),Z5284,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1463 u90 90),Z7411,(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3246⟩,⟨⟨Z996,(R (R Z5812 u62 62) u126 126),Z996,Z996⟩,⟨(R u80 Z1670 80),(R Z7597 u94 94),(R u80 Z1670 80),(R u80 Z1670 80)⟩,Z2626,Z3620⟩,⟨⟨(R u70 Z1127 70),(R Z6492 u64 64),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1943,(R Z7771 u94 94),Z1943,Z1943⟩,(R u23 Z2797 23),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4902 u8 8) u72 72),Z139,Z139⟩,⟨Z1388,(R Z7140 u94 94),Z1388,Z1388⟩,(R u107 Z2227 107),(R u107 Z3031 107)⟩,⟨⟨Z599,Z5392,Z599,Z599⟩,⟨Z1521,Z7442,Z1521,Z1521⟩,(R (R Z2460 u16 16) u64 64),(R Z3311 u126 126)⟩,⟨⟨Z1018,Z5867,Z1018,Z1018⟩,⟨(R Z1781 u97 97),Z7646,(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2666,Z3758⟩,⟨⟨(R u23 Z1157 23),(R (R Z6599 u64 64) u94 94),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2020,(R (R Z7790 u64 64) u94 94),Z2020,Z2020⟩,(R Z2839 u87 87),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5018,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1412,(R (R Z7206 u74 74) u94 94),Z1412,Z1412⟩,(R u43 Z2245 43),Z3085⟩,⟨⟨(R Z776 u77 77),Z5701,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u23 Z1586 23),Z7464,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2523 49),Z3437⟩,⟨⟨Z1034,Z6298,Z1034,Z1034⟩,⟨Z1858,Z7678,Z1858,Z1858⟩,(R u49 Z2688 49),Z3817⟩,⟨⟨(R u23 Z1205 23),Z6781,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2049,(R Z7852 u64 64),Z2049,Z2049⟩,Z2870,(R (R Z4841 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1306 u81 81),Z6858,(R Z1306 u81 81),(R Z1306 u81 81)⟩,Z2092,Z2890⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5253,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1445,(R (R Z7263 u74 74) u94 94),Z1445,Z1445⟩,(R u45 Z2301 45),(R u109 Z3150 109)⟩,⟨⟨Z971,Z5763,Z971,Z971⟩,⟨Z1627,Z7541,Z1627,Z1627⟩,(R u49 Z2577 49),Z3572⟩,⟨⟨Z1097,Z6434,Z1097,Z1097⟩,⟨Z1885,(R (R Z7740 u64 64) u94 94),Z1885,Z1885⟩,Z2773,Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4886 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1323 26),(R Z7098 u94 94),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R (R Z2203 u74 74) u110 110),(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5301 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,Z7415,Z1489,Z1489⟩,(R u45 (R u43 Z2383 43) 45),Z3258⟩,⟨⟨Z1000,(R (R Z5835 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1742,(R Z7601 u94 94),Z1742,Z1742⟩,Z2648,Z3641⟩,⟨⟨Z1134,Z6542,Z1134,Z1134⟩,⟨Z1970,(R (R Z7775 u64 64) u94 94),Z1970,Z1970⟩,Z2815,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4942,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1393,(R Z7151 u64 64),Z1393,Z1393⟩,(R u107 Z2232 107),(R u107 Z3041 107)⟩,⟨⟨Z611,(R (R Z5410 u62 62) u126 126),Z611,Z611⟩,⟨Z1573,Z7449,Z1573,Z1573⟩,(R Z2482 u110 110),Z3315⟩,⟨⟨Z1022,Z6110,Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R Z7653 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670,Z3762⟩,⟨⟨(R u23 Z1161 23),Z6696,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2026,(R Z7794 u94 94),Z2026,Z2026⟩,Z2844,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5026,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1417 26),(R (R Z7226 u64 64) u74 74),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u43 Z2249 43),Z3093⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5712,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u23 Z1590 23),Z7479,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2528 49),Z3463⟩,⟨⟨Z1038,Z6306,Z1038,Z1038⟩,⟨Z1866,(R Z7684 u64 64),Z1866,Z1866⟩,(R u113 Z2713 113),Z3830⟩,⟨⟨(R Z1227 u8 8),(R Z6797 u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2054,Z2874,(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4870 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1311 26),(R Z7038 u74 74),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R Z2100 u72 72),(R u113 Z2924 113)⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5265,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1449,(R (R Z7286 u64 64) u74 74),Z1449,Z1449⟩,(R u45 Z2309 45),(R Z3232 u64 64)⟩,⟨⟨(R Z986 u81 81),(R (R Z5777 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7570,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2603 113),Z3591⟩,⟨⟨Z1104,Z6464,Z1104,Z1104⟩,⟨Z1889,Z7750,Z1889,Z1889⟩,(R Z2782 u126 126),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4894 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1327 26),Z7113,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u43 Z2213 43),(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z579,(R (R Z5310 u62 62) u126 126),Z579,Z579⟩,⟨Z1507,Z7420,Z1507,Z1507⟩,(R u109 (R u107 Z2409 107) 109),Z3263⟩,⟨⟨Z1004,Z5849,Z1004,Z1004⟩,⟨Z1768,Z7608,Z1768,Z1768⟩,Z2653,Z3680⟩,⟨⟨(R u23 Z1149 23),(R Z6574 u94 94),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u70 Z1982 70),(R Z7779 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2821,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4994,Z176,Z176⟩,⟨Z1398,(R Z7191 u74 74),Z1398,Z1398⟩,(R u107 Z2236 107),Z3052⟩,⟨⟨(R Z746 u16 16),Z5653,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1577 23),(R Z7454 u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2506 113),Z3351⟩,⟨⟨Z1026,(R Z6176 u74 74),Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R Z7658 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2674,Z3793⟩,⟨⟨(R u23 Z1165 23),(R Z6710 u64 64),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2035,(R Z7822 u64 64),Z2035,Z2035⟩,Z2852,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5042,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1423,(R Z7238 u74 74),Z1423,Z1423⟩,(R u107 Z2269 107),Z3098⟩,⟨⟨(R u26 Z894 26),Z5727,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1602,(R Z7488 u64 64),Z1602,Z1602⟩,(R u113 Z2549 113),Z3488⟩,⟨⟨Z1042,(R Z6316 u94 94),Z1042,Z1042⟩,⟨Z1873,(R Z7696 u64 64),Z1873,Z1873⟩,(R u113 Z2720 113),Z3860⟩,⟨⟨(R (R Z1248 u72 72) u87 87),Z6814,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,Z2061,Z2878,(R (R Z4851 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4875 u8 8) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z1315 26),Z7069,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 (R u107 Z2140 107) 109),Z2942⟩,⟨⟨(R u43 Z522 43),(R (R Z5275 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1459,(R (R Z7292 u64 64) u74 74),Z1459,Z1459⟩,(R u109 Z2320 109),Z3239⟩,⟨⟨Z991,(R (R Z5786 u62 62) u126 126),Z991,Z991⟩,⟨(R u80 Z1659 80),(R Z7577 u64 64),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2613 113),Z3616⟩,⟨⟨Z1113,Z6480,Z1113,Z1113⟩,⟨(R u109 Z1924 109),(R Z7758 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2786 u126 126),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4898 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,Z7131,Z1382,Z1382⟩,(R u43 Z2223 43),(R u43 Z3011 43)⟩,⟨⟨(R Z590 u16 16),Z5360,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1516 u77 77) u94 94),Z7430,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,Z2435,Z3298⟩,⟨⟨Z1008,(R (R Z5860 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1774,Z7628,Z1774,Z1774⟩,Z2662,Z3715⟩,⟨⟨(R u23 Z1153 23),(R Z6594 u94 94),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1996,(R Z7784 u94 94),Z1996,Z1996⟩,(R Z2835 u87 87),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5007,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1404,(R Z7199 u74 74),Z1404,Z1404⟩,(R u107 Z2241 107),(R Z3075 u64 64)⟩,⟨⟨Z750,(R (R Z5670 u62 62) u126 126),Z750,Z750⟩,⟨(R u23 Z1581 23),(R Z7458 u94 94),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2512 113),Z3432⟩,⟨⟨Z1030,(R Z6196 u74 74),Z1030,Z1030⟩,⟨Z1849,Z7673,Z1849,Z1849⟩,Z2678,Z3800⟩,⟨⟨(R u23 Z1171 23),(R Z6739 u94 94),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2044,(R Z7842 u64 64),Z2044,Z2044⟩,(R Z2865 u64 64),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5054 u62 62) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1427 26),(R (R Z7247 u64 64) u74 74),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u107 Z2273 107),Z3102⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5744,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1614,(R Z7522 u94 94),Z1614,Z1614⟩,(R u113 Z2553 113),Z3496⟩,⟨⟨Z1077,(R Z6348 u64 64),Z1077,Z1077⟩,⟨Z1877,(R Z7711 u64 64),Z1877,Z1877⟩,Z2750,Z3866⟩,⟨⟨Z1254,(R Z6839 u94 94),Z1254,Z1254⟩,Z2077,Z2882,(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4863 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z6852 u94 94),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,Z2086,Z2887⟩,⟨⟨Z344,Z5221,Z344,Z344⟩,⟨Z1432,(R (R Z7258 u74 74) u94 94),Z1432,Z1432⟩,(R u107 Z2278 107),(R u109 Z3143 109)⟩,⟨⟨(R u23 Z941 23),Z5758,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1623 u87 87),(R Z7535 u94 94),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2558 113),Z3540⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z6410,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1882,(R Z7737 u94 94),Z1882,Z1882⟩,Z2764,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4882 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1320 26),Z7083,(R u26 Z1320 26),(R u26 Z1320 26)⟩,Z2177,Z2975⟩,⟨⟨(R u107 Z548 107),(R (R Z5290 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1464,Z7412,Z1464,Z1464⟩,(R u45 Z2330 45),Z3250⟩,⟨⟨Z997,(R (R Z5816 u62 62) u126 126),Z997,Z997⟩,⟨(R u80 Z1671 80),(R Z7598 u94 94),(R u80 Z1671 80),(R u80 Z1671 80)⟩,Z2628,Z3633⟩,⟨⟨Z1128,(R Z6498 u94 94),Z1128,Z1128⟩,⟨Z1955,(R Z7772 u94 94),Z1955,Z1955⟩,(R u23 Z2803 23),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),Z141,Z141⟩,⟨Z1389,(R Z7141 u94 94),Z1389,Z1389⟩,(R u107 Z2228 107),(R u107 Z3033 107)⟩,⟨⟨(R u80 Z608 80),(R (R Z5395 u62 62) u126 126),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u26 Z1524 26),(R Z7443 u64 64),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u80 Z2479 80),(R Z3312 u126 126)⟩,⟨⟨Z1019,(R (R Z5871 u62 62) u126 126),Z1019,Z1019⟩,⟨(R Z1782 u97 97),Z7647,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2667,Z3759⟩,⟨⟨(R u23 Z1158 23),(R (R Z6600 u64 64) u94 94),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2021,(R Z7791 u94 94),Z2021,Z2021⟩,Z2840,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5019 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,(R Z7215 u74 74),Z1413,Z1413⟩,(R u43 Z2246 43),Z3087⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z5705 u62 62) u126 126),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u23 Z1587 23),(R Z7467 u64 64),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u49 Z2525 49),Z3439⟩,⟨⟨Z1035,Z6300,Z1035,Z1035⟩,⟨Z1859,Z7679,Z1859,Z1859⟩,(R u49 Z2694 49),Z3818⟩,⟨⟨(R u23 Z1206 23),(R Z6784 u94 94),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2050,Z2871,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4867 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1308 26),(R Z6862 u64 64),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2097 u72 72),Z2891⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5257,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1446,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1446,Z1446⟩,(R u45 Z2306 45),(R u109 Z3151 109)⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5767,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1630,(R Z7545 u64 64),Z1630,Z1630⟩,(R u49 Z2579 49),Z3575⟩,⟨⟨Z1099,(R Z6458 u94 94),Z1099,Z1099⟩,⟨Z1886,Z7742,Z1886,Z1886⟩,Z2776,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1324 26),Z7103,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R (R Z2204 u74 74) u110 110),(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z5305 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,Z7417,Z1490,Z1490⟩,(R u45 (R u43 Z2393 43) 45),Z3260⟩,⟨⟨Z1001,(R (R Z5837 u62 62) u126 126),Z1001,Z1001⟩,⟨(R Z1754 u33 33),(R Z7602 u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2650,Z3654⟩,⟨⟨(R u70 Z1137 70),Z6556,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1973 70),(R Z7776 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2816,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4949,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1394,(R Z7188 u74 74),Z1394,Z1394⟩,(R u107 Z2233 107),(R u107 Z3042 107)⟩,⟨⟨(R Z615 u74 74),(R (R Z5417 u62 62) u126 126),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u23 Z1574 23),Z7451,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u49 Z2490 49),(R Z3316 u126 126)⟩,⟨⟨Z1023,Z6126,Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R Z7655 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2671,Z3763⟩,⟨⟨(R u23 Z1162 23),(R Z6698 u64 64),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2028,(R (R Z7795 u64 64) u94 94),Z2028,Z2028⟩,Z2846,(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5031,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1418,(R (R Z7229 u74 74) u94 94),Z1418,Z1418⟩,(R u43 Z2250 43),Z3094⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5715 u62 62) u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1591,Z7483,Z1591,Z1591⟩,(R u49 Z2529 49),Z3464⟩,⟨⟨Z1039,Z6310,Z1039,Z1039⟩,⟨Z1867,(R Z7686 u64 64),Z1867,Z1867⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨Z1240,Z6798,Z1240,Z1240⟩,Z2055,Z2875,(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4871 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1312 26),(R Z7039 u74 74),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R Z2101 u72 72),(R u113 Z2928 113)⟩,⟨⟨(R u26 Z475 26),(R (R Z5266 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1456,(R Z7288 u74 74),Z1456,Z1456⟩,(R u45 Z2310 45),(R Z3234 u64 64)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5780,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7573,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2604 113),Z3595⟩,⟨⟨Z1106,Z6466,Z1106,Z1106⟩,⟨Z1890,Z7754,Z1890,Z1890⟩,Z2783,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4895 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,(R Z7117 u64 64),Z1360,Z1360⟩,(R u43 Z2214 43),Z2999⟩,⟨⟨(R Z586 u16 16),Z5311,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,(R Z7422 u64 64),Z1510,Z1510⟩,(R u109 (R u107 Z2419 107) 109),Z3295⟩,⟨⟨Z1005,(R (R Z5855 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1769,Z7619,Z1769,Z1769⟩,Z2654,Z3684⟩,⟨⟨(R u23 Z1150 23),(R Z6578 u94 94),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u70 Z1985 70),(R (R Z7781 u64 64) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2827,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4999,Z177,Z177⟩,⟨Z1399,(R Z7192 u74 74),Z1399,Z1399⟩,(R u107 Z2238 107),Z3067⟩,⟨⟨(R Z747 u16 16),Z5658,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R Z7455 u94 94),Z1578,Z1578⟩,(R u113 Z2507 113),Z3352⟩,⟨⟨Z1027,(R Z6182 u74 74),Z1027,Z1027⟩,⟨(R Z1833 u97 97),(R (R Z7659 u64 64) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2675,Z3794⟩,⟨⟨(R u23 Z1166 23),Z6733,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2038,Z7833,Z2038,Z2038⟩,Z2853,(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5048,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1424 26),(R (R Z7239 u74 74) u94 94),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u107 Z2270 107),Z3099⟩,⟨⟨(R Z906 u17 17),(R (R Z5730 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1605,(R Z7492 u94 94),Z1605,Z1605⟩,(R u113 Z2550 113),Z3489⟩,⟨⟨(R u23 Z1044 23),Z6334,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1874,(R Z7702 u94 94),Z1874,Z1874⟩,(R u113 Z2725 113),Z3861⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R Z6817 u64 64),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,Z2063,Z2879,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4876 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1316 26),Z7071,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 (R u107 Z2141 107) 109),Z2946⟩,⟨⟨(R u43 Z531 43),Z5276,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),Z7400,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u109 Z2322 109),Z3241⟩,⟨⟨Z992,(R (R Z5788 u62 62) u126 126),Z992,Z992⟩,⟨Z1660,(R Z7588 u94 94),Z1660,Z1660⟩,(R u113 Z2614 113),Z3617⟩,⟨⟨Z1122,Z6486,Z1122,Z1122⟩,⟨(R u109 Z1930 109),Z7764,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R Z7136 u64 64),Z1383,Z1383⟩,(R u43 Z2224 43),(R u43 Z3016 43)⟩,⟨⟨(R Z591 u16 16),Z5368,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z7433 u64 64),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,(R Z2457 u16 16),Z3299⟩,⟨⟨Z1009,(R (R Z5862 u62 62) u126 126),Z1009,Z1009⟩,⟨(R Z1778 u97 97),(R Z7629 u64 64),(R Z1778 u97 97),(R Z1778 u97 97)⟩,Z2663,Z3716⟩,⟨⟨(R u23 Z1154 23),(R Z6596 u94 94),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2006,(R (R Z7786 u64 64) u94 94),Z2006,Z2006⟩,(R Z2836 u87 87),(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5010 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1409,(R Z7200 u74 74),Z1409,Z1409⟩,Z2242,(R Z3077 u64 64)⟩,⟨⟨(R u80 Z755 80),Z5671,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1582,(R Z7459 u94 94),Z1582,Z1582⟩,(R u113 Z2515 113),Z3433⟩,⟨⟨Z1031,(R (R Z6198 u74 74) u94 94),Z1031,Z1031⟩,⟨Z1850,Z7674,Z1850,Z1850⟩,Z2679,Z3811⟩,⟨⟨(R u23 Z1173 23),Z6743,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2046,Z7843,Z2046,Z2046⟩,Z2867,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5056 u62 62) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1428 26),(R (R Z7248 u74 74) u94 94),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u107 Z2274 107),Z3103⟩,⟨⟨(R Z932 u81 81),(R (R Z5745 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1617,(R Z7531 u94 94),Z1617,Z1617⟩,(R u113 Z2554 113),Z3498⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z6354,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1878,(R Z7732 u64 64),Z1878,Z1878⟩,(R Z2756 u62 62),Z3868⟩,⟨⟨(R u26 Z1255 26),(R Z6847 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,Z2078,Z2883,(R (R Z4858 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4864 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z6853 u94 94),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,Z2087,Z2888⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5247,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1433,(R (R Z7261 u74 74) u94 94),Z1433,Z1433⟩,(R u45 Z2299 45),(R u109 Z3145 109)⟩,⟨⟨(R Z960 u17 17),(R (R Z5759 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1624 u87 87),(R Z7536 u94 94),(R Z1624 u87 87),(R Z1624 u87 87)⟩,Z2574,Z3543⟩,⟨⟨Z1095,(R Z6414 u94 94),Z1095,Z1095⟩,⟨Z1883,(R Z7738 u94 94),Z1883,Z1883⟩,Z2770,Z3883⟩⟩,⟨⟨⟨Z88,(R (R Z4884 u8 8) u72 72),Z88,Z88⟩,⟨(R u26 Z1321 26),(R Z7086 u94 94),(R u26 Z1321 26),(R u26 Z1321 26)⟩,Z2178,Z2986⟩,⟨⟨(R u107 Z551 107),Z5298,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1465 u90 90),Z7413,(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u45 Z2331 45),Z3252⟩,⟨⟨Z998,(R (R Z5830 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1673 u94 94),(R Z7599 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2645,Z3635⟩,⟨⟨(R u70 Z1131 70),Z6526,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1965 u6 6),(R Z7773 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u23 Z2807 23),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z4935 u62 62) u126 126),Z161,Z161⟩,⟨Z1391,(R Z7142 u94 94),Z1391,Z1391⟩,(R u107 Z2229 107),(R u107 Z3035 107)⟩,⟨⟨(R u80 Z609 80),(R (R Z5401 u62 62) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u26 Z1530 26),(R Z7444 u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u80 Z2480 80),(R Z3313 u126 126)⟩,⟨⟨Z1020,(R Z6026 u64 64),Z1020,Z1020⟩,⟨(R u43 Z1789 43),Z7648,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2668,Z3760⟩,⟨⟨(R u23 Z1159 23),(R Z6650 u64 64),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2023,(R Z7792 u94 94),Z2023,Z2023⟩,Z2841,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5022,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1414 26),(R (R Z7218 u74 74) u94 94),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u43 Z2247 43),Z3089⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5707 u62 62) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1588,Z7475,Z1588,Z1588⟩,(R u49 Z2526 49),Z3460⟩,⟨⟨Z1036,Z6302,Z1036,Z1036⟩,⟨Z1862,Z7682,Z1862,Z1862⟩,(R u113 Z2708 113),Z3821⟩,⟨⟨(R u23 Z1210 23),Z6785,(R u23 Z1210 23),(R u23 Z1210 23)⟩,Z2051,Z2872,(R (R Z4844 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4868 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u26 Z1309 26),(R Z6873 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R Z2098 u72 72),Z2892⟩,⟨⟨(R Z352 u87 87),Z5258,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1447,(R (R Z7271 u64 64) u74 74),Z1447,Z1447⟩,(R u45 Z2307 45),(R Z3153 u126 126)⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5769,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1646 u16 16),Z7568,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2588 49),Z3578⟩,⟨⟨Z1100,(R Z6460 u94 94),Z1100,Z1100⟩,⟨Z1887,Z7743,Z1887,Z1887⟩,Z2779,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4891 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1325 26),(R Z7109 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R (R Z2206 u74 74) u110 110),(R Z2996 u90 90)⟩,⟨⟨(R u107 Z558 107),Z5306,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z7418,Z1503,Z1503⟩,(R u45 (R u43 Z2394 43) 45),Z3261⟩,⟨⟨Z1002,(R (R Z5841 u62 62) u126 126),Z1002,Z1002⟩,⟨(R Z1755 u33 33),(R Z7603 u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2651,Z3656⟩,⟨⟨(R u70 Z1140 70),Z6562,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1976 70),(R Z7777 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2818,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4950 u62 62) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1395,(R Z7189 u74 74),Z1395,Z1395⟩,(R u107 Z2234 107),(R u107 Z3044 107)⟩,⟨⟨(R u45 Z634 45),(R (R Z5452 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R Z7452 u64 64),Z1575,Z1575⟩,(R u49 Z2495 49),Z3328⟩,⟨⟨Z1024,(R Z6134 u94 94),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R Z7656 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2672,Z3764⟩,⟨⟨(R u23 Z1163 23),(R Z6700 u64 64),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2029,(R (R Z7796 u64 64) u94 94),Z2029,Z2029⟩,Z2847,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5034 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1419,(R Z7234 u74 74),Z1419,Z1419⟩,(R u43 Z2251 43),Z3096⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5720,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u23 Z1592 23),Z7484,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2530 49),Z3465⟩,⟨⟨Z1040,Z6312,Z1040,Z1040⟩,⟨Z1869,(R Z7688 u94 94),Z1869,Z1869⟩,(R u113 Z2718 113),Z3858⟩,⟨⟨Z1242,(R Z6805 u64 64),Z1242,Z1242⟩,Z2057,Z2876,(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4872 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1313 26),(R (R Z7044 u74 74) u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u45 (R u43 Z2103 43) 45),(R u113 Z2934 113)⟩,⟨⟨Z512,Z5268,Z512,Z512⟩,⟨Z1457,(R (R Z7289 u64 64) u74 74),Z1457,Z1457⟩,(R u45 Z2311 45),(R Z3235 u64 64)⟩,⟨⟨Z989,(R (R Z5781 u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1651 u16 16) u64 64),Z7574,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2605 113),Z3613⟩,⟨⟨Z1108,Z6474,Z1108,Z1108⟩,⟨(R u45 Z1892 45),Z7755,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2784 u126 126),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1362,(R Z7119 u94 94),Z1362,Z1362⟩,(R u43 Z2221 43),(R u43 Z3005 43)⟩,⟨⟨(R Z587 u16 16),Z5353,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1513 u77 77) u94 94),Z7424,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3296⟩,⟨⟨Z1006,Z5856,Z1006,Z1006⟩,⟨Z1771,Z7623,Z1771,Z1771⟩,Z2659,Z3707⟩,⟨⟨(R u23 Z1151 23),(R Z6586 u94 94),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u70 Z1988 70),(R Z7782 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2830,(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z5000 u62 62) u126 126),Z181,Z181⟩,⟨Z1400,(R (R Z7193 u74 74) u94 94),Z1400,Z1400⟩,(R u107 Z2239 107),(R Z3073 u64 64)⟩,⟨⟨(R Z748 u16 16),Z5667,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R Z7456 u94 94),Z1579,Z1579⟩,(R u113 Z2508 113),Z3357⟩,⟨⟨Z1028,(R Z6186 u74 74),Z1028,Z1028⟩,⟨Z1837,Z7663,Z1837,Z1837⟩,Z2676,Z3795⟩,⟨⟨(R u23 Z1167 23),Z6734,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2041,Z7834,Z2041,Z2041⟩,Z2856,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5049 u62 62) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1425 26),(R Z7245 u74 74),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u107 Z2271 107),Z3100⟩,⟨⟨Z922,Z5738,Z922,Z922⟩,⟨Z1610,(R Z7503 u94 94),Z1610,Z1610⟩,(R u113 Z2551 113),Z3491⟩,⟨⟨(R Z1067 u17 17),Z6336,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1875,(R Z7703 u94 94),Z1875,Z1875⟩,(R u113 Z2726 113),Z3863⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z6820 u94 94),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,Z2066,Z2880,(R (R Z4854 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4878 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1317 26),(R Z7073 u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,Z2155,Z2949⟩,⟨⟨(R u107 Z542 107),Z5280,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1461 u90 90),(R Z7402 u94 94),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u109 Z2323 109),Z3242⟩,⟨⟨Z993,Z5808,Z993,Z993⟩,⟨(R u80 Z1661 80),Z7593,(R u80 Z1661 80),(R u80 Z1661 80)⟩,(R u113 Z2616 113),Z3618⟩,⟨⟨(R u70 Z1124 70),Z6488,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1931 109),(R Z7765 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2795,(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4900 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1385,(R Z7137 u94 94),Z1385,Z1385⟩,(R u43 Z2225 43),(R u43 Z3018 43)⟩,⟨⟨(R u80 Z596 80),(R (R Z5371 u62 62) u126 126),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1518 u77 77),Z7434,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R (R Z2458 u16 16) u64 64),Z3307⟩,⟨⟨Z1016,Z5863,Z1016,Z1016⟩,⟨(R Z1779 u97 97),(R Z7643 u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2664,Z3719⟩,⟨⟨(R u23 Z1155 23),(R (R Z6597 u64 64) u94 94),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2017,(R Z7787 u94 94),Z2017,Z2017⟩,(R Z2837 u87 87),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5013,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1410,(R (R Z7201 u64 64) u74 74),Z1410,Z1410⟩,(R u43 Z2243 43),(R Z3078 u64 64)⟩,⟨⟨(R u80 Z756 80),Z5682,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u23 Z1583 23),(R (R Z7460 u64 64) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3434⟩,⟨⟨Z1032,(R (R Z6200 u74 74) u94 94),Z1032,Z1032⟩,⟨Z1853,Z7675,Z1853,Z1853⟩,Z2680,Z3813⟩,⟨⟨Z1201,(R Z6753 u74 74),Z1201,Z1201⟩,⟨Z2047,(R Z7848 u64 64),Z2047,Z2047⟩,Z2868,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5196,Z300,Z300⟩,⟨(R u26 Z1429 26),(R Z7251 u74 74),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u107 Z2275 107),Z3104⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5746,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1619 u87 87),(R Z7532 u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2555 113),Z3500⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R Z6366 u94 94),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1879,(R Z7733 u94 94),Z1879,Z1879⟩,Z2757,Z3875⟩,⟨⟨Z1292,(R Z6849 u94 94),Z1292,Z1292⟩,Z2080,Z2884,(R (R Z4859 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23621 ok23621)
