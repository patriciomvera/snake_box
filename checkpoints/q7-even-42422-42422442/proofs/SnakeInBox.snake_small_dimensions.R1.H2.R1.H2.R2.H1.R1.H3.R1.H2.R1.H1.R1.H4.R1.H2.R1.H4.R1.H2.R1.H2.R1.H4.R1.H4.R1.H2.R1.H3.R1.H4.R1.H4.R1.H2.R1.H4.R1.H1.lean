import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s37016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 8781713118765142343716) (lf 57349)) (node (lf 34637770743847) (lf 783709905562746904) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259970569) (lf 100064014762038) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662957) (lf 1062965524495695952) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 113261375897743) (lf 3506545) (lf 9445561721537805353002) (lf 113261375897743)) (node (lf 133603213598867) (lf 6715398556030482104350) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 954876379156611150) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 792708305234821128) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 8781695110963702595632) (lf 1269907)) (node (lf 1515673) (lf 864791188308672556) (lf 1515673) (lf 1515673)) (node (lf 1007699) (lf 950350790772703252) (lf 1007699) (lf 1007699)) (node (lf 68727732084797) (lf 6789167509130851991566) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15637733541) (lf 105564056043584) (lf 8560172060188781084734) (lf 15637733541)) (node (lf 106115691307167) (lf 7600896323561772761134) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852564517) (lf 1004410480854859824) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 8707691946493453205524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 7674638259462424887334) (lf 2483101701)) (node (lf 105015240155303) (lf 9150422813661565763608) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 927843785336537146) (lf 1925323) (lf 1925323)) (node (lf 110620845065368920025317422) (lf 1153051261139943532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 3391869) (lf 9445615764733333897258) (lf 10134659219)) (node (lf 134152767963284) (lf 819742002056183838) (lf 134152767963284) (lf 134152767963284)) (node (lf 729159) (lf 9298276029010826690656) (lf 729159) (lf 729159)) (node (lf 8523800691) (lf 8707691939896383438856) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140077751713934) (lf 7516741676) (lf 882806686598266936) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 102263037575212) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 1062965521542905892) (lf 8389369941) (lf 8389369941)) (node (lf 140754468946164) (lf 8781451897892126474254) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 15637880969) (lf 1117009268907638868) (lf 8707908152260916215888) (lf 15637880969)) (node (lf 4362592313) (lf 900815590502498350) (lf 4362592313) (lf 4362592313)) (node (lf 7449927719) (lf 1044951123972915250) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 8781397866791225835556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 9002866883166711824422) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 9298059816646293913624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 9298059838636526469184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 8707529810309797806088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295441557) (lf 837759151089598488) (lf 8707664940288851722288) (lf 14295441557)) (node (lf 105015642841255) (lf 900806794409476126) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 74772361216008) (lf 2023647) (lf 2023647)) (node (lf 66527500640313) (lf 7674728314962298044424) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351843) (lf 107214061568046) (lf 8781713129760258621496) (lf 1351843)) (node (lf 68723839311917) (lf 954876376337989676) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 1062972118746890278) (lf 843877) (lf 843877)) (node (lf 70927023808609) (lf 8560226076996030562318) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 90068884532266470469812234) (lf 711652306961285144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1153027620231119024) (lf 9150593962542034059310) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108807751488355205487820872) (lf 116011630624828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 8707655926492527198244) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 7674638261661448142890) (lf 5033517067)) (node (lf 11216124835161333678124) (lf 83571340345368) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510223439) (lf 1116998269160849472) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991998988336) (lf 7674593206973476683784) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759301653) (lf 107212585287704) (lf 1071953475719888944) (lf 31337759301653)) (node (lf 1405158271937331224) (lf 86869875228702) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8120901657) (lf 1004396184921784334) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 666610814203101198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10847144912192639614982) (lf 927848738104918074) (lf 1044949469739221052) (lf 10847144912192639614982)) (node (lf 34638576148511) (lf 8456634412) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 1044957720505810986) (lf 1990891) (lf 1990891)) (node (lf 141304224751809) (lf 747678906030800916) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 59927477755949) (lf 864774695634173976) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 864791191529979958) (lf 5302198343) (lf 5302198343)) (node (lf 7315742795) (lf 1004417078864248894) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 1153011673150750756) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 90119) (lf 3277119) (lf 6567806593440074252326) (lf 90119)) (node (lf 61027123585067) (lf 7084369463003828371480) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 7600923351756606799930) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148749317144620) (lf 1153037517043269712) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435940873) (lf 3342709) (lf 1044928579018129450) (lf 5435940873)) (node (lf 16443187379) (lf 7600842271570151194654) (lf 16443187379) (lf 16443187379)) (node (lf 102762974726248130400632900) (lf 1008919574685155406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 8707655911099364409352) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627475) (lf 107214597963820) (lf 9445795912016963928112) (lf 12550627475)) (node (lf 16711688377) (lf 1008906378532012076) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608356753915930) (lf 1062965520469164052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 8560054940210190172174) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416508041) (lf 1008916280780783688) (lf 8707800055974254477374) (lf 12416508041)) (node (lf 105015642808479) (lf 9150422825756193669166) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241477) (lf 1044957720908464176) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1044916484390223892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 801731997163995174) (lf 4630814725)) (node (lf 131404458762415) (lf 7600923333064909127704) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663173) (lf 9298167921729048674362) (lf 1663173) (lf 1663173)) (node (lf 131407344877774) (lf 1153052361456877678) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9445669807928862441514) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 837756399626174494) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 136347898544240) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 855758700152324104) (lf 16712130791) (lf 16712130791))) (node (node (lf 532511) (lf 138549404860460) (lf 1071957873766400056) (lf 532511)) (node (lf 138001528610987) (lf 1008911876090232876) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 1153037514090479652) (lf 778271) (lf 778271)) (node (lf 70927023726655) (lf 882783596854083598) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1044936279761125512) (lf 123158389456992) (lf 9445795929609149972560) (lf 1044936279761125512)) (node (lf 70922862567481) (lf 7822347324439237607470) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577798375) (lf 122607895019576) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 765702100633337892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3375457) (lf 8560226090190170095654) (lf 1122313)) (node (lf 8781505959233624260750) (lf 9298086838244058185752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 9150512907644345892928) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084186217) (lf 7010501413119470108680) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3691241495) (lf 900809545872900120) (lf 7231952435987167510576) (lf 3691241495)) (node (lf 135801968418983) (lf 927828392173748254) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 936823494854443016) (lf 2023575) (lf 2023575)) (node (lf 113643491687329514818043960) (lf 8560226073697495678984) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351717) (lf 878307492667850806) (lf 882809985133166652) (lf 1351717)) (node (lf 1423205656265465900) (lf 1135020364117164076) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 942183) (lf 1004399485335765034) (lf 942183) (lf 942183)) (node (lf 70927023611969) (lf 8781695092272004923406) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1053944579064422562) (lf 7084261376612771282968) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 565315) (lf 1135002771931398190) (lf 565315) (lf 565315)) (node (lf 13282196226605860044872) (lf 129749620514876) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326247) (lf 7010591500505180471332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 3154370575) (lf 3342697) (lf 9002803834970951778346) (lf 3154370575)) (node (lf 11289668611578869858322) (lf 783713199668428830) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965257) (lf 927851481917931592) (lf 7583965257) (lf 7583965257)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 819744752982736926) (lf 9445588746434104508464) (lf 31337759285257)) (node (lf 12953526455) (lf 819750793317302316) (lf 12953526455) (lf 12953526455)) (node (lf 14564368537) (lf 1004403881503293454) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 6789140487533087719438) (lf 2056315) (lf 2056315))) (node (node (lf 15503581351) (lf 1116999922454822970) (lf 1153035862406725692) (lf 15503581351)) (node (lf 69823216705567) (lf 6863008546213539004462) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 1071979318270083114) (lf 1990819) (lf 1990819)) (node (lf 141304157634752) (lf 6789167512429386874900) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 11068532865973856059428) (lf 1008889885857513496) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503843527) (lf 8265042165009354391606) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1062972120357503038) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 8781505953182282924068) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 7674611237864660615206) (lf 548875)) (node (lf 61026049777679) (lf 9297978751853001097240) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9150449853951027707962) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1071984268823871592) (lf 16980484325) (lf 16980484325))) (node (node (lf 401417) (lf 3424633) (lf 1153014971685634090) (lf 401417)) (node (lf 12416491669) (lf 9297942726354516951070) (lf 12416491669) (lf 12416491669)) (node (lf 134704738771141) (lf 1135020364251758670) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980582645) (lf 7010564463514253410312) (lf 16980582645) (lf 16980582645))) (node (node (lf 4228112399) (lf 109962102112300) (lf 1062947375842558002) (lf 4228112399)) (node (lf 34638710399027) (lf 100064014286892) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 1004399484933111844) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658288700) (lf 792711603769704462) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11879620745) (lf 954876383787122766) (lf 9445777905315035807806) (lf 11879620745)) (node (lf 864796144299262110) (lf 7600923345159537033262) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906676901) (lf 1071979318672736304) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 8707718968091217477652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3473749) (lf 855775192826740774) (lf 2617434119)) (node (lf 131403384971431) (lf 9150449835259330035736) (lf 131403384971431) (lf 131403384971431)) (node (lf 1941713) (lf 102263038017594) (lf 1941713) (lf 1941713)) (node (lf 131407076245678) (lf 7010402333927667777544) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1243039678052057092) (lf 3473791) (lf 9445777894319919530026) (lf 1243039678052057092)) (node (lf 30239992635415) (lf 7379562407478526738462) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827033) (lf 1004392885984198664) (lf 1827033) (lf 1827033)) (node (lf 1117028513516142774) (lf 1062924286098374664) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 794649) (lf 878307492130979886) (lf 8707718987882426777656) (lf 794649)) (node (lf 1126004372998078634) (lf 105561572507692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 950356289538883622) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 1071934784022216718) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32438747504683) (lf 136350381572208) (lf 9445795942803289505896) (lf 32438747504683)) (node (lf 8657575993) (lf 9298086850338686091310) (lf 8657575993) (lf 8657575993)) (node (lf 16040911047) (lf 950373882933149752) (lf 16040911047) (lf 16040911047)) (node (lf 3277089) (lf 8707628904894762926116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 8707908129171172032550) (lf 9740205143286557491204)) (node (lf 62125695688749) (lf 9150539907251877609496) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297806) (lf 1008911877164236864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186161) (lf 8707601867903835865096) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 8781478938181588418608) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 8265096195010743402526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1044951121154342920) (lf 5973385289) (lf 5973385289)) (node (lf 141303956299961) (lf 9445669789237164769288) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1315106069256880132) (lf 100066497790006) (lf 1071961172301299772) (lf 1315106069256880132)) (node (lf 35738356244511) (lf 1117009263874179116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 116009885728810) (lf 1925349) (lf 1925349)) (node (lf 70926889525345) (lf 9445795893325266255886) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 26941055131685) (lf 8264852997332330070040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 1135002772065714222) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 130856044576828) (lf 15638257865) (lf 15638257865)) (node (lf 3260715) (lf 9002839860469435924516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 81605370723245044522893318) (lf 3342701) (lf 828755793951522858) (lf 81605370723245044522893318)) (node (lf 12550856883) (lf 900806791724892190) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 1008916275210747976) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 7674611221371986198536) (lf 16443662515) (lf 16443662515))) (node (node (lf 972861642219094152) (lf 878307491057238046) (lf 8781532981377116962864) (lf 972861642219094152)) (node (lf 12953526455) (lf 927837185984806956) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 950373880114577422) (lf 16711885001) (lf 16711885001)) (node (lf 8523833403) (lf 8560027918612425900046) (lf 8523833403) (lf 8523833403))) (node (node (lf 100617059360903) (lf 927847087293972544) (lf 1153049056546455612) (lf 100617059360903)) (node (lf 69823216607263) (lf 7822239238048180518958) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 950357389721616432) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344150720) (lf 6789194534027151147028) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 34637904994347) (lf 83571339788312) (lf 34637904994347) (lf 34637904994347)) (node (lf 1646665) (lf 9298086854736732602422) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 1153044112905076798) (lf 16846282987) (lf 16846282987)) (node (lf 3408183) (lf 9445615761434799013924) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 9445498668943998795814) (lf 1597575)) (node (lf 97318524510375) (lf 7600896311467144855576) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 1071986467847127148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1225023082331226120) (lf 3539321) (lf 8707718980185845383210) (lf 1225023082331226120)) (node (lf 101167016476820) (lf 8264961087021922041886) (lf 101167016476820) (lf 101167016476820)) (node (lf 972894631594852500) (lf 116556689178708) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549845) (lf 7010591485112017682440) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 116561319460908) (lf 8560145031993947045938) (lf 999886538786652302)) (node (lf 67624059232299) (lf 1008908577555300396) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056347) (lf 950363985986175012) (lf 2056347) (lf 2056347)) (node (lf 141304224768237) (lf 8707655914397899292686) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15637717129) (lf 1135020368882270286) (lf 9002947964452679057476) (lf 15637717129)) (node (lf 35738356260921) (lf 864786794422992942) (lf 35738356260921) (lf 35738356260921)) (node (lf 9003074085041038983332) (lf 1153044111965552688) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 747687702123823140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 1062940778772791334) (lf 11208302727)) (node (lf 105015105872015) (lf 7822320290746845429784) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 7600959383852160712768) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 6272559592575707807752) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220755) (lf 89620398571544) (lf 9445831937515448074282) (lf 1220755)) (node (lf 105015777091763) (lf 9150449838557864919070) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 950356287525617672) (lf 1728711) (lf 1728711)) (node (lf 70926621122665) (lf 7231979435594699227144) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 303139) (lf 954870335063883822) (lf 8560226100085774745656) (lf 303139)) (node (lf 9224227823600260169882) (lf 109958679560236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958062288) (lf 950367284655325222) (lf 123709958062288) (lf 123709958062288)) (node (lf 70927023841393) (lf 8560145012202737745934) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 58827831894059) (lf 13087260784) (lf 9003083094431732973676) (lf 58827831894059)) (node (lf 141300197744825) (lf 9150539919346505515054) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 1071979319209607224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 7010555471708161441828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13490135177) (lf 3195235) (lf 6789194546121779052586) (lf 13490135177)) (node (lf 4362477613) (lf 9298167903037351002136) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 1116998268758130752) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 6789149491433807593480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 107212585173016) (lf 882802288551755824) (lf 10671546503)) (node (lf 35737953558553) (lf 9298167906335885885470) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967257) (lf 950349690858405902) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185273) (lf 9445831918823750402056) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 56628540203047) (lf 107214598553654) (lf 1044942872669356092) (lf 56628540203047)) (node (lf 35738356146207) (lf 1135030259721961516) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 950367284923760682) (lf 1925351) (lf 1925351)) (node (lf 70926621089857) (lf 7010501419716539875348) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 59926403964965) (lf 711652312464211992) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295834821) (lf 9150422830154240180278) (lf 14295834821) (lf 14295834821)) (node (lf 1117020816129425608) (lf 140746078969916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457325) (lf 936838887815741476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 113811198828687) (lf 3375473) (lf 8560118005998136262698) (lf 113811198828687)) (node (lf 16308986035) (lf 86868935147550) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 9298276015816687157320) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 9002776794681489833992) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850651272) (lf 1008913529518686238) (lf 8781587024572645507120) (lf 972878684850651272)) (node (lf 136901614297241) (lf 1116988373152940076) (lf 136901614297241) (lf 136901614297241)) (node (lf 778333) (lf 1062972117136277518) (lf 778333) (lf 778333)) (node (lf 16846315707) (lf 747675607495917582) (lf 16846315707) (lf 16846315707))) (node (node (lf 8486322024707295297670) (lf 105564055928896) (lf 1099009158747635772) (lf 8486322024707295297670)) (node (lf 106115691405487) (lf 9297978763947629002798) (lf 106115691405487) (lf 106115691405487)) (node (lf 7852630117) (lf 116010288382000) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 8707655917696434176020) (lf 3260675) (lf 3260675))) (node (node (lf 26941189316623) (lf 7379481339386699038744) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 9298167919530025418806) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1062965523690389572) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 9445669804630327558180) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 9445795905419894161444) (lf 90117)) (node (lf 25841409253391) (lf 9150368770466037219352) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 9298276005921082507318) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 1062972121565462608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354310790) (lf 3178869) (lf 855777391849996330) (lf 927837191354310790)) (node (lf 8929061901273685835922) (lf 6862972508620426952734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 1008919573745631310) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 7231916385199915925512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1532059) (lf 1135014319085289502) (lf 9445777897618454413360) (lf 1532059)) (node (lf 2039993) (lf 900819985864507436) (lf 2039993) (lf 2039993)) (node (lf 679963) (lf 950352989795991572) (lf 679963) (lf 679963)) (node (lf 70926889558125) (lf 765690006005432334) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416589991) (lf 107215269642304) (lf 8707746012778725933118) (lf 12416589991)) (node (lf 105015911309487) (lf 7822257252446690033710) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778560549) (lf 950373882396278832) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 9445561709443177447444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 8560081975002093977638) (lf 4630585349)) (node (lf 97318524477583) (lf 9297996766251510611992) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415749) (lf 927843786276061242) (lf 14027415749) (lf 14027415749)) (node (lf 110621361578709332567638062) (lf 1153051261945249900) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403094675) (lf 3416479) (lf 8560226092389193351210) (lf 10403094675)) (node (lf 1499191) (lf 7084387480700872769566) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 1117015861346893920) (lf 974937) (lf 974937)) (node (lf 7986896951) (lf 8781478916191355863048) (lf 7986896951) (lf 7986896951))) (node (node (lf 253977) (lf 13087146028) (lf 936849882932019256) (lf 253977)) (node (lf 105015911276699) (lf 900825483422728236) (lf 105015911276699) (lf 105015911276699)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 140754468946156) (lf 828740400788733966) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 828759099600830600) (lf 1135023667417153620) (lf 8781695128555888640080) (lf 828759099600830600)) (node (lf 4362592305) (lf 9150485876150976970798) (lf 4362592305) (lf 4362592305)) (node (lf 7986798631) (lf 1062965522482430002) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 9445480653445977653284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 7674728331454972461094) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 900803496814116888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 900825487046672448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084202577) (lf 6272631650169745866760) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1745045) (lf 878304192119652376) (lf 8781451916583824146480) (lf 1745045)) (node (lf 105015642841239) (lf 9298059819944828796958) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 116007604027400) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950943320) (lf 8707745983091911983112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1368227) (lf 95668451393582) (lf 9003074058645175894072) (lf 1368227)) (node (lf 1423172670715281452) (lf 1008919572671741996) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876645) (lf 1071979318001647654) (lf 876645) (lf 876645)) (node (lf 70927023808577) (lf 8707800029585975410702) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 90068884532267569981440010) (lf 6420178589958019465240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140750441922744) (lf 9298167915131978907694) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860044900) (lf 116012436029500) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227943) (lf 8781442902787499622436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171471) (lf 3228009) (lf 8560081977201117233194) (lf 1171471)) (node (lf 12953460911) (lf 9298275989428408090648) (lf 12953460911) (lf 12953460911)) (node (lf 7583965263) (lf 1135012667670364224) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 8560036922513145774088) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3825410071) (lf 89620801224734) (lf 1098975073886765104) (lf 3825410071)) (node (lf 1405189058732695606) (lf 9298275992726942973982) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272277) (lf 950356287928270862) (lf 15101272277) (lf 15101272277)) (node (lf 9187586568371679461560) (lf 8707529813608332689422) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811120685952352403462) (lf 1008913531397734458) (lf 1062963868517138492) (lf 88859811120685952352403462)) (node (lf 69823216705591) (lf 1135043453861691436) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 1062965521945559082) (lf 1925315) (lf 1925315)) (node (lf 141304224555201) (lf 8707610881700160389140) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 59927477723173) (lf 900803493190008856) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181639) (lf 9150449851752004452406) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 1044951124778221630) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 7674701308757696561188) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 6789167522324991524902) (lf 155655)) (node (lf 61026049810447) (lf 7379517368183718068248) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 7822284280641524072506) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845590572) (lf 1153044114113036368) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 401423) (lf 3252619) (lf 1062942977796046890) (lf 401423)) (node (lf 12013838485) (lf 8264925058224903012382) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 1117005965339525198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 8781442887394336833544) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269909) (lf 102265520603180) (lf 9445804919216218685488) (lf 1269909)) (node (lf 136902151184537) (lf 100063074762796) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056415) (lf 950352990869733412) (lf 2056415) (lf 2056415)) (node (lf 68727329235005) (lf 8707628892800135020558) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15637880999) (lf 109964249923656) (lf 9002947961154144174142) (lf 15637880999)) (node (lf 7084410014100092207262) (lf 9297996778346138517550) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638241445) (lf 1062965522348212272) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 1062930883168141332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3490127) (lf 828753594928267302) (lf 1105927)) (node (lf 131403519221903) (lf 7822284261949826400280) (lf 131403519221903) (lf 131403519221903)) (node (lf 1941707) (lf 1008908579568877626) (lf 1941707) (lf 1941707)) (node (lf 131407344877742) (lf 1153055659991761012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 3383707) (lf 8707908131370195288106) (lf 1220629)) (node (lf 31339772698647) (lf 9150422816960100646942) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 138546921832560) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 882780298319200264) (lf 16712130743) (lf 16712130743))) (node (node (lf 794655) (lf 138551552344108) (lf 1098979471933276216) (lf 794655)) (node (lf 102816351084699) (lf 105560632983596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1153044111160246308) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186634747998) (lf 936826793187835918) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1044936280432230536) (lf 1117015865977405536) (lf 9445804936808404729936) (lf 1044936280432230536)) (node (lf 4362575921) (lf 8265069182209072152622) (lf 4362575921) (lf 4362575921)) (node (lf 15638257863) (lf 950363987328352312) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 7010528450110397169700) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899020807) (lf 3408225) (lf 8707800042780114944038) (lf 4899020807)) (node (lf 1450033) (lf 927825094578389016) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 9298086860234290741312) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 7231862342004387381256) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84022336846697872777953286) (lf 900827138058944536) (lf 7674674293757002055728) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 9150512888952648220702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 8707800026287440527368) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1315075282931302404) (lf 927848737836482614) (lf 936853181466918972) (lf 1315075282931302404)) (node (lf 1564735) (lf 113258154016812) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 950357389318963242) (lf 942187) (lf 942187)) (node (lf 70926889590897) (lf 9003056021156922195982) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 128654538793122) (lf 7379409281792660979736) (lf 128654538793122) (lf 128654538793122)) (node (lf 1614019) (lf 95665968250926) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 129756532932668) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5301854223) (lf 3178861) (lf 9445525692740786323498) (lf 5301854223)) (node (lf 11289920815357227327522) (lf 819741997224263710) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7584096337) (lf 9298086864632337252424) (lf 7584096337) (lf 7584096337)) (node (lf 7986896947) (lf 765686707470549000) (lf 7986896947) (lf 7986896947))) (node (node (lf 3825410057) (lf 878301993499017246) (lf 7674728336952530599984) (lf 3825410057)) (node (lf 1515703) (lf 837765192095219756) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 116008006680590) (lf 15101272265) (lf 15101272265)) (node (lf 8523849851) (lf 738668408241160206) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282290311) (lf 107214866989114) (lf 1062977062656868412) (lf 12282290311)) (node (lf 34638307647519) (lf 7084369475098456277038) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 1098994318964588586) (lf 1597603) (lf 1597603)) (node (lf 1157563659344150720) (lf 765693304540315668) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 11068532865974057410596) (lf 83570400264216) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13893165191) (lf 900819988549009462) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 1071972722542493758) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 9445588739837034741796) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8560054953404329705510) (lf 77978150488493595035746308)) (node (lf 61027123585039) (lf 819738703521300504) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 9298023806540972556346) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 138554371817700) (lf 1071984269629177960) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 663561) (lf 3449251) (lf 7231979454286396899370) (lf 663561)) (node (lf 16443187365) (lf 783713205037154334) (lf 16443187365) (lf 16443187365)) (node (lf 134704738771093) (lf 1008922872280514644) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114405) (lf 7674647250169005228040) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 109964249595948) (lf 1071954575231516722) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 864793387331960876) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 1004403882979688484) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672121417788) (lf 7231916388498450808846) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15637815461) (lf 1008919579315667022) (lf 8781713133058793504830) (lf 15637815461)) (node (lf 864796144030826654) (lf 8265006131814288850990) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547845) (lf 1098994319367241776) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 8781713109969049321492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 882796790993616934) (lf 4765048839)) (node (lf 105015105904783) (lf 9298023787849274884120) (lf 105015105904783) (lf 105015105904783)) (node (lf 1941701) (lf 9298276008120105762874) (lf 1941701) (lf 1941701)) (node (lf 1076488969238724782) (lf 7674485120582419595272) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1243039678253408260) (lf 3506559) (lf 8781713122063677227050) (lf 1243039678253408260)) (node (lf 34638307581975) (lf 7600923336363444011038) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777863) (lf 950350789967396872) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 1071931485487333384) (lf 2039929) (lf 2039929))) (node (node (lf 6510092313) (lf 900815593925050414) (lf 7674728341350577111096) (lf 6510092313)) (node (lf 1126004372998078618) (lf 927851479636181036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 1004403883113906214) (lf 8657838161) (lf 8657838161)) (node (lf 115457101795695841518534718) (lf 1098956382189092878) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 32438613270539) (lf 136352529055856) (lf 9003083092232709718120) (lf 32438613270539)) (node (lf 8657575985) (lf 927837189206294574) (lf 8657575985) (lf 8657575985)) (node (lf 16040911015) (lf 1044951124375568440) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 8781415881189735350308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 9445795906519405789222) (lf 10268778631)) (node (lf 4362477615) (lf 9298113859841822457880) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125265038) (lf 9150593972437638709312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 9445471630853560107016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282175639) (lf 83570400190488) (lf 9002839867066505691184) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 954849989938020382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1062965519663857672) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283625) (lf 8707908112678497615880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348923200854310916) (lf 107214598438966) (lf 1098982770468175932) (lf 10773348923200854310916)) (node (lf 69823350956091) (lf 116556688949292) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 122606955495466) (lf 1990885) (lf 1990885)) (node (lf 70926889525313) (lf 9003083042754686468110) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 33538393350187) (lf 711652311524687896) (lf 33538393350187) (lf 33538393350187)) (node (lf 11953940559313576148996) (lf 7084387493895012302902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 130856849883196) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 9445561718239270469668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 96217938911367) (lf 3162479) (lf 7010591503803715354666) (lf 96217938911367)) (node (lf 12282388627) (lf 927828389891768350) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1117002666804641864) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 8560054936911655288840) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 900827138461597726) (lf 9445615768031868780592) (lf 972878684850667668)) (node (lf 106115288719513) (lf 954858784151683116) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 1004417075643023374) (lf 14564270233) (lf 14564270233)) (node (lf 16980599027) (lf 8707601871202370748430) (lf 16980599027) (lf 16980599027))) (node (node (lf 127005875364007) (lf 927848738507571264) (lf 1071986461069115452) (lf 127005875364007)) (node (lf 96111964126363120197550110) (lf 8264961095818015064110) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7852597349) (lf 1004400585250062384) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 792714902304587796) (lf 3187075) (lf 3187075))) (node (node (lf 26941189349391) (lf 6715398552731947221016) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259987013) (lf 954863184077553718) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 950373883738456132) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 8560226089090658467876) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 6567833615037838524454) (lf 1597587)) (node (lf 105015240155307) (lf 7822257240352062128152) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262142083443769480) (lf 900822187572265018) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 1071986468652433516) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 3187075) (lf 9445588743135569625130) (lf 1204243)) (node (lf 134152768077988) (lf 819742001116659742) (lf 134152768077988) (lf 134152768077988)) (node (lf 1098997070630109332) (lf 1117015860944175200) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9298276040563618513108) (lf 7231952413996934955016) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 999903581552459926) (lf 123156241842220) (lf 8707718984583891894322) (lf 999903581552459926)) (node (lf 34638576115755) (lf 102262098051116) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 1004407181514620964) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 139105067245805) (lf 8781442890692871716878) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416589961) (lf 113262784921678) (lf 9445669822222513602628) (lf 12416589961)) (node (lf 35738356260913) (lf 7600959373956556062766) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 116010422599730) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7010510435711887654948) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 1071947978161750054) (lf 13355786375)) (node (lf 131404458746023) (lf 8265042148516679974936) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 8265042170506912530496) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946225) (lf 6493920521460625080328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408787) (lf 107212584615960) (lf 6789203556619568693296) (lf 14295408787)) (node (lf 101717107957927) (lf 9298023791147809767454) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 1004399483054063624) (lf 2023635) (lf 2023635)) (node (lf 70926621122617) (lf 7674701293364533772296) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 319523) (lf 1008901984982138926) (lf 8707800052675719594040) (lf 319523)) (node (lf 35738222026797) (lf 1117002666804314156) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668568) (lf 1004417077253636134) (lf 140752589668568) (lf 140752589668568)) (node (lf 70927023841377) (lf 8707718964792682594318) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 90067113590792198824411146) (lf 1135043458626453624) (lf 9445804952201567518828) (lf 90067113590792198824411146)) (node (lf 141300197744817) (lf 9298113871936450363438) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 1153044112502423608) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 7231916400593078714404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109961364447366) (lf 3260771) (lf 792726996932493354) (lf 109961364447366)) (node (lf 62126769446957) (lf 1008889887871205400) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 1135012667536048192) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926083956785) (lf 747672308961034248) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12282224791) (lf 1116999920173121560) (lf 936845484885508144) (lf 12282224791)) (node (lf 66524816023607) (lf 1008893186406088734) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288921) (lf 1004392886386851854) (lf 6510288921) (lf 6510288921)) (node (lf 136904835801273) (lf 6051198666989325418510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10846928735012479320070) (lf 864793393975787578) (lf 1062957271447273532) (lf 10846928735012479320070)) (node (lf 69823350956079) (lf 123153758814252) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 950373881993625642) (lf 1990887) (lf 1990887)) (node (lf 70926620958785) (lf 8707601874500905631764) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 59927477723179) (lf 783709901133545496) (lf 59927477723179) (lf 59927477723179)) (node (lf 15369576645) (lf 9297996782744185028662) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 140751649374268) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 1044925280483246116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95668115988614) (lf 3441009) (lf 8707691958588081111082) (lf 95668115988614)) (node (lf 16308920467) (lf 1116979577059901470) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 1117002667207360584) (lf 1728707) (lf 1728707)) (node (lf 66528306159701) (lf 9445498652451324379144) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 89620801781790) (lf 9002947953457562779696) (lf 1269787)) (node (lf 1581241) (lf 1135002771930857516) (lf 1581241) (lf 1581241)) (node (lf 761931) (lf 1071979316391034894) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 8707610878401625505806) (lf 16846250171) (lf 16846250171))) (node (node (lf 11879637157) (lf 107215269527616) (lf 1153052355081388092) (lf 11879637157)) (node (lf 106115691405471) (lf 819750798149206062) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693637) (lf 122607358148656) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8781442893991406600212) (lf 3285391) (lf 3285391))) (node (node (lf 61026184060967) (lf 7600842268271616311320) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 1008906380545622070) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 1062972120760156228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 9445804912619148918820) (lf 155653)) (node (lf 61026049810471) (lf 9297942723055982067736) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877768) (lf 1116992771602710582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314408036) (lf 1071972723750453328) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 122889) (lf 3195253) (lf 882798990016872490) (lf 122889)) (node (lf 12416606373) (lf 7084333437505344225310) (lf 12416606373) (lf 12416606373)) (node (lf 64327672045589) (lf 9150593980134220103758) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 7674638242969750470664) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671579283) (lf 107212987940894) (lf 8781713125362212110384) (lf 10671579283)) (node (lf 16711622809) (lf 927841584031383596) (lf 16711622809) (lf 16711622809)) (node (lf 1007691) (lf 950356288330924052) (lf 1007691) (lf 1007691)) (node (lf 70926889558077) (lf 7231889366900686536718) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11879637129) (lf 927851487487967304) (lf 9002893917958615629886) (lf 11879637129)) (node (lf 105015911309471) (lf 8264979110216524578862) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 1004417077924724784) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 882786895388966932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 8707655927592038826022) (lf 2483200005)) (node (lf 131403519221927) (lf 837753102030815256) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513099) (lf 1008908578629353530) (lf 15906513099) (lf 15906513099)) (node (lf 110621361578709332299202606) (lf 1099009165123027054) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 3473789) (lf 8707800044979138199594) (lf 12013707411)) (node (lf 34638441930803) (lf 7379535385880762466334) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 1135030259856408672) (lf 729111) (lf 729111)) (node (lf 8523800631) (lf 9002839845076273135624) (lf 8523800631) (lf 8523800631))) (node (node (lf 4362330137) (lf 136350381572140) (lf 1044936275599523896) (lf 4362330137)) (node (lf 138001528610995) (lf 927847081589604396) (lf 138001528610995) (lf 138001528610995)) (node (lf 778319) (lf 1071979317867429924) (lf 778319) (lf 778319)) (node (lf 139105000128748) (lf 7010591488410552565774) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1044936280432230564) (lf 116561319805012) (lf 9445777915210640457808) (lf 1044936280432230564)) (node (lf 35738222010417) (lf 9298059828740921819182) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 1062972119552196658) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 6494019616045590200356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 8707745999584586399782) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 8265069170114444247064) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084202545) (lf 6493992579054663139336) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1237015) (lf 864780748853870616) (lf 828759092486406192) (lf 1237015)) (node (lf 135802505322675) (lf 900806795349000222) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 122604673794056) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943288) (lf 8781532959386884407304) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1400995) (lf 107214061682734) (lf 9445795916415010439224) (lf 1400995)) (node (lf 11658900736126696767532) (lf 113257214492716) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 942181) (lf 1098994318696153126) (lf 942181) (lf 942181)) (node (lf 70927023743073) (lf 8781587005880947834894) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 129205167055019) (lf 6715326495137909162008) (lf 129205167055019) (lf 129205167055019)) (node (lf 140750441922736) (lf 1008901982499110958) (lf 140750441922736) (lf 140750441922736)) (node (lf 13282160193960349040712) (lf 122609505796156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260711) (lf 9445525689442251440164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2080497675) (lf 3260777) (lf 8707655929791062081578) (lf 2080497675)) (node (lf 12886352046) (lf 1116976278928293912) (lf 12886352046) (lf 12886352046)) (node (lf 62128917192777) (lf 7822347338732888768584) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279994892218925104) (lf 8707610875103090622472) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677893641) (lf 107212987269150) (lf 1153018270220517424) (lf 1677893641)) (node (lf 1405189058262908952) (lf 1116979577463177246) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14564368585) (lf 1004399483456716814) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 6125057700878335901710) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282355879) (lf 102265521045562) (lf 1071971067906097212) (lf 12282355879)) (node (lf 34638576082975) (lf 136347898544172) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 1062972119015325738) (lf 1925283) (lf 1925283)) (node (lf 141303956119745) (lf 8781397857995132813332) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11068532859376786292772) (lf 927825091356885016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15503794375) (lf 9298023804341949300790) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 1044957721847988286) (lf 7449960491) (lf 7449960491)) (node (lf 3326257) (lf 8560145024297365651492) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 765703200144965670) (lf 548871)) (node (lf 34637770711055) (lf 8264961083723387158552) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 8265006138411358617658) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314358828) (lf 1062977069569114216) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 663567) (lf 3375481) (lf 1071950177185005610) (lf 663567)) (node (lf 16443138213) (lf 783713204097630238) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 1135020364117442638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 9445525674049088651272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1261716) (lf 107214866432044) (lf 9445831940813982957616) (lf 1261716)) (node (lf 16711622809) (lf 1116992771199516716) (lf 16711622809) (lf 16711622809)) (node (lf 1826971) (lf 1004396186398179364) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419804) (lf 8781415869095107444750) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15637733513) (lf 1117002671837872200) (lf 8707908142365311565886) (lf 15637733513)) (node (lf 864796144299327662) (lf 837765196658720814) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16443613413) (lf 1062972119417978928) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 1071938082557100052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 7674674288259443916838) (lf 2617319431)) (node (lf 105015105904807) (lf 8265006119719660945432) (lf 105015105904807) (lf 105015105904807)) (node (lf 15906513093) (lf 1116994970223247418) (lf 15906513093) (lf 15906513093)) (node (lf 1076488969238724782) (lf 6272532570977943535624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1243006692703223812) (lf 3408255) (lf 8781695107665167712298) (lf 1243006692703223812)) (node (lf 65424767508519) (lf 9297996769550045495326) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 1135043453995942008) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 936823494652952584) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092319) (lf 10939777068) (lf 1153022668267028536) (lf 6510092319)) (node (lf 138001260109995) (lf 1116998268757737516) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 950352991003951142) (lf 1827023) (lf 1827023)) (node (lf 115457138711704186634616894) (lf 1044913185855340558) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1044936280432214152) (lf 1135030264486920288) (lf 8781713156148537688168) (lf 1044936280432214152)) (node (lf 8657575997) (lf 927837188266770478) (lf 8657575997) (lf 8657575997)) (node (lf 15638257831) (lf 1004407182856798264) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 7674611236765148987428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020805) (lf 3440993) (lf 9002947947960004640806) (lf 4899020805)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 927847084810944576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 7674584199774221926408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 8560118009296671146032) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 9298086841542593069086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 936823495659749384) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 8781587002582412951560) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315106069726666786) (lf 954870335600754742) (lf 1044939574134423612) (lf 1315106069726666786)) (node (lf 35738356244535) (lf 1008922871206674476) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 950360687853895722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889590881) (lf 8781713106670514438158) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 128655344099490) (lf 7600770210677578252312) (lf 128655344099490) (lf 128655344099490)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 129749620613180) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195179) (lf 8707691955289546227748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 5301985295) (lf 3195245) (lf 801734196187250730) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 837756396002181150) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14027448521) (lf 927851482857455688) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 7010528434717234380808) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 878304192522305566) (lf 8560172052492199690288) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 864786790262095916) (lf 12416639129) (lf 12416639129)) (node (lf 16711950553) (lf 122605076447246) (lf 16711950553) (lf 16711950553)) (node (lf 8389615675) (lf 7010501416418004992014) (lf 8389615675) (lf 8389615675))) (node (node (lf 15503646887) (lf 900825489529700416) (lf 1071984262045827132) (lf 15503646887)) (node (lf 69823216672815) (lf 7379517380278345973806) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 1153037514493132842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157438144) (lf 7674611227969055965204) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1433647) (lf 1116976278525018136) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 9298059833138968330294) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 1071979319612260414) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 7674728330355460833316) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707628905994274553894) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 7084387477402337886232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7969930299079227113608) (lf 864793391492759610) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1099005866588143720) (lf 1957999) (lf 1957999))) (node (node (lf 5436219401) (lf 3473785) (lf 7674701312056231444522) (lf 5436219401)) (node (lf 16443187349) (lf 6863008537417445982238) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 9150593983432754987092) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 8781451894593591590920) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 113262784528428) (lf 1153019369732145202) (lf 105014032031887)) (node (lf 33539064487979) (lf 900822184887795756) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 116009483075620) (lf 2056395) (lf 2056395)) (node (lf 114852675792886373586534460) (lf 7674638246268285353998) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416491657) (lf 113262784806990) (lf 9003083069142965534782) (lf 12416491657)) (node (lf 860289795624386718) (lf 864786793483468846) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16443547813) (lf 1099000916437008432) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 9445795896623801139220) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 936839987327369254) (lf 9597689991)) (node (lf 131404458746027) (lf 864774699795087384) (lf 131404458746027) (lf 131404458746027)) (node (lf 129756332376260) (lf 1116994970625966138) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856946281) (lf 8559928836122088685576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 3539327) (lf 9003074050948594499626) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 8265006123018195828766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 950352988990685192) (lf 2023641) (lf 2023641)) (node (lf 70926621139049) (lf 1098953083654209544) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 794689) (lf 900827139535339566) (lf 8707746009480191049784) (lf 794689)) (node (lf 1126004372998013082) (lf 954873077803057196) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106390194929471084095537232) (lf 116009617293350) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105473) (lf 1152999578522845198) (lf 2105473) (lf 2105473))) (node (node (lf 58827831877675) (lf 138551552344176) (lf 9445804950002544263272) (lf 58827831877675)) (node (lf 96718788228421268288241712) (lf 8265096203806836424750) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 1062965522885083192) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 9445498667844487168036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 9003083055948826001446) (lf 110511187370119)) (node (lf 62126769446959) (lf 1008889886931681304) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084153425) (lf 6272640657369000624136) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546515) (lf 89620399128600) (lf 9445561724836340236336) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1008893185466564638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1098994316682887176) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283609) (lf 9003074032256896827400) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1876133) (lf 1116999922186387510) (lf 1153025966801928252) (lf 1876133)) (node (lf 35738356211743) (lf 123152819290156) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 950363986388828202) (lf 1876163) (lf 1876163)) (node (lf 70926889394241) (lf 9445831922122285285390) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 59926672416811) (lf 9150296712871999160344) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 8264979114614571089974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 134154579509308) (lf 15638241481) (lf 15638241481)) (node (lf 3375405) (lf 855774093315112996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 113810124955783) (lf 3285391) (lf 7231952432688632627242) (lf 113810124955783)) (node (lf 16308953267) (lf 954849988058644510) (lf 16308953267) (lf 16308953267)) (node (lf 123159329751240) (lf 1135017065582559304) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315699) (lf 8707628889501600137224) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822186296669536392) (lf 927848736225869854) (lf 8560226095687728234544) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 1008901980485435436) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1044957718626762766) (lf 16711884953) (lf 16711884953)) (node (lf 16980599019) (lf 8781388847497343172622) (lf 16980599019) (lf 16980599019))) (node (node (lf 127005338427527) (lf 954870336271843392) (lf 1099008059235991612) (lf 127005338427527)) (node (lf 96114251527134608588390430) (lf 819750797209681966) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7047258181) (lf 950360688256548912) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 7674638249566820237332) (lf 3219847) (lf 3219847))) (node (node (lf 61026184060971) (lf 6862972505321892069400) (lf 61026184060971) (lf 61026184060971)) (node (lf 40136939708425) (lf 1008906379606097974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1004417079266902084) (lf 16040943787) (lf 16040943787)) (node (lf 3178809) (lf 8707800041680603316260) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 106663500726406) (lf 3375433) (lf 6789194543922755797030) (lf 106663500726406)) (node (lf 97318524510351) (lf 8264979098121896673304) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443753096) (lf 9150485882748046737466) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 1099008065611399276) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1812111379) (lf 3219847) (lf 7674728333653995716650) (lf 1812111379)) (node (lf 134152768077972) (lf 9150404802561591132190) (lf 134152768077972) (lf 134152768077972)) (node (lf 1098995421161226388) (lf 1135030259722092640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523817079) (lf 7674674271766769500168) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552459918) (lf 123158389325868) (lf 7674728338052042227762) (lf 999903581552459918)) (node (lf 67624193450027) (lf 1116994970222805036) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510321749) (lf 950373881590972452) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 9002803819577788989454) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637881009) (lf 1008922877850550356) (lf 8707908145663846449220) (lf 15637881009)) (node (lf 4362592317) (lf 7822320302841473335342) (lf 4362592317) (lf 4362592317)) (node (lf 7449944167) (lf 1004407182454145074) (lf 7449944167) (lf 7449944167)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 1153012772662378534) (lf 10134610055)) (node (lf 131403384938639) (lf 900803495874592792) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 900825486107148352) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084202601) (lf 666607515668217864) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1253525) (lf 878297595049787416) (lf 801737494722134064) (lf 1253525)) (node (lf 105015777091751) (lf 864777998329970718) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 950357387037261832) (lf 1728663) (lf 1728663)) (node (lf 66528306077753) (lf 8560145008904202862600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 1008913530592428078) (lf 8707908139066776682552) (lf 352291)) (node (lf 68723839311931) (lf 1135017065582231596) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668560) (lf 1044951123167608870) (lf 140752589668560) (lf 140752589668560)) (node (lf 70927023841345) (lf 8781505941087655018510) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 90068884532267570048622626) (lf 136352529105016) (lf 9445831973799331790956) (lf 90068884532267570048622626)) (node (lf 141300197695665) (lf 954858786970566702) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243913) (lf 116011227922492) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326245) (lf 7674638258362913259556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885804043) (lf 3342691) (lf 7010555475006696325162) (lf 2885804043)) (node (lf 7583703085) (lf 1116976278525575192) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 105561572900928) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 7010510420318724866056) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282159239) (lf 1134990677303123992) (lf 1044931877553012784) (lf 12282159239)) (node (lf 66524279136281) (lf 1116979577060458526) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 1004393985898496014) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 6272559595874242691086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10847144912193109418018) (lf 878307492936286266) (lf 1071964470836232252) (lf 10847144912193109418018)) (node (lf 69823350956063) (lf 136347495825452) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 1004417077522071594) (lf 1892547) (lf 1892547)) (node (lf 70926084087873) (lf 8781388850795878055956) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 33538393350181) (lf 819738698689380376) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026937276696404162) (lf 837769594705231926) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 140746079068220) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 1062939679261163556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 113260302033030) (lf 3457393) (lf 8781478934883053535274) (lf 113260302033030)) (node (lf 102816619585683) (lf 1134993975837818910) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 1135017065716875336) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 6567833598545164107784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 107212987826206) (lf 9445669811227397324848) (lf 3959676955)) (node (lf 12953526425) (lf 95665967710252) (lf 12953526425) (lf 12953526425)) (node (lf 1007709) (lf 1099000914155307022) (lf 1007709) (lf 1007709)) (node (lf 1135045111048913082) (lf 8781397854696597929998) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12416508069) (lf 1116999922857476160) (lf 1153055653616320572) (lf 12416508069)) (node (lf 106115691372719) (lf 7084387489496965791790) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315693605) (lf 950363986791481392) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9445525680646158417940) (lf 3293443) (lf 3293443))) (node (node (lf 61027123601455) (lf 7822203197156533583896) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 1116992771199991862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1098994320709419076) (lf 1941613) (lf 1941613)) (node (lf 3178813) (lf 8781695104366632828964) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 6494019617145101828134) (lf 286725)) (node (lf 34637770743823) (lf 783709906502271000) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147973) (lf 1135007170112225334) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630956) (lf 1071979320820219984) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3288457225) (lf 3277173) (lf 936842186350624810) (lf 3288457225)) (node (lf 12416606357) (lf 7379481342685233922078) (lf 12416606357) (lf 12416606357)) (node (lf 64327135043605) (lf 9298167932724164952142) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 8560081958509419560968) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550660251) (lf 100066497314860) (lf 9003074054247129382960) (lf 12550660251)) (node (lf 12953526425) (lf 954863182198259756) (lf 12953526425) (lf 12953526425)) (node (lf 1007643) (lf 116008409333780) (lf 1007643) (lf 1007643)) (node (lf 70926889492541) (lf 7674611224670521081870) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15637815463) (lf 954873085252239432) (lf 8560226103384309628990) (lf 15637815463)) (node (lf 105015911243935) (lf 837765195719196718) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443580645) (lf 1044951123838697520) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 936830091722719252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 8781442903887011250214) (lf 4630683653)) (node (lf 105015240155279) (lf 7379562404179991855128) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712331) (lf 9150593969139103825978) (lf 1712331) (lf 1712331)) (node (lf 131407143362735) (lf 1153052355081388115) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12013756563) (lf 3506557) (lf 8781587021274110623786) (lf 12013756563)) (node (lf 31339772796967) (lf 8264979101420431556638) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1135043453861691504) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 9445561702846107680776) (lf 16712130803) (lf 16712130803))) (node (node (lf 6509813785) (lf 136352529055788) (lf 1062950674377441336) (lf 6509813785)) (node (lf 105015911211163) (lf 954868679756480556) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 1099000915631702052) (lf 1040479) (lf 1040479)) (node (lf 140754468897004) (lf 8781478919489890746382) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1044931881714614408) (lf 123156241973344) (lf 8781713142954398154832) (lf 1044931881714614408)) (node (lf 4362575929) (lf 900815591442022446) (lf 4362575929) (lf 4362575929)) (node (lf 16040927463) (lf 116010825252920) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 6789167521225479897124) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 9002893904764476096550) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 927825093638864920) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 927847083871420480) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 738665109706276872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691192343) (lf 878307490654584856) (lf 7010591507102250238000) (lf 3691192343)) (node (lf 100617327796375) (lf 8265069173412979130398) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 1004407179635572744) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950812216) (lf 9002893888271801679880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1466531) (lf 878304194132918326) (lf 9445831945212029468728) (lf 1466531)) (node (lf 1423205656265465914) (lf 1117005965339246636) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 876647) (lf 950356289807319082) (lf 876647) (lf 876647)) (node (lf 70927023743041) (lf 9445669792535699652622) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 102266259726498) (lf 6862900447727854010392) (lf 102266259726498) (lf 102266259726498)) (node (lf 140750441873584) (lf 1116988373153480750) (lf 140750441873584) (lf 140750441873584)) (node (lf 13282196222757368004680) (lf 127557509644348) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 828752495416639524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2080497671) (lf 3309929) (lf 8781442906086034505770) (lf 2080497671)) (node (lf 1466419) (lf 1134990677437808664) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 8265069196502723313736) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 6494019600652427411464) (lf 1990771) (lf 1990771))) (node (node (lf 3825410069) (lf 878297595452440606) (lf 8707718983484380266544) (lf 3825410069)) (node (lf 1405189058732695576) (lf 1134993975972691998) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16711885013) (lf 950360685974847502) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 6272631653468280750094) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11745419399) (lf 107214866874426) (lf 1098992666072973372) (lf 11745419399)) (node (lf 69823216705583) (lf 138546921832492) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 1071972721200316458) (lf 1990851) (lf 1990851)) (node (lf 141304157634784) (lf 6494019607249497178132) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 11068532865974057410602) (lf 954846689523761176) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13490512007) (lf 864791192469504054) (lf 13490512007) (lf 13490512007)) (node (lf 7181262891) (lf 1062965523287736382) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8707718976887310499876) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7231889380094826070054) (lf 155659)) (node (lf 61027123585063) (lf 819738702581776408) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 864793390553235514) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484331) (lf 1062977070374420584) (lf 16980484331) (lf 16980484331))) (node (node (lf 5436219407) (lf 3408249) (lf 1098971775351881770) (lf 5436219407)) (node (lf 16443138197) (lf 9150368773764572102686) (lf 16443138197) (lf 16443138197)) (node (lf 102762974708232082422267924) (lf 113258154295374) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028053) (lf 801715504489578504) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 107215269134380) (lf 8707691962986127622194) (lf 1302559)) (node (lf 1531963) (lf 1135007169977434156) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 950356289404665892) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419772) (lf 9002776797980024717326) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416589989) (lf 1135017070347386952) (lf 9003056047545201262654) (lf 12416589989)) (node (lf 864796144299327646) (lf 7379562416274619760686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15906676933) (lf 1071972721602969648) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 1153002877057728532) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8707691956389057855526) (lf 2617368583)) (node (lf 96218744414351) (lf 864774698855563288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712325) (lf 1135009369001164858) (lf 1712325) (lf 1712325)) (node (lf 131407344681134) (lf 639585917903945736) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10182981044251920580612) (lf 3441023) (lf 9003056036550084984874) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 837756400565698590) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1004380791356112904) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 1044909887320457224) (lf 16577781943) (lf 16577781943))) (node (node (lf 532505) (lf 13087260716) (lf 7674701319752812838968) (lf 532505)) (node (lf 855786745484361882) (lf 1135012667535654956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 1004396186532397094) (lf 1826975) (lf 1826975)) (node (lf 115457138711704186097745982) (lf 1062927584633257998) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1400875) (lf 123158389571680) (lf 9003074085033454960744) (lf 1400875)) (node (lf 4362543153) (lf 9150512897748741242926) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 950367285863284792) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 8560054952304818077732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899151881) (lf 3473761) (lf 9445669805729839185958) (lf 4899151881)) (node (lf 3288719405) (lf 954846691403137048) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 954868681635692608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186193) (lf 8560027915313891016712) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 8707691961886615994416) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 927828393113272350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1004417075240370184) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300021) (lf 9002947931467330224136) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10773348923200854310916) (lf 1008913531129298998) (lf 1062953972912341052) (lf 10773348923200854310916)) (node (lf 35738356244527) (lf 116555749425196) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 1004403883382341674) (lf 1892581) (lf 1892581)) (node (lf 70926889590849) (lf 9003074035555431710734) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1053944579064422562) (lf 7822131139562495524888) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1663171) (lf 1116988373556199470) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 129757338239036) (lf 16712016103) (lf 16712016103)) (node (lf 3244331) (lf 8781478931584518651940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 43433863667727) (lf 3244397) (lf 8707664936990316838954) (lf 43433863667727)) (node (lf 11289920815357025861650) (lf 864777994169057310) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101206735) (lf 954873079682203720) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147))) (node (node (lf 828746454143238280) (lf 864777994370547742) (lf 8707746005082144538672) (lf 828746454143238280)) (node (lf 16711622839) (lf 900815587817930796) (lf 16711622839) (lf 16711622839)) (node (lf 15101272217) (lf 1004407180038225934) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 7674584203072756809742) (lf 8523833459) (lf 8523833459))) (node (node (lf 15503515783) (lf 900827140743299136) (lf 1099005860212703292) (lf 15503515783)) (node (lf 69823216672799) (lf 7600878309163263246382) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1153044111562899498) (lf 1876069) (lf 1876069)) (node (lf 141303889002688) (lf 8707628896098669903892) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 26941189349415) (lf 1134990677302935576) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486430125394151096454) (lf 927841586313281590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 1099000917376532542) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 8560172045895129923620) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 8781415882289246978086) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 7379535382582227583000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560226109437932765320) (lf 7600959380553625829434) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574799) (lf 1153049062921994344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 663601) (lf 3506553) (lf 8560145027595900534826) (lf 663601)) (node (lf 16443023509) (lf 7084369466302363254814) (lf 16443023509) (lf 16443023509)) (node (lf 1098997070630109380) (lf 1117009263874408532) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549861) (lf 828737102253850632) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014031999119) (lf 116559171977260) (lf 7231979458684443410482) (lf 105014031999119)) (node (lf 33539064422427) (lf 954865381221548076) (lf 33539064422427) (lf 33539064422427)) (node (lf 1663131) (lf 122606552842276) (lf 1663131) (lf 1663131)) (node (lf 141304224768245) (lf 8560081961807954444302) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 15637880997) (lf 1117005970372755534) (lf 8707800059272789360708) (lf 15637880997)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1153037514895786032) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 6789149506826970382372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 1044926379994873894) (lf 10134560903)) (node (lf 131403384971407) (lf 7600959361861928157208) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 1135009369135480890) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 8707502788712033533960) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268876947) (lf 878288798956634136) (lf 9445795908718429044778) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 864777997390446622) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 1004396184519131144) (lf 1777815) (lf 1777815)) (node (lf 66528440295481) (lf 1152996279987961864) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1297089473536049176) (lf 954858789453594670) (lf 9445615772429915291704) (lf 1297089473536049176)) (node (lf 1126002723126591642) (lf 1008916274136809516) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345441489) (lf 1004407181648838694) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023841401) (lf 7231979438893234110478) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 32438747488267) (lf 10939777136) (lf 9445831971600308535400) (lf 32438747488267)) (node (lf 106115691389105) (lf 954858786031042606) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 1071972722139840568) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 792723698397610020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004103) (lf 3162467) (lf 6567833617236861780010) (lf 13490004103)) (node (lf 7583703087) (lf 9150593950447406153752) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1008911878103760960) (lf 1712209) (lf 1712209)) (node (lf 70926084153393) (lf 6494001586253917896712) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12282159251) (lf 83570400452632) (lf 855780690384879664) (lf 12282159251)) (node (lf 1515577) (lf 9150593953745941037086) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1099000913752653832) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283577) (lf 9445795890026731372552) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 936856480001851452) (lf 1368103)) (node (lf 69823350956087) (lf 1117015860944044076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 1004407181917274154) (lf 1876131) (lf 1876131)) (node (lf 70926621089889) (lf 738671706776043540) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 33538124898341) (lf 9297870665461944008728) (lf 33538124898341) (lf 33538124898341)) (node (lf 11953940565910645915652) (lf 837769593765707830) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016073) (lf 134155384815676) (lf 16712016073) (lf 16712016073)) (node (lf 3391789) (lf 882795691481989156) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198697607) (lf 3342703) (lf 7674674290458467172394) (lf 113811198697607)) (node (lf 12550824083) (lf 1008893184392396830) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 109959619412040) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 8781415865796572561416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667656) (lf 954870333990141982) (lf 8707800048277673082928) (lf 972878684850667656)) (node (lf 16711622839) (lf 95665028186156) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187708924056) (lf 1062965520066510862) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980598971) (lf 6272640660667535507470) (lf 16980598971) (lf 16980598971))) (node (node (lf 127005875298439) (lf 1008913531800387648) (lf 1153051255569743932) (lf 127005875298439)) (node (lf 106115691405495) (lf 9150404811357684154414) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 1004403883784994864) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 8560081965106489327636) (lf 3252619) (lf 3252619))) (node (node (lf 34637904994343) (lf 7084333434206809341976) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874311) (lf 9150593966940080570422) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 1044951125180874820) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 8781587017975575740452) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1409359877) (lf 3424585) (lf 792724797909237798) (lf 1409359877)) (node (lf 131403519221931) (lf 837753101091291160) (lf 131403519221931) (lf 131403519221931)) (node (lf 1695947) (lf 8265069188806141919290) (lf 1695947) (lf 1695947)) (node (lf 110621361578709332567834670) (lf 1099008066416705644) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422724115) (lf 3375485) (lf 8560172049193664806954) (lf 3422724115)) (node (lf 134152365310100) (lf 9297978755151535980574) (lf 134152365310100) (lf 134152365310100)) (node (lf 778329) (lf 123153758945376) (lf 778329) (lf 778329)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552427150) (lf 10939662380) (lf 855785088431390776) (lf 999903581552427150)) (node (lf 94905178124558541550600218) (lf 1135009369000722476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 1004417077119418404) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975724) (lf 801718803024461838) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15637815433) (lf 116561319690324) (lf 9445795923012080205892) (lf 15637815433)) (node (lf 35738356228145) (lf 8265042160611307880494) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 950367285460631602) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8707610890496253411364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707718977986822127654) (lf 11208351879)) (node (lf 131404458745999) (lf 9150485864056349065240) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 9150485886046581620800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 7674512142180183867400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 878301993096364056) (lf 8560090987698906873904) (lf 14295441557)) (node (lf 135802505339063) (lf 8265042151815214858270) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 950360685572194312) (lf 1827015) (lf 1827015)) (node (lf 70926621024313) (lf 8707718961494147710984) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 417827) (lf 95668451278894) (lf 9445777902016500924472) (lf 417827)) (node (lf 68723570860077) (lf 109959619084332) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564909264) (lf 1062965521677123622) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023808625) (lf 7674728318260832927758) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 90068884478223274941366282) (lf 138551552360572) (lf 9445831974898843418734) (lf 90068884478223274941366282)) (node (lf 106115624272048) (lf 1008901981559586862) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642313) (lf 122608297689148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2885902347) (lf 3178857) (lf 7231916403891613597738) (lf 2885902347)) (node (lf 7583834161) (lf 1134990677303492632) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 9298276011418640646208) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184944) (lf 7231871349203642138632) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1062946276330930224) (lf 1253401)) (node (lf 66524816023577) (lf 1134993975838375966) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973286937) (lf 950352989393338382) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 6493920524759159963662) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10847144907794593103878) (lf 900827140340645946) (lf 1153029265336860732) (lf 10847144907794593103878)) (node (lf 34638576148527) (lf 138546787516460) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 1044951123436044330) (lf 1892515) (lf 1892515)) (node (lf 141304224751841) (lf 6494001592850987663380) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 59926672416805) (lf 837753097467297816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 140752454680636) (lf 8255283307) (lf 8255283307)) (node (lf 3178801) (lf 1071946878650122276) (lf 3178801) (lf 3178801)))) (node (node (node (lf 113261375774854) (lf 3482023) (lf 9002839863767970807850) (lf 113261375774854)) (node (lf 133603213631667) (lf 86869874671646) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 954876378217087054) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 6789194527430081380360) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1302683) (lf 1116999920575774750) (lf 8707908134668730171440) (lf 1302683)) (node (lf 16711688377) (lf 837769590141796396) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 1153044109683851278) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 6494019603950962294798) (lf 2072701) (lf 2072701))) (node (node (lf 11208532105) (lf 1135014321366990912) (lf 7674728344649111994430) (lf 11208532105)) (node (lf 106115691372703) (lf 7379535394676855488558) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 950367285326413872) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 828743699323617300) (lf 3350935) (lf 3350935))) (node (node (lf 61026184060943) (lf 8264925054926368129048) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745221) (lf 1135007169977909302) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712109) (lf 1099000917779185732) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195197) (lf 9445777891021384646692) (lf 3195197) (lf 3195197)))))))
set_option maxRecDepth 524288 in
private def p37016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc2b6801d0d5e48e606e82d2a46717a47655225913a1f320dbc17b036d48461898eac836f06dc7564605813e09a2172c201246639c20dbc1b71d760b94767921106221812908d211244a39c291bc77b0fd948d60818332a44b39840c78e9d036e3aec15482e51d9e04ec9128e3f0282064c1468ec91d26167c04f82690fd21dd43e0815d246707b4107920ea423063c74e81b71d76398415482e51d9e04ec9128e3f04020c4c0c9828d1d923a4c2cf809f02ba48ac13441b785ca3b3c9088ead1d9648cc73881db0bc6398409d92251c7e063c74e8193051a3b24749859f013e0a9c18a82690fd21fac3ba87770f821f3c0ae81b7038148ce1728ecf1cc248940c78e9d0282086c0c9828d1d923a4c1538e3f1d26027c2cf813b1996333c0e581c70ac617e42fa830f064e3b3413487e90eea1f040ae841d042200ac719801d0152131c08b844d010548469088eaca463471c056521185ca3b3c730813b244a38fc0c78e9d028248c47388193051a3b24749859f013e0a9c18a82690fd21dd43e09209242238cc1cb922ea4230b94767828d1d260c54730813b031e3a7415392251c7e027c13487e90eea1f040c98ec90b3e48cc35f8ed1077648bc908523385ca3b3c730813b244a38fc0c78e9d051a3a4c04f82a7062a09a417187e711361fd2918c5ef0436072a302c28d1d250b9673082e50c0a064c7644605831e3a741548ebb1d5a04ec2cf86050dfe1c243828ecb1da216441dd86130bb617a42f78ecd1ce208149178e3300ba48243e087750f9a070c19f81bea45f089c1324605831e3a7435e8573244a38fc2cf86050b8e0fc49138685110e1dec40b85c30cf2489471f922f1d820f2401383d6a45f063c74e82a91d76489466583cb0b2e0f7424d84e709c648bc2198ecaa45f192476883bb0edd489e24084871d8248161e5859707b918160c78e9d0d7a15cc1548ebb244e3a4c9128e3f028221843ba886d110a1a1434084870a963b0475684331d96182c30281db0c6a39c47668321043618c2762c5ef03990b9673092251c7e063c74e81931d9215cc35e859f1d8a12042438ec10796165c1ee83f10b8e21943bd87f905c93b1673081931d92167c0c78e9d0d7a15cc33c813b244a38fc6658ec51d820f2c2cb92310b8e0fc41ee849b09ce138c90282e30fea1fdc3b987750f7e1e6420e8001001648ba902c3970ede4812918c13b10be21843b987750f7e1e6420e8001001602c2762d2251c7e009c1e883c903263b242cf818f1d3a1af42b9813b24621dcc3df815d05ca1fdc3ba8813110a0f54762868485cb0b9474e4ec58dfe3b1476587091d593b162c886130bd217bc7625231879215cc40883d6a45f471c057522d91361f2a913c18f1d3a0a9c09d8669244a38fc04f826d0fce1dcc3fa81931d921af4172d1c705c948960c78e9d244e3b2c2c8817b03260a2c14b8e611d923ab47498ecf0276167c15385730cd2489437f86130bd217bc7668e71040a0c540ae826b24571f04914c89d0fd1489e14582971d5a3a4c76787090af24896334813f031e3a740bd81931cc23b2415386bd0d02220c3b987bf0fce1074911c00b04d9488625b86e2a43f12dc16948159116205290dc21b038d485e1498ece836f080475d81ed001204f41328397076e0eec74e8ed10d7e06dc20e87bf0ee61fd417141b784023aec0f6826507763b441db81b70546486c749921d1d96192490b521d999610cc760828b051a38fc24e91c701de3b3c24389e6a42f15c42f181af027a1824435886d10de1dcc3ba87770f9621843db81c1037a000c02e81ed1c66485c730920104023aec2cf85c323823934132818f07763a7435f8ed0a43707b41538e9d24330edc132521783da050c01f81790b663b348e081f51c9a05ec742521591161eda909c5f9039948469048e32a41f3b34906c5f50395482e2718538a41304f4017820302bd481e25687a9112620ea902cead1da20ea474e4897a40a225c8d78637236d481644b91b2a37300b42cf815e9d8f0f2401483d707a63b1c1fd84871c7d3b1e76783fb1d8d225e44b86490c6a46fa44bd1b90c7a46f2410c655080631ca3d1c1ab0346162c2ec478385f60f1a3c0c1d3062a2baa254c895112e1e043c188210f46101425480eca40721fc41052019cc23a140f78e70a3ff272c4e985bf13a93b168ff82051d9a0fec76251ff9ce20fec73751fd84be094c50051fb84ae093c59551f98a5611bc8fbc41f089d103607f8118880f103420384caa3eb0c841418561039d47ce2fb81caa3e347c432c8653227947c6866864b219d47be2f98628a3db0cdc8f5c6fb0df215b220ec59f02c1105e20e84b3082d479e0f6806923cd17ce2f985f10a3547a627980f4a3cf270c03689cca3cb040400e51e389e603da8f0c84b0b97228c41745c98b9615042e451df8282050c0d4482b8f0620aa8eec52d07c6107c236844ea3b71bdc39246318bea073a317c6310ab218ba198c2f909ea03da07cc1c70396040c2fb85f90a3503be07c84b701dd0cbe1988519065d47662f18606a3af16742f28620a3ab08f40bc51d38b0e17628e8c60f0c2215b28e7c1070235473602c8418a397138416e86c689f318fc31c916a893f11dc24f84f90919472607f811aa38f38fc0738e9ca38b3b34765863b1d09470e09e8209062606f28e0c139029d) (ReplayFast.packedGroup 6 0x152c0de478f801a39c409e8e61036e480413d8e9d0f1e3aec154815d0f821dd43e687bf0ee61ff4742839f0356162c00392111d5a06f492183450bb649ac765478f836e3a74742880704f600340db92011cc239c40038ead051a3b3c3c78ecb0bc61c2493b92228f1f333c0a081b70356162c8e385a70bd2184c907878f0f461c82907c5150de615b43158629079a08fc22747a38356169c90b87610c5208fc8ee87a28f1f06dc0d591c70b1617a4003800d2402169c13d8e611ce205044878aed0ada08fc13c82751c66017401792090f860e3c3148777021e10dc3c78070a38f06dc00692011d3a471c0038ead051a3b3c90e920ea44704f43df87cb02be00240df520f801a39c476685e5000e06dc9078e84a38f06dc4038e8484f73ab413d81b71cc2168476685471d3a00349008e71027a001c74283a5238e06f40df92110012017475d815b1c6608fc3df8aed15d21dcc1bf87f514d2048c17051c7836e3a1474e83a504f6398400692011ce204f43e587cd0ee61dd43fa87c105c2056c00492231d260a2c8e3427b828206dc0d5858b1cc21684766859b1d3a332c66782a71d26492c00d827b014e17cc2b652778ee61ff41a4524b801a06dc9008e9d0356162c2a085470a9239842d08ecd0282492c71f82a71d263ab41468ecf24ee0c3c1548ebb054639c409e80070506158493d87730f9606fc02e8e33047e485a93dc1b71d3a06ac2c58e61054e3a4c756828d1d9e0a8c3fe927aa4ef06dc74283a5001a39c409e8007037a1f2c3b987fd11060d1492785e924ed49ee0db8e85074a001c0a0834306920c3c38482831d96158493552799d9a08fc7195277a4d649d693186828ef30c3c3bc5223801a06dc9008e611ce204f400385470a92167c0df8ec90f9a1f3c0cb87750eee3a743e087eb054e488c0ad52698f9e4914904525d8bca3b3292dc5610c55493e3848ecaa4970a2c1488e93054e3a723f3c08b1d091e060068e71036e3a141428ead0f023a4a006c1b71d0a003474e87e7100f0e9475647e78fce3aec4038e61045a001c0db8e85028249dc0e381cb0bea3b345958af706ee07fc9368e32900f1f9c75d800d1d3a001c0db8e850282201c1538e9306420a34756924b1d9e071c0e682350bb617bc907cecb238a15e4384924e900f04ec3f38ebb001a3a7400381b71d0a483c0f68235046638cc40387bf0ee61f7c3fe826124b64712907c7e71d76001c0db8e850282071c0e585f51d9a07ec576837715d11f9e0068e9d036e3a140a0925d0ee61efc3f38e61027607dc154927102ba168490747e78fce001c0db8e85028249dc585927502ca49a293bc1811d9206dc74281410c9a19047658ecd0bde08c40e5527595ee059458547e783023b241a58155001a3a7400381b71d0a0a94749828d1d5a3b3c35e87e71d9619343848b2b16ba2d7c3b083c0a4db08bc01f81cb0ab205e2934c1fd241d49763fe87df000e06dc742925b24ba17d476691c503fa098292ec7fd000e05040e6830f06863ab292dc155028217bc0e686130dfe001c18783451d59489e0848332a42f169c315492182760a9c135480783da49c40178ebb244e057a006c8070bea0032403c17d1cc204ec0cb8ec9000e06dc7428ecd0c820a4c1428ead1d9e3a4c2b98669001a17bc76587091242496a006c00d061e05040e6400d801a49723cbc5910c25003600687788ef7222c400477982fa398409d829305223b3c71f8669013e09ba006c17d1cc2065c764859f0fd21dd43e08065036e3a140a0800d03f6483a006c00d242d019e08b807a801b05f473087e90eea1f0409d81971d92167c0af800d00ca1fb43bd885b028215cc334854d0bb6072a032c13b03da05740af82af005e3aec1198e32800f06dc74280070b223b2c0f08eac800f06dc74281411d5a074c0f08e711d9617bc0e681cb061e07b42198ec1000e0f243cb8ecf052e0a4c1468e3f1d3a3a4c1d2813f013e49a4730822d045e3aec71982a504d21fa43f687750ef6201c3bc837300ca019c0095269827e07b415382690fd21dd43e0927102ba3aec913c5a1046a3b323cbcead036e3a140f08ecb03a639c42f78141039a0c3c0e581ed08663b0400387e71d3a05f40cb82850522398420b8e931c7e04ec91387968fcf332c2f78141039a0c3c0e58ccf24da1dcc3df87e724d23a4c196832b04ee0c8475d92711cc2059c00e9273879e146a938c1ed02760aa40ae815b0b4200bc76682371c6549be32085c2a4d304fc334926904d549b60db8e85074a17bc0a081cd061e1ff49358346800f00040028007004e38fc14b828b05223b3c7498e9d0afe19a413787e70fd21dcc3ba88830f8249ac34086bd1d92060473082a702b549ae37f8612a4d30a941538ebb045a3982933d213039a17dc28d5265811638ca931c48724c310cc760525f879215fc24383d68f2f19a404f80b104de1e5c3d2c89b0fcd1e163c287a4a4bb0a14749525b8bba1674303854d10d6226c42b525984763aea92bc0410995495602284caa4a7205c928c875110d493e303826110da493644e87e0a49707b40db8e85028207ec3188ecca49315343e0889d10b121c63bf8870a48f226c3df52458eee1f0a42ec54d0efe21723d8c8750f61490e2f181bca48317ac2f6851aa47f17a4315523d9ce23a1490081f105823aea91dc56d003a)) (q (ReplayFast.packedGroup 6 0xa8c15c82bb1d7639841378e71039a071c17285f5043a3b3471985a10bcf00bc0b1426f84020c4c0de81bb0a8e00240b140b1800e393409c8581004a054c3dc88750f36051c04d80a70162332c66792671ce2001c72681390b0200940a987b7111621bc0038e4d0b02498c76587090bc6182a0fec2891d9e0a1c71f8ead028e154c2b081fd1d9649ac0a382871c7e3ab41448ecf0ac2199c0fe8ecb000e393409c8581004a054c3dc8875110e49d20fec0071c9a04e42c0802502a61edc445886f0e12182c2f1826e836f0f9c00e418ba4c23b2a038c3c9090e0f52007ce85001e01c418781fd03da062c73881b70ee6001c72685b30b5a3b3476485770dcd062e742800f00e207f40f680071c9a08c41168ecd1d763ab40ee85e70c82062c76441fd861e0aec0a380071c9a06dc0bc818b0b663b2476685770c821b9c73883211d5a3aec0ee81fd0bcd1b9e0038e4d027207440fa84858bca0c5e1c581bc836f0c3c0038e4d007e38cc75683170f661edc44d888b0f9620042428e7103e601740db4485800e39340ee877487171f3c44587b7029901c600782bb1d0a051c0038e4d027205f424286070dce073c73887a30ab6199c33881791d9e00ac01f818b0b0238cc76482fb00ba053475687b311361f2c3c68857036e1e3c1898ecd1d760e2c316810f086e01c23d1c1470576181c373817d05060054756817903160bec2d98ec91d9a19042f3838d1d75181e0a385590ac205e400a8282890b003c24281670f451216742800f057605f40a380071c9a04e42ac85b30b5a1b9c7668ec90c0e19042bb8e71029a3ab42f387b31d76226c11c87cb1c66017424247a39d0a003c15d817d0316181c73887738ee63ab23c7c5e50b3a1ff23b9c0071c9a074415d8147062e1ecc44d87cb090a017471991d504723b3475d86838bca470a303cec91d0a003c15d817d000e3934118822d1d9a3aec3208ead03ba179e18b839b0f6a49341304485800e39340ee8139037e06dc2f2831324b23b320bec1ed028e12140bc8015007e0a0c719856103e605f2242c1ed0ab216cc0e78ecd03ea39c2007ce85028e398400781ed240207ec0fb8ecd1d7617d419081ce801f3a14007889b0f663ab418bc0071c9a077418b82891d9d0c660038e4d0052498218bc1390b020532007ce611d0a0b5c1338147000e393409c87bf0f96003c14382891c7e3ab4767802503ba052c3db888b10de1e3c3d18e710eee0c6418983171d76181c24286ff0e0a3b442f38ecd0b42179491145e787720e343b4823f0db238cc764859f241112160038e4d027200940a587b910ea221c2c08ccd19921dcc0df85470a96179c0ae815f0d021a0c018869f090a0ad428487f11146210a3b9c0071c9a160409c800902be152493a4607800e39342c08e8503ba04e476587090bc6476430381bf0ca201747688e3307721dca3d1c0071c9a04e47428ead03ba00940a587b7111621bc2c081cd0bea17bc92786079d963b348e285dd0c0d1e3e0038e4d02723a140ee8e3f004a052c3db888b1002398418787770eea39c2007c7cb0f7e001c72681390546003c0ad859b0a8e1684004802f1d9a38cc3c081bf1ce217d411b862a8f03001c726877f83ba3ab23bbc7cb0f7e06f40dd85470012057a3bac30f06423aec1cd83428ee708fc1c646e7800e39340e8826f839a39c20dcc7b7111620041a141b7827207440dd417d839e39c2007c0071c9a04e415182bb02ba3982006c1390aee054a003c6e7001e05f474e800d1ce206dc7428007037207c41378ebb247a3ab41d28776800f3ab40068e710dce178c76585910bb6152c2a1800f03023b240be8e9d000e06dc74283a50ee63aec189877504c2195c3098ed10dfe1c741a28ecf100a1af4340877f11111dd60068e71036e3a14007817d1d3a0e943b98ebb06261b9c2f18ecb0b22176c00387e10eea1ffc93583448ee7003c0068e710dce179476685b30bb608ec31546e7801e060476487e30b3a3b3475687810f1e3aec3d182c1061e09bc3b946df8dbe12d437347e38fc63ab23fec1bf002215323f1c00f03023b240be8e9d000e06dc74283a50f020a3476785730d7a1e3c75d82c104de1dcc18787a31d9a190413085c30fc61f7e44588628f47003c1608141047616cc0bc801524b60a0a137c00f001a39c40db8e85028209ba3c7c00d1ce206dc74281f124221dca3c0c1b71d0a003c0be8e9d074a00347388e93062a1dcc0f887771d751dce0aa81b71d0a003c0be8e9d074a0604764800d1ce204f400381bd0f961dcc3ef87fd04c20d14320864d0dfe3b3476587798bd2184a3bbc155001e00347388007036e3a140a081ed03ea07cc7668e330b6600fc0bc87771636003c0068e71036e3a140fa8ecd0b6607b40c08ec90c9a48cc315477786ee243c8f6827b82120072137c1f503e63b3471985b3007e4752007c27b050a3a4c00787cf0eee1fac13d800d036e480413787790f0109be730800d1ce204f40db920104f6065c764859f001e1f343ba87c102ba0abc75d92091c661f2c3b987df000e3a1411f8ecd0c8209841d58eac801f398413d81971d92167c00681b7240239c4003800f062a3ab2007c13d037a06ec2a58009001e057c915826e84f700340db92011cc239c409e80071d3a09ec3c78e93054e05743e087750f9a1fa475683151242) (q (ReplayFast.packedGroup 6 0x1c7268139063205442c192608023000c74980071c9a086c11a8e851d9a168403287bf11361ecc3bf814a801f052c3d9889b000e39348e3854324f1000e001800f000e07f40d14003838205f40a587b311361f2c0fe800f028e001c7268139199e000c75d82c103e2181c00881cf1c6639c44438ecd0b6605e402291f70c5907c60018ebb02fa052c3d9889b0f96001c7268139045a08ec11c91c31ce100463b981ac8007003c00381fd1d0a000c151817d028e00440d6877324c905f60fe87811d0900460fe8e850382000c151817d001e3a741cf814b0f661ed444d889d0f961f8413080111ce207c4719823d1d9a1a0c75641f183fa1f9a008c1c103fa051c1188ec52389000e0078e9d03fa3a141cf81c1000e39340a3813903e207b40018e7104623b1476591c50afa077c13083170299000e0f881ed001e3a740fe8e85073e001c72681d102961ecc3da87bb1136227442387cb0fee1f8440c82e304c21acc001823d24c9000e74280071c9a074409c8ecd238a179432081bf1d92000c00885ad0b0a17641f884331d82160c1e941f1801e3a740fe8e85073e001c7268139199e1e8c73881d103e2052c3d987b5113622743e587f70fc20b8c13086b3058e3b348e288870c8238cc764803f00fe16b42c285d907c610ac22642c7801e3a740038e4d03fa3a143d18e7103e20e7c0e8814b0f6a22743f082610fee0b8c35987bb108e20643d9889b0f96051c09c8ccb199e16cc3db8ecb0afa19342f18ec9037e000c008805d1c661dcc16382c90c5615442ec83f1080e0f4c76047b78b6648fa3d1c1c124450c5e92687b48383003c74e80071c9a07f4742830f03823aec1cf8ead03ba0c5a3bbc2a90b421ff23b9c5ad241d0b963e7888b0f6e052a0e0c30f000e39340fe8e8502720c8419283231ce207440a587b311361f2c0e08ecd03ea17940de41c1800e39340fe8e851ce207440a587b3113604e40e081ed04761ddc73041c1800e39340fe8e851ce207440a587b311361f2c6658ccf0382178c3338eca838307f474280071c9a39c40e88147027207040de805d240248f490841fd828e1dcc17281fd1d590b9617281470ee6486c7388ead02961ecc44d87cb05ca1e8c114925d24311e8e3d18ecb02961ecc44d82e5028e218c9188ecd0bca222473082c1007e1fc2918c00f000e17a431585b30b4e06a2431c7a31d961dcc0a587b311361f2c1728147000e393409c8ccf1c6601742a18e610582218c4438ecd0b6605e431680450856113a90cc0071c9a04e40f68227037e017471947a38bc6001c726857d02961edc445886f0f66226c3e582e50272182c3838ed1077648bc719805d037e07b4132477385ca001c726830f064239c475681d702961ecc3db889b11161f2c43787730f463b2c2be85e30c161c1c76883bb04c91e8e1728323064a1e8a487c5b30c550b9648782e5000e39346658ccf02063ab40f181d71d9639c4589c32d0ccd1b9e37387be890b07b410c81bb1ce10b961728397121e0c3c242477b8ef61eda242cead062f06e40a542e5921e0c3c75d8147000e393409c8b131ce20c5c73082e524321dda18bcb131ce2243c18780071c9a04e40c38ec90aee0c5c0f68225090a3b3218bc0071c9a3b242bb8b131ce2243c138830f1d76051c0038e4d027248c40bc85b31d9a17941048316a4633aec0078e9d007e38cc1038aed07323ab2589c90f1d76003c74e8ead0732052c3d9827111362c043df87e315da0db4598490f9d76003c74e81471d5a0e640fe814b0f66226c3df890f16260c4c73887e3038d243e0a381fd02961edc4458801246239c4189890ea463098c911c147038d48761158264a433226c3d9814aa42316cc719920f807e05e20fec00703fa39328ecc3a105c1471e2f28888a3873b3471988878bca082c02e81be8fe305e401f800f02961ee443a879b0aba221c0a3801c8297001c72681390295150e01782030272150c0af85410a8e05343f88cc88a8704e43df87c1113622743d987cd029a150c664414b829a052c2be83191d953b1e03d8ccd807a132a401c8751005332602e8203037d243e0078e9d074e0d0a444c2051111221e04d80a5110d22262d09222910f001c7268e3f004a48c2431c5db000e393409c81c1037e0c4c0f68ebb0582181a421c1390295201e355880589e2175c37147fd8272083c0ae47e38432086c73092711d751b9e44d87b302a106ee0038e4d03ae04e434181bb1d9a01741158e328573151c0b1400f800e39343f18ecb001e02c60f18eac801f001c72686e70fc63b2c0038e4d05123b3c2c080b1061e04e40a987b7111620040078e7106423ab475d8709073a0d12007c7b311361f2c3f18ecb000e3934058830f001e04e492181ed0572486475d47f1a45a1eca3f1c0b10fc6040c3d147e38162001c72681390bd60cb437b8ead1ce20a1c14481d71c7e3b3c012858102a61eec4238819000e393476785810c26163c2c28ec11d8e3b223d1cccb199e199a3c7c84710311e3610e81ca8eeb491c3d94773800e393409c81ed045249740de46e7804a0a1c71f46678856146a15dc3e508350ae610081831cc109be214851a8163051c0038e4d1d5a02c40fec1d703c639c47628eca8163001c72682891d9e16041438e3f004a3ab400781470272054c3d9889b0f7e1f2c0fe80b10506) (ReplayFast.packedGroup 6 0x22ac29388a90e590bbe355869105de1b82943c6f10a4e0d8c352872ca50b1aac17c86e4a5071a7c36547d189d21f42940c8231039122e23b848a901f14bc407487b8a5614ea3eec3e10809085e43f87dd042d1df6449887a8027004c423877c8fa31a643e8527f88ee02ac246527d88d243d2935c6cb0c2e49ac44a483390a620ca93dc52b101f13bc29d4795901e1e52411c8ab104549e637b86910e4149de2d38628a4eb149c34e92748dcf051437352758c32198c39892718c5a21e2058c479016149ae331887d90fe21f2933c4b709921b820a8c52f02a1473e29791cea4cb22c4931c87f0fb9498636382cd859a2282911d2230d8d49762df8404a4b3131c26282cea49f107c28d522b8a4248aa166c8a3111d0b2e16584c9059948ae375869d08ee134c33e922a90332064361524d89d203ca925c4770cfa123291ec69909350ae629782b8a46713bc918c0d305da221a915c48d105e20cc4518853111e22b445386c30e5618d438652238b96223a0bec69d02f91fee45187faa4331bac1c547ef91561fba3d1c0ff0a5e033c27791c9081a14ec1dc87a30219484608187e9241f0a54086520b817a4806081810ca3ef02e400e51c781fe12128e2c62d1119470e1f08837915620dc2564ecf81560432766c8b1105321fc4144ec985fa03ba760c2fd078d3a4e3b1853a9cc313742df86ca84ff47ac13f47ad8a4e0dc43d64e3f86ee0efa667c0ff0f01332e05e80ee9117135c2328534863311f428d427f87060ccc19a827f06311f4623c87d0911313d437084c9110f02f407948638de61c82428c52b09da14ea40cc4a7080920363fc854d10ea216a3f9c52f0fe51ff626084c90fe70dec8e747af901e1eba3f8c5190e411fb644987f28f43224c3d047eb8d521a9c2b640bb817600723f4c6f70e41062e0c588a88fcf082c87047e38b0a184a24bc479092d1f8642988508fa302fc24d47cf8d121a4c2b647cd84e20cba3e5c6ed067a1c423e1c27106651efe27a80f28f5b186439747a381ee00d418b47818a5e0dfc06d811a8eff13d40e741fd83fa20ba163c52b09da0b1a373c5ef03951a0e424862d915622a2303c271059d179e29386a506ae1cb2242c0bd021910761e286d7077d0e6e05f810c8717149c352836f0e590c660e2856c862f02d400e41b98a5606e2172c3e308350b2645188a0858f1d9429d42b9870a036c8e7417d8a4e1bac39e817d0e5a08ee45081fd914622b20dcc4ed037107c606780f2839f034c07941c18d0e1a342b641bb90a61eb20dcc75f0a75062e455880c82fb1cf40a9c6eb0e21054606791ce829f14ac905414b8052053a058c3d909310196118920c802316dc2da84ca801f17d43154005800e39340028e850efe052c0078ebb000a3a14756839b0372003c75d800302a63a4a002c00f1d7607b40018e93000e393409c80651d9e16043348011063639c410e8219043e38cc7308ecd005e0abc2d081630f7e1f0444d889d0f661fa4136800502a100460018e9300ca3b3c33480071c9a003c75d81ed027205f473880111cc2088c0588e3300ba070c3e7888b0fd609ac15281831d3900460be8e7100063a4c0328ecf0cd2001c726800f1d7607b409c82af04d61fb443a87c50fa2062c719822b1d9a17942d080108317017401782b9038505f60018e9300ca3b3c33480071c9a003c75d81ed0272087410c821f1c66398476682af005e1684135922b02c501960038e4d02fa01942c1857d031505f60078ebb03da000c74980071c9a04e42a380b11cc20abc0be8ecd043e08ac7388e33063600bc0b187c1113a1f340dd8eac82fb176c2f28e71028a05f418781cc82fb07b40038e4d027202c4730854700063a4c0078ebb055e1794738821d1c6600bc0b187c1113a1fa42a5826a81630864112925d1ce101960078ebb00063a4c03280b1055e39841128ecd0b3a061c76440b1801e3aec0f680031d26001c726813901623b3410f8225045639c47308e33063600bc02e81c30f9e222c3e1815a816315240078ebb03da000c74980071c9a04e42d08e610432088c7388e33063601740e187cf11161fac135406582fa3b2c05880651d9902c60078ebb03da000c74980071c9a04e410f8225045639c47308e3303820abc01787cf248a058a032c17d1d96003c75d81ed00063a4c0038e4d00ca22743da87cd0fd2070473880b102a70c4475640b1800e393405880031d26003c75d82191cc20abc0038e4d027209a40028152838304e418d81d9248501963e0800f1d76001c72680651d92067474e8777030e3982032c7c102fa3b2c0038e4d03823a747568065004a0a5471f41c1801e3aec0f680031d26001c72681390fc639c418d81d90716490a0dec13902a101960078ebb00063a4c0038e4d027201940eb8e71043a08647198e61005e0abc373841c82fb0c640078ebb03da000c74980071c9a04e4756806503ae39c410e82191c66398401782af0dce058a032c0031d26001c726800f1d760c440f6813902a61ecc44d87bf0f9606f42428e711cc2087415785e71c6500460b180090385003e0038e4d0272003c7308221045a08ec11c8e851ce23b3471981d105ca221a007c0071c9a004473880651d960764007406580ca003e008800f1ce101960088e71000e39340e88e85044e08a47198ecd0b4248243df889b0f66)))) (q (q (ReplayFast.packedGroup 6 0x4c562d591d2a6270f8c226531181a603da38fd1d125221c7a954c05301a24aa2987c59307b94c36090930780e60072429c03f10a54c16947810ca4db47940864b2993c22ca408680ff24d94c0e22280870cc54c0635292baa5f3174c2b652a989ea0c3407a52a5819e103294ec4c901ed4a0606780f6a4db04ac53752238c5a208c37586170e56129c22249e1817a038a412c0390349038e41280e313c2136c2708b2903722cb2071c825253a038c436c4e32479038e412929d03722cb459592a916564c04593929d103e2c8c4f0804f104a06e459685bf024629bc23b8b310a4e1a7407184b7081a018c979886d08de2c941f08617080a4a0422240e393c2013c41281b9165a14e42378b2507c2101440e9203106e225407192a4905f488c2464825904a4c04595482593c2209426a882f164d20964f081311652209459384e310f649b43b452e181861262936c82524d920be4f081311652138c43d849b0ed1209659589e102622ca4597852126062c8c41284ed165a16fc4178b30904b27840988b2910f64c0c5918b2b0ed227840988b2910f61cd429c8b2f024629bc07f830316621bac970867925f22094456930726094c2e2449309a5321c32983c3e10c2e1114397806306960472970cb2f13c204c4594887b16621bac39a853908ee048c53780ff25c24c162378b24a5c3278402783e10c2e20e458086ab01b61b8c08d85bb06961014970872e9073149c06386a5107222cc39552f98b964be2981c9e10262207c59452d7a5ae22c2980c45708d611a459492fb16454bfe21f8ecd0e554bf603a840ca5f713ac29c52f98a423b3c24652f782da1abc2dc52f580921062979c03500b54b9e3a586eb0d3a4b9a978c8290f554bbe948851aa4ff19e493f52ed8c321cba975c6eb0e5512ae25586c6a5d34b9420c52e78c2e1caa972c4c50dc94b8e1ee8434a5c318b440e46ad8d5a09d433b52df887e4b76282872a895b12b49018404a5b7138c29f52d98df61e3242cc5dd0ae21714304885910c14b5e4148442a5ab1bac34e872aa5a70cb428d52d1820e0482967c78511694b362c391d32567156c34d40d781ae4aca941c2dd25054b2e0368f4495db170c41f8860903316fc40c486d800a2bb4132886d1d094b262c68612a58f108428d489381ba224a962c4ed0ebe14fa961c4451d9a1cba415c82b11014b06061869aa4bb0f8492e52bf81aa007295ec69d25771bac39652b98232041c1c652b789e2175c8ead1d508314ad641d88af0e654ace13980a8a563107c226527589da14e28f0c51d0e9a19f429a91e1091949b624d8b26a487035405452398de21cb2001c003000e0a6a915c16505a548360b59238a3f70a2c0c082d0a3eb09c416551d5898a1b8a664c61906da1cc2455c1650595228e2eb84168f5b1bac3d6489d8d561b8a44dc03b0995224e06b801c91231cfc93a44a989be12a207cc14501f1221639f922a90ff051c8fa414b8b06052a43bc14524d921d609d8cc890e70514906486d84a647ea302c13f0c0921a609e924282b704ec0ad485382864752136c13f04d909ae09f826a84d304fc134415f8276057a0b1c13b02c5057609d815c837f04f40df41c3827a070a1e9c3c907a50f561e483d487af0f241eb448f88ee123a0a6c139029911062928440891b11dc246448988ee122229ac5230a691cb6293872c822714a4089472f8a4e1cba395c5270e551cce2938732888b1494222443f8a4a10fa221c525088520e64298838907f227441f485b913a2212409c89d10251ffe44e87fe8f3322743cc47b5913a1ed242cc89d10d91f6643f87d88f2721fc3c9483b912620ea42bc89311211f5e45187d6907b22ac41e47db91561f6a405c80b10ed211e40588689037202c40d4789908e1e22065c8750195202643a88088ff321d43fc479b90ea1e6a420c89b1081211644d88728a9b216c2a6484190ae153241fc8590a9914264228508907b210428444ad907a12b241dc83b095920e641f84ac8f3b20e425640cb8f3a032a957c59f02c304ec0b0488b8a46222a956c0ff2557033c08d47318a4e1cc28e5c69f23954a1627a92848eff0be43bf4e938a563a4a92fc02724bd1dce0a187728f1b05143c6480785ee201a032c14500c91036297840ca3e705148f94631828a18c21eec3cb07b919de23e8676815311fc0544179828605e20e3c145038d14f6295853c8a7314ac29c449d88f2127224cc4790931113e296844e8a7f14ac29f43ef879a0fba0e4c145039107360a281cc839705140e544518a5a1142226c52d0899114e296845288ab14b422a4e4d800e3932141c14705050cc60698330823f14bc08f41198a5e046208dc52f0235207e275881e9d8b05147625213828a484a954c73f166114ee29584eb0a754a9e39a8850a54b1b2c34e8b30824314bc09051c98a5e472224dc4e708f2030c34a849aa547041c1c3811d8a5e0472950d1c50d8d4a7e02480eca53b27840988b28a47b11e4061923ca537132407947a78ff61e9a454c4871b25207e29588a88efb1df440f52999066229a454c4730a7122861668710905f1a7439b86eb0a4e11dc269867d0d86223444788ab114622a441788a10e561224386861707a217f45929297883e4a562378434a5271a4437052918dea1bcc2b6528f8a321c92946c893103d4a2e365888d2513) (ReplayFast.packedGroup 6 0x5166297835106a62a4aa0fc52f28222a4ca0f8b7a8f87143428587c2a8af1d4462b5455a8aa33841098d68a8ab08241038cfaa5270bfc94954538da61a6aa28c7752841513e2978321072151362c086690d01512e297944b152b0d741ab83531529512e297944b17ba0d44550544b8a5e0d341aa8aaea89314ac38e876ca88f0dbc1b18aa2a88b14bc5be8a8506d22e62a21c52f044e0e42041c22f010551060169412a87f0d8460a543d86ca0d9c55e543b87220e3c11082d0a87319a4135543785520572a1ac75d0e8e1d4c65254338a5e0d6c1ac834f155d50c60168160a85f1d6c3a78ca4a85b142c295876d0ede1a44392542b8a5a14bc9fb54298a5a14bc0405427806a01faa12c641284716742e25421805e0844a0953fd8a5e4ff41c94d77874e35daa0fc3611719507617d83bea83748540a654198a56317462d873b18a1505e2d3852d282b17a431454138b42057a9fed3fd07215016296852f2809504629792b4a81f14b42978a8300d62e02a06c6bd26bd502e175922aa81300bc2cf815ea80f1d0464e54059526500e0358bb2a8030ba416953ff85260b429fec50d0a1609c419b53fb82be17149fcc8470f914fde01a807ca7eb0bf444353f3851604329f8c2970219020e296852f007e020a9f7c4f50dc94fb61b3837114d94fae01091c08f1b17bc3c653e9846e072a9f3c5410a8e1822949c76125254f9630e872ea7c70f8422c8440a7c31a7439f872aa7bf13bc079468f89ce1a3c24b52bd8e6e4af29eec41127b716241ee51d589e247529ecc4d708b214d29ebc0a300394f5628f8534a5db1bc497644a1916222cc41487e1087e128429a53d3a276432c3269138a6e74dcc64f53ad8d3a4eb29e8c21f03954f3e05f8498a79b21f442753cb87e217627dfcfbf21123f6c0e890dc9f7f3efc0e981dd1f5d3efe7df81d720c54f2615093c7814a0a0a410c6bf10414f1604080469fff42c40eb8ffea787055434b829aa78326ac2df8988a77f049c46c4fb99f724efc7f381e11fa94efe0ee81df229d3ee67dc90e703c6435a9dec9a91312116c4c9539188de14fa9b2d36502624e429ddc0530039214e2d98852a773138c43d52d9820e0ccc19792d9023948e634e9238a76f01d400e53b58f5620a43d4852900d60f8441d84ff08814ece282843ea763047c28b84c708a94ebe0b485b8a75b1b1c8e2872aa75711d4058c4e501614ea62ac85d8a74f093c0d8905aa7474e3c9d1811ea74b47249c793a381b200729d0c6ed0e214e7e0de85c5108e1ef29cec37b07894e6e3789288a7334d4439053978a2a10d29cac10702394e4e25b84c708314e4609589c6a71f041406a811aa71b27841e95243820a490a9c5c37b02394e2607f810ca70f1e24433538594b61cfc52a53838dee0cca95fc0d9257d4e0626984dd1471123e34f848e9903320430d8bbca38714948e144ad8a4a0f84256537f80f20472556caad0246288a978d2f102254df634f9354a6f34de461b874118514de639b874d18554d360e881df03ba422a996c1d703b2437a95ad2b5265a0dc41b38a94a65b2a041b48b68a56b20d41b1836f1505284e2df8890906b0dac1af836d155d20b652d812315b50fe626c937887eb11dc1fa882d106a172c41b8785111e03b41fc86c88f3f1a7c509449f87c24ad2247c73f26990fd623b849f091e0fd4076879f0f0a20dc44c932c87eb0fd42008837111a1b22341c6830a694dee39f8c24a6f3134c2708a4ca6ef16ac2d484caa59f4b3c0764c95a6ee113a528ca5109b632529bbc23f08994dd652a812315a9284e34e8a1315414dce530812715c14dc65fd873f17e94dbe0f18348a67b161c99e536d8eae2b829b5c13d03a2052a3bdc1d703ba41aa1a4c14d0ef60d2299ad33501d94da628e846b25114d9e3529289a51214d2506ca0d02462a629b2caa7024628729b1c52f07294a6694c81529427048c50952a18dd64a8439653618fc214d2509c69d0d3e284a9afd35d13aa04ac52b535d8262048c56b535b866647cc197535982462b629abca6302462b8a9aac4d30cfa1484417535384c60f129a8c51902194d3e8e591c5250d4d36950928685eb016417a80d323c54d2e4388608a69308ec396534786de0dc45745289a51221229a2c67d0d8d4d0e30c8730a683095c30c8662a67f1a4436f533d8b0a1c9a99dc5bb0496199299cc41f00f2115299bc5ef0f2d4bc69788444a66b012420b53338b2a1a6a998c2fb03554cbe39d8b64a65b0fcc364532b8b9e4a42994c5d30dbd4c9e0b2920d059609f400e52ed86ce4bb2992c73f16b5181e25b84b506ee181a98ec37716614c5e34e86c6a5bf015c00e4b3182061bdc3e14b2f8ba217542b64b2d82ce068a595c5e90ad92ca613183c0964f0b2c0bd829a964b175c3724b01a382278640d87bc81c72ca44f0873524f6038a4f0c0e313c202fc5804b2380c604621f7c3ef09952c060718b2913c213bc0a7842f09312786593847701c62ca4277881f0a722c8c22b846f09a22cac592852507c227840dc8b2d166216fc34e861714de209c45792de94df215c946883b0d96101406282d7262d27864f08b27165e2ca440f8b2301c613bc29c846f164a0f8429284d108ee48cc98e8b0114de2cc4991c0c924324c86352931f907622ba98ec0cf26370c040795319860203ba98bc04901ed)) (q (ReplayFast.packedGroup 6 0x18bc297945d281e5014189836928be374a642c52d0c5e51542978ce11ad25174a0794050c2e0da454448358a5e5044a0f947b106a0d945ee486590ca020c6938d43290650a467f8caf19ba33cc2998d7719f6067c67f8ce90a5a130429584b119ea1b9435f8bc1194618746424cdda85235dc67d8cff098214ac2588191030a067c2188cdb19ba1b946b28afd28ca2bd2657d42919fe33a4296850b097e14ac26184b1195e03dc0758d610a6633cc6bb8cfb08ea10c421787230832516c0c38cdc9ac314b4295852f105a27fc522861d1aee33ea693c8651a4e350ea148cee90cb020c6a188651a4e355c6df81d7031e346a693c083076e4ff2432cd4300c6020c26084b1268e37bc6bb8d27041633746a78d6f02f6343443281870dc921961d6852b0a5e061c6b0859d0c7a1afc2bb85c310ca1fe4a4bd35d05cd349e6b48dd30406075c6934def8106520c6f78d56a907020c1dd93fca68f35dc9a39483280a185ca2e54838a5a1434295852f15122eac093848513f534be69794651782519e39f8bbea8cb1d043a28bc6a8b7516c2958bc328ce2f42a2dc52b28b62f143a88bcaa6df01ac5d553479a86020c260852b098614bc2588ded1ad2374c9fe83bb03ae38a4692819103265014a2e80f70dca1cfc9af4d4381060eb4296852f01c64dbc1db83bb268e018c29684c1096235dc6a1820b19ba353c6b781870dca358435f8b470c3a2d926a1cd690406350c0c38db91c5214b4260852f0962384c37286bf168e01bc53d536f8106355c296852f1bde4d1e578806b14d137be296820b0c5e37b2041c6e70105349e692817b1a85020e04183ad0a1a142c08681c706660a2c1478d271b7e37a468d8def1bfe4dba693c0830a1a043428581c706660a2c1478725285221cc05e852d0a5e0dac9a38d2719da374c109811115264d8e544861715194d1e295852f19f2386c1098111151604c44e14d2783c6336c6928d2704261c24a32436b8a5e0dac5348afd268e0da43e18aea86d714bc1b58a7f26c61f0c9f6436b86e20d941b58b210f862c42a3dc52f283e20d4a088aa0a8b30a2c19953638a5e29fc534836d14d535de296862e8a8701b456640838a5a12fc261852f010606440bd8081008e35dc9b18543240135de041818f290605141bb921a810714bc0418d7707260baca2c4d778106051429684bf0982130c29784b1076e0eec040921b1aee0c843728299033e011c2a1544f9936329c711c73b1951020e26084b10306061c04183bb0dca35de0a2850b24361b9c0e583210e4615442b0829925820a6a041c183030a020ca2794a30a860a62699ce231bbe078c6954543828a34cc0e543ad872e0eb4a4c94490a8534ce2b191f68a870eb4a4494a7293235dc2a1839728f651dc14d948d04e2067c0c394a90862086c1138d33291737140498cc49a670e9c6998d1319d2525c6a75489a9165222a54c50d0a1614bc1c986e70669529e1d694991aee0e5c0c994a728fa51eaa53c3ad29320e5ca2454a3897e130c2978047294605ac1c954a5828e051419b4d659aca354c0ec8dce9acb075c0f18d64a93f17ec2b643ada93e0c0c1cb852b0ede0eb28dcc13b2371528e25f84c32943059c023549f85d6150c1cb850d0a1614bc0869495050e0e4c199549da372526e3ba81bca92b1434285810d050e0ccc10d8336a91f0a1ca4754879b0a07746e2544385220432a16c145039a158c00e4d1783a2345a2a1c52f072e521c1c782eb0a850eb6a1683ab075a3662a16cd7b0766377a2a1c52f072e521c1c783910a56130c2588165292a35dca219499285a1db4a468193033e03dc2a18ced010a33122a1c52b0a5e0e9c9b28ce91a66353c689833b0a855266a4c83ad074e36eaa4ccda90762377aa4bc1d70a855126a24942ca92b14bc1cb94870722086c6bb54939b9e35ec0ef8d16a8fb130429584b128f952466ef8d6f03ae34aaa47c50d02195236260852b09621c74a3f54899b7e0e846d45487872e130426194891b7e2a04915d44b290e48aaa44d48929170e741d38daca9130e5c2959487075a37c4181876ea90f0baca254dff8b0616042be8dff0866387aa42c16505a150ee6f8943b1b31520e297821b02f651641c942bd857a0e4aa40cb590e922d9aa3fc6e30edd51f63b794490dc550ee26084c30a5e50eaa3dc50b0e4a51daa3cc2930e4151de295876ca8eb32ac3a48c9ca83350642958c5518c61d1462d5473898612c40795379a6f230caa38c37d077d37be6f787091bd105d62ae8175003935dea3883ab1aed51c66bd83af1b5151be01c80350489512e297944b28de511ca1fd43f157951bea25852f152e2f9ca36c36917a551ae2a2826ca8d3178c0df54678e8a2f22a32c52b0a5e2f0c54881271409516626084c305a60b44a2793fca8af31540958abaa87b185c5d854338c3a3232540c52f2866515ca1e8a809a5f2f3c5e587571789337666e8211040a338266eccdd041634baa00c4c109865002a2bd457286750cca2c54578a5e2a04551944586e23052540c52f173251143e18a80a8331bfc295946528ae50643aa8c9ea8af14ac3a99456a8cb1bfc39c873d2831518ea2d8bcaa8c32a4ca2fc61715115176296852f151a01ac5d6545b8e761ce45df4b6b8bba1822540cb6b150a0d5c5404b6b86ba0dbc5b554598a5e51645c6835d1505) (q (ReplayFast.packedGroup 6 0x26644c785bf1bc9332e33e8cf480df36fc3b1806f1bd1197e0618699260901be6df87630e6a197c037812b199537be2968d6099970f2c6a789ab135e267434e84d3017a0bf4982920101de19e44b183690de21cb445788570d8601646d6477da34243d431d91a285831a749cd406f85fa36fc3b1877d0e3a197c1e785630ace006c1e6855d0032043c1df8cb1017a0a7490080ef05420a0c160923106fa0664279807b0c5610c422a812b00de36b49de8f408efb36fc1de8ccb1b7e17f41e58d4f0ec61cd432f8d2702561df267fc62b08a91df608789ab133a134c02c804904960f3c2b183cd0aba00644c48dad04c61df403d862b19fd37b60c882a09b7f197c1e785630ace006c2b583cd0aba155400c810f1b7e49ec76080bd05fa043490080ef07861464693872305de10c40c88299050648c41be84f300f61764227812b277a36b48d24dbf9b7e37a6095812311a136fe32f853d0a7611bc091855d0ac618a4087801900fa15542ec88d911c236fc4668de58c2e01ac7a44de18a321c8a6dfc8db0b7e232a6ddc61b0c2e25126d6d3c1135136a61e583cd09e61062693c12b1351197e0dc876105fe1a441e383c30e4e1c84125834b0bfa1ba428c810d086202f432f93bf1351197e3b082ff0d221b7c2dd81b9079e158c2b3856b079a15742aa82ef1a4e197c3168da90e5d197e2b1856b0ace15742aa82ef079e0f3443c865f1b53185430b844d119a04c44c94d278ec21acc2b185670ad615742aa8d27135d01be031824500de24f26cec3270a3535be65883c49ad31bdc3914d6586120f1a6b0c3cf08f6355e0818d538dee146a6a7c4e9279d350e6a1875b0e9226f26a1c97d0e82260a177c7350ada343417787510eba1d144df89831a4f15b44de82ff0d221b7c3f48d27120a4e2466793c7078e34de0c9829a9a4f1a443908519024e043405e88e09a4b139c24c4d2389ea11ec1e686ab01a6132a68dc30b0f7d3446658833685df15b417789770e8e26ba177c56d1a2234344d58735135e1ce44d682ff0786006c93c828306fe0bbc27a8cfb99f62342688c56d1a1a26ac17f8d110e6a26bc39c89ad0d22345e14d8d1383261b7a688c56d1a1a26ac17f8735078d34363ab873f135d01be1e783cd00c601bc67fc455132533ee09188f88efb116c3ee877d0cc933e6267853499eb1484984848c892b12541ee4cef8e7a179a676c5cf25f133a62d385f10ad91c5612e8cdc8e1f1c3c27e871499bb180c3304cc789b24782642c5f527d1130e64284c30962221c6638cdd0a563386095812313d13376295852f138204c453b4cc781060eb45408cb7196232141df4cb7996e331c6a981dd1a19331e0e98d16996f35ec68881d71a9132c637383791d89321617d83ac98930a1c1994a81a9262a040ee81e31b192a0668881e11a450eb61d6850d090a14ac2978a81156a04c44e44a818256048c51648659a56377c0ee8d988f87521c68f436ba90a0e42041c08310ca08a410d87c3075a14b4260852b0962098c0718c8506d62a04624949128921dbc371819f0bae11d465b948b03ae347c0498cb0996f32dc0498d5c995f35bc0eb8dde9503374c6b481d71a490dae6578c850106098c43282290f860eb42958193198e1dbc1b58e291c261afc62c874518a50dae295808304c632140c98cc70ede32bc432821b0f860dac12583ad0a5a14342858c491502385c35e8e2b051a0cdca1d4cc7898212c437294490dc532be64283ad0106098c07188650452086c3e184c10a5612c46a78da91b72075c6248d131b76064ca24947e990b020c13188650a5e0baca4a838e90cb0dac04181ed10ca36b40c1818f033a066c69b8d1b1bca331c09d80210aee5272432c2d7075a32bc07187c306d6020c29684c10a5612c44328ded189237c4a24876f0dc6321430b8c450bae11d42358de0990b0b5c2588caf06d61f0c04183ad01c621946f68c491be25124260852b0ede1b8c2968c470a5631442eb847508c23782624c3ad0a5a142c295873528321c843488a810e821cfc6284a8198b2185c624486585ae36fc25f84c10962087c6ab81db03ae37a468d9417032210c4a3e8de50dca106c6638de1104237c241ac73f15a91f0e3e1852b0a5e219441a8cdb1059219626184b127e920d6295852f025620b23e1c36b01060eb43e1883504362a0467748358f860eb40718a8119c214b4626852b18ae2a042308ced19e6076c2188cf88f870eb4071836b010614342858227043a355c6df833503ae076c60a8d1b1bd20c5419f8d9d18c6063c0c9828d291a1c821b5c3ad195e0dac2958c570a5e04ac55e436b995e0dac1a58083075a143428587c3044a088c10c833519c235a443288348f8732bc1a583ad0a1a142c3e18c8528960ccca478cdd0a5e272429581311569337605e9472990b0d2c26084c305a6523c16a47c3995e0d2c04183ad098214ac2618369190a1f0c1698c0d05da049c50a4c8586de0d2c286850b28960cd410f821d17c20dbc2968bdf0c2e321266dc13113b132be1318082990b044467d436b8696020c286850b035e0cd41b54a818a5a14bc55e806b18992196296852f06d22acc30b8ab6906b14bc0888aa286d70d2c26084c304c648aa041c52d0a1a142c041886506960dac19a8a81106a5004a14817b0c5e51546428caf19da075c66d4caf8a5a) (ReplayFast.packedGroup 6 0x15943094713867e1c4a666c04119991c46376833f0e2154ae01a801ca68b134c9a25529817a0c04077805323ca512400e55278416070aa92c0210379548e1f591f8a8970424a255521896647e23e5c06b17610dae33e87ca85db0dac16741cf85da073aa8fc0ab26a9547601f807aaa3702ac925c521249554663b4927aaa2f12e428d540188de5004958551588de14e2a89c421038a17ea415c66310561112a36c46308d228da255ca3d08ba291a252c4a50955096e12d8cdc9b630b6c16f8a1099cf0dbca3643b59b6235d40478ce683174f040c583b493f701a44fd55118d2e1a2c2b65265a4ca08524fdc06b13f511c627584710a7d543e2df9282aa1b37546c981e11c3906de1e681b6aa170bac0b2870caa130bac906550782ca0bac0d1550583a23f82a81c6eb0dda3052a80c69f05b61b1aa7fc5850bb153f6a7e825504b62bd2a7ecbbf049a2d52984c2a10b1a4c22a7dc67d0e21004e00987c6a9f3049452a54f78aba159c358945a9bcb159c2b183cf1bc953d62ab855f0bb153ce2aa855d0bb14dde9bb85d88ee7068c3b981ac99ff15741e68563079e33fa417c4d3105d53c601a807aa9df02ac900450990761422a76c763078d53960819201050e5392a75c10105054f269e4829aa9d315442a986fca9b716fca6d54e78216146aa72c6f7066e0ccc65883b90e45538e0ee90029e97463c0888f4aa9c318b49a34f819f020da41b08bfa9f0330ac1b78bd49c8339047c054df896a12dc16854dd835a068c2d691d2a9b7095c44854d9a38a3982a6bc767078d535613183bea497134c92554d38f1e1eec0de4b2786ee38fc1388b26a9a31c248d8466f8cde1bf2a67c3e700ae1062220c06b088133d63758cf4a99b15442b0869aa93b1a7ca4e4e4181ce03ac72054cb81ce3e2aa64c17105a5531e867913d0c824502526c1231499531616282c3099533d667a92bca98712c428d54c1867e437a7c0cf8101ca3a82a5fc33f143952f61f3841aa97717bc0e454b9851e344419954b7a96e0da41b88b84a96f30ac1b28bc4a96b163434d54b3a12241ac0ee8fb4a9630fac22a54af80ee007299ac3d1090e4cd2a56c1b120d5209641281ac97db013c5f64825904a016aa55c10101ad5196a3290aaa95304aca53c131139d336e0958cdaa9470da491c54a1a2d242a40ed91a8938b04ac09889c4a93b1a74600549981424722a4ac13114bd524e3759288a92304ac55b548f8866105a764c0bd1d9152361df818505a5522e0a08298a90b02f424280ef02024eeaa41d4832909521e0d8831ea90b274c0988ad4a90704ac9ba4bdd82d606aa550c35506a22f7254aca9515422aba386c38323e90b3636182cd0e1951fe7e0932d20c9443e893907b062a443aa3dc0bd283d51ce6c58e0d0c823862785cabb024628ca779cf2f1de6075c785511ba8e6426488d8315229d51cea39908b062241baa39c31b06264442a32d07b0d7a42d2a2dc3cd08f6132aa2aca1502462a8aa25c277289103c625784bd01e1512606680a8a53712d494d544781a2011aa1dc3e7294144de0a3814305a1431e86c90e3090e3dca1d1c3a3074e0e841d790d687470e8c86383ab223d0e8e1d1839d21893e0e8a38f83090e44da935c3e7008d2a861a88aa08d9b04040a382830ace4792362c69d24d5153691b854c89471b1425186cc9997134c665542985420a64338828291d323a4475801c92032404481801ca83f016498c531b817a4c6a8e7c387239d47de8fb810ca833040ca08c0c302190ed619d825b0769503e1c18b30a80b04a44eb5401896614e29fec0db0712472206cc1291381028606c80a100392a861a6835315414f4e094813513a147c68f893d2a4471ce49114175828605d29e8c357288d33263528cc881ab035408c532d83a24cb2528c3f914a11eb639c87aca507138494153c18e864f0267cc51d19f112562c9849499df1bac67753818bea4f42303c4e12701052e1748606827304e40a5521b828a486a442c52711094fd606787f2a7d3138c24c53cf89de3a4a9e0c6f106a64d1a9dfc2f301a64f7a9b0c61727661cba9a3c69d0e594c8e4458465109e21f4332443f88b20f8421f52618d3a49840a9530985420a64338869aa5f3041c2978d52a5c3041c08c529587964b82915d22b0eaa1d344be522b92fe1d6c4dd51e18ec64ee28d1c7611e9f1a443934f4da14a43dc0e991629d834d844534e2b85fa0efa70bc5d91b5a46ba3bfc0bd0efd36fe12e90de99eb22b4164870c922b01bc1e585670aaa0b1c70b91a3058e01bc48a881f19e924568d18dbf103e24526dfc10f003201f471582c71b7e158c2ae899700d6249c30189bd0c52185c7a64915858e15542ae85d9021e00648d1807d1c5636fc7608f4f00d6261448a85bf0c0646ba7a7cf4f1e96180c2df8912a34736fc7a9c3cb079e4a527a4c4eb08e214e2760c3cb092e159c00d867d0246233c05e923305fa4804141829c9c57048c46c84ef0a7211bc09188d924f626e439a806f136a0b1c4d98e13133e19f426984770aaa159c34d85630aba0064294810f00fa2654314806b1ea618744a0881f13160f84991895304c605941be8246892f138c24b4e179be21a6a709c3cb1be3138c9704cf58aba158c314810f003201f42aa85d919e9379637e851a9b7f15542b1806f0c2533d64dd89b5137e))))) (q (q (q (ReplayFast.packedGroup 6 0x1caaae5c6172b964b9ab0dc17b077d58661bb8271065e0ba48fa8219077d585e1bd83c2ac2b0bfc764819f078d52e608187610dee35a4a5c87e8ac270b747305611a9320432b07c381077d4f5e9eb811eac1b1bb419f9486ac1744b487283b722a9582622b853cac0f4b1c2b6425584aa284a94fc0ab253d58162778538ac07033cb00c0bd0f7f0c143df55ffab7a21221c2c385255957e637b81032bf157f61c38332abf703fc33351e38e421b7c37085a925210156068805523c557e63338d68abef45dc7f081d9212157d634985850dbd57ce37587390e5557c60e58379039957be11595d7889218ba934d26910e95646219849cab1f08fc317549f88f611f42878511293d01c62bf8070a4a7563c6288c570e723152342c3fd07a501c6243807124a61a123add5910eb6575c3ab873f18ad48ae915945192ee26b43a789aaa57351440de4393a5720e4aaf6c6450cb619448d355eb839a09127c2c63b16d53d5e7ab802500523e127abcf57004e3f5aaf4c581004a06f2af3c5770379574e15395d28fa71f243e981bf82be00240df55e589d614fa9bfc38126fd578e18b9388abc343140458f2281b304bc06c53d3813e02b2516d3d3139204ac51655df9d6e10048af55dd87ca1062aedc01500fd5766320864d23755646ac895d90e8e1d7465155d999361d2465455d78eb631743a08c508eb71d0c3ac875b193d5646ac88c52abab06b40d2803902f1574e92387a52862152413655d18e9a1cdc3a58c9ea7af13d418580f701e600d49eb55cfa2061af488655cdab9a440c31f90fcab9b191c32091a4ab973b3422255c981fa03241b08112ab8f15c42cf84030c961712624c57523722bee1e988130f812bcea2c8c4903491f4657e87d115ed2bbe07f94108fa31f4457984d30e7e57144428afb0ec621ec29d84b715de16fc3f98aeb0de2333c8e48ae906960b7494555c581564e223e8c6b327721f4457d876909fe276cae2812314d11f469dc876301c604bc3e889daab8b4ee439f84e10d661bfc3758769103e2bbc2df9419199e2bac57482dd06c64a2aae1caf5025629a2ae0c5f70399569e23095a69a23040c68855bf8a5e03fc93955bd904618b422155bb89d202fcadcc2fd021a56de07981012a9d56d6226845107d601eaad9c4f50dc1481e01781f902bd141e07f811c87df00441f742b78d4a0ada281c5f70391140606791e28887111422184a725b906ee280872d115e22cc41d81bb0a06044a280c5070a02481c08955b188020f4a318c3210c6155deabb8c3b08d23142ad7c331033e4a12ad6c12f01c554be1cb8129025e29a44ed92ad241648cc1c653338bf2072a97fd333053933be3f8848495e3147c26c869d0e964af49448cf5115e192ca974a6fa38a33ba27fc4ff058e2be227fd3cf15f61ce4375852709de1a74ad68af3029e115c40f846f15de2bc42df861725ce0f8445792ff09fe29baad6d3cf15f613bc33e888509a602ac9df8ae92b5a29a49fa80cf15d603cc16b848eab5b1a7439c9219115e215c361881f0b7e2bbaad5c10326b5567603b9580a26f034c35582f9226d308e611836906a23132611cc0906ba308aac6d58d0eaa5672ad4c01700f550ee28f87510e252a8602b943a8d9b040c3664a9595422a52244c4cf0911035608280d494df1374537532787064c9a1fac4df07e94c0e2319302a76b11749da51fb832e47eaad3c46b08ce31a290fd21f0dc956962538732ab4310842fd52e589664b92a52c1030dee529425d84c10d521a9c28d8d6123a21084ad055a380d601a45d755a183821c92acfc333066e08cc1c95587ab0e299aacecc5f0e9232b2acdc6a90dc956660b481aaa6c31cc42539360ab2f2f1c30b8baeab2b135c51c55938dd61cbaac8cc610e8a3162ac7d58f18c61d4462e558f8e8a1cec62d558d98c21cec62f558b87d2113aac4d58714c21d4453355878e8a561639d8a5eab0729943a28a5c9c47560c3a88e22ab07329c3a28cacab03107ca58557f9afe146aab5c3012ad5551e2df9546aaf754fc345957aaafb11ac5db557b8ada1a5ca9f527388f649caabcc3ed25ed4cce9998298aaef119c2358c3c8cbb16fc32e5575a2ea423c0ea90e282a7147c0a9557382e21c32a45c147291555c620f8450a39b13cc8e648178f36205a244c51d091155be23f847d0505545e20f951708a91c4e37686030e2555b61a0860322ed511e0b39446aad701648f4524f8a5a493aab4d12d228a076c840555d804e204c1e9523d8dee1a6491e84b12ab9559e0b481a4aacb10c4215844caac7131402355618b8a0f4caafc81310c155760818479018609bc24e555b91260b4aa55c0b9295520660278818aab309743325557809e0012aaac67d0d85554e20f846d26250bc61be82f116510c662b691eb0631554612781b104290c7e18f88acaa9f034400e554d87d2132a94ec4b525390c7e3fd831ea3bf53d48ef554b82065292aa4c0210afa06f2aa3c049080955160b58046aa8712cc227554190161f22945c69d251554fe356953da3a21c92a70c88d09fa5382a25c0b728952a861ae8aa0aa7705ac9355539828e051419755378d321c92a9ac7f505c120ae30d882a859b1bac34e82cc86cb0d945cc55338ab2184a60bcc1708ca11646104c17982e117c60d5531915e54be42b86c283fb4af40fe924aaa5b) (ReplayFast.packedGroup 6 0x4a861f092a0a5bb4afc26552d78d4a1fb441d82b707be055c2dc4c0189ea3002969c0c90d4a0dbc98c52c387c2117422252a18c3a4b0a27ed5ff19f11286230861d25ae1cc427e84a098030c3407b44598e82136422c850527c6208c4148849116214d427e93468a0b136434e850509f64a225ffc0bf27112ff6206852f003253dc9fe807e97eb19f434e92a097e735d46b882a71a612faea398beb17df18ec3268e1097d735e43848d9297c31bcc3564bd78d32030c24e84330e4d10fe9ec861d1092208c31692dd087d2dd619592d29537175cad84a0f8ec614f24a8c6910e4e1c84afa932b0dbd12962528be112a2283c05e938902522a6a585c4ed0ed1254e95f930708192546252812f17c112960508a9b094a048c50740a1894a283c050813117e9028607f84a5141e25444a982c717fa3004a4e852917ae1bc440f8b0b17d64e24b08834b070202840278b75081a093c0d8806317e622c4ad98bef0e652fce40f8beb0f26498c04c821508ba2fbe30a940117dd14a607f837b2c2112964a889532b76471c54d84a517fe4f3cb0544a5ac2a2fcc8e38a9b2c462ff433e84d32c4a2fd4b02881f08de2fac5f783e100d602f4a4e8c010a5248045eb94a306d222bc0dd8857018a129416b93deac4b471c0958a9aac47471c54d82c72c1558568e38a9b0e6a49ecb05c12b17e956de82d83bb212156ce1b3861d0de21ccaad8c4f1083556be0a381430595553e2ba95b08a9315240b041bf8b42179410281be90eb491c91692090a8e21d2a99c15f27f2170a719ce331e8154be3a1869d0e6138ce71984011e7d39c684e84011ce1545e2008feca9a345ec848820520795236296951682fb148433e817c9a230bfc68847bf8602221a05bc0cd016e1efa99dc0d125f91b1623186c4a4231d848d186df078e17f499d4b31869629dc9088a6b166229b4a4680e305d252e63b183c2a91b0d4c53f5211a4220d5c53f52118696038c3b18a7f07860d8c9088a6ca8cf0d541a88bd8a693005c03f4339828e051419c532d8d3e547a415c06d10554c669da8112a463021474451b7817a4c628a3c54f2a652be6a6692c895ef0334aa74af58c3218745a247d195ea13fe27f89db15ee2be4097812301c61f445344af7aa5e0b1c07144ff95ee2bf4a9784ff01c513e68a384f922c218d48b15147a2ca45b43259172a28b45149a6932d20b545167db8fdd03aa3ea2251c0d305fa48c476484b52919000e0018b8506f62a2c2518bc107760edc09189ff1a2313d405e961525361b9202ad4b92401000e0018b7306fe2a2c2518bc1077656bc02a400389462f040018d11178a1bc435280030cf20d2c57a8bbf067e180c39c93490e1d34463488bc28a035804066828289472f14a33869d094627fc2708501000619e41dd834b0d8e223431692bd268e2f0c37486f10e462e146888fd3851e48023f7d5c501d9128e8a384a3177e16fca3d8b9e8947128c5b9869f019214040018679076e0d2c49e893b1fa62ed426986c9111a1fbc15a8267227f02f4764819105313f4e27480bf073756dc1cd44a3978a000c33c850106ee2e14a3384a3238a528a280c50113fe0b747e94501a27e0edc8a28a8b177e16fc5cf80590a01451689f9145177d221e2798886a28b16fcad98b9ea27f000c33c8bbf227e45144ff513f89c20b745b9837f06ee2a2c5e2913f1709451e8e38a8aa28b0edc49e893b290937b634e8deca27f1a7439f8dedaa62528a339d4d1236d000e1dd83b70ce61b7c5e0800315ea37b48a28191177e44fc2df9147173d56ce091947b13fd451e218948e9bdb0eec1db86730dbe2f046f68fd0a28b1c9c5e195b3225a451c3849144ab671c9c5e187371789507e1bd837f050519ce0c98003876e0a6c3398003283e2bd27e9cb7306fe588a001c67307760edc00186df17823f467e886bf0d7645ba7e8d17d0d7a45c2001c673076e0a841dd8003033e3adc07580bd13fd000e1db829b00060eec49e893b177e3f445e18bc50e7e56cc5e04d138e722f0a339c673076e0eec125834b2c160a6c0018fd31a262f027e9d12b2c4a4494b148bbf17863f4639c8bc48ce70edc14d800307763f4457a8bbf1fa61c14b128bc32c4e58ac3398bc0ac570eecb14c93d127656cab12c5bb0d721b7c5e04fd39fa6075c0f190812c4a4512b13cfcb03ae078c83c962522792c0658083d29fa30edc14d8fd115ea075c0f1907f2286589619094baa83f000c1dd83b71bda2f0436f893d1276507c5e195b38e421bd4676541f87760edc6f68bc1067e2e141bd8a8b111201526f6c3b7283e2dcc16e89ff017a37b4764541f87760dfc1bb8a8b170a589428c848500ab048c4ff400387762bd402a8002a27f19cc89f40558ce219d413c96251709000e00180551782092c1dd834b2c16344e5df86738e7e2f1202ac27516e6000c5e086710ab60eec1db82dd13fe2efc3398055173e16fc8b786bb22e1015602a941f00b205e414581a88ce72f0416e89ff033e3b22001c6710ce619d42b083bb076e1b8436f95b309e227fc5cf8279170a344c0cf8af503922efc234804f000658947238e6b03b210c47585625867e1c845e14d1387760edc689562382462a2ab10c78d077a1c9a978c3e108ba01ac97843d5803e15cc200848707aa557c2e3561f83f61882b0ec0cf25c14b5e30e806d25ae)) (q (ReplayFast.packedGroup 6 0x2c3474984b70a7a115c2218b110a6247241a583810fa2536c25249ef88860fc449481b9070a1ad44f793cf01c604a453d8a6b14fe344426e82db06ae4a2c378920b14d927be494838513dd2c7e13194ec93df0364071876310f61334257853d0372110c29589ef13da27044ee96470d3e11bcafc89e513be01ac95349ef8a7a21ec26693b90886013c0918a7b14ea29ac34f80c708ee115c1f88d11095a11bc539438592520e1458f89ef01c52c7e9199630961f06dc20d49efa79e333c4f8812314fd0e1649489ef0709284e1f0845b0c2e4ecc9f049efa4661ad450989ef01c61d8c163887b06fa14f422189ed078a13341e1846f13d616fc12582d70d8a27924f7d23313de043c06c4a1393de0494071876305e127be9fe9233281e29b437881b914f6270422184df07e214c435a8d1116624a2c16b82df01c61d8c1be83c28f23109c28d44718d162f821c2c9290f2211c429887d10d6a284c9e780d32c0a06e4071845708860d6c0948a7b070a103458e806308de1bc44f74a13837227b2238c5310fa211c40718763279e333c4e084430a7a0dc422b94db13d511c629887d1246627ac12a844284a749ec29887d1072e1ad412989eb04ca1864885862f04aa11c44f1425588d209523c8c12f12522c7c29887d101c61d8c17483c70786110c0dc853d04960d2c22b963f14261e4253ec69d05be5364a9749efa5422d1a12ac35b04a924ae28b8434925324a4587892b14fa2ce44f78b1f999e56b2495cb39024627ba494cb3913de24a40918a7c92532ce44f780c7125624a435a8b3d16b22ccc2218b6309ba0b74097804f01c603fc2948b67163e043494380ab259d2cf659c813113dd2ce659c91c714f92ce659c812b16b12cee179931096732ce4599951896732d9c5af84ef0a7211bc5a48617088624ac494920b0f4648cc58f962114fa2c3c07e80c925e12cd6067931a96670b1c071812914fa04bcb0189ee962b18b4411861708c64d82221c44328f62d12489c12914fd244606791ce888733bc59d891112262d1435a9605167e115c92a80e3279e1e8c59e8a71167211bcadd8b33166a110c035888501564efc9008b032b922c5292acb450252471c5384cef858e038c6779603168933be0948a70968b207c5a289e296ab19a49244b45968a56b25a5c22b0452141a3bac77527d52d1640f8b44964f0ba45934b4593c60b1c59d891112261ad40918a71199e14a459f8b03162a4a1c457885723962bbc33c8b350cfa2cf43b18af58e4e1cce218853c8d6b2d5435a87330e6a14ecb2146b596aa1cd435a853d15ea11bc5a54af58e661cfc35a8b550e6a14f42378b448f23048c53c46b595ea1ad43c84af596aa1cd4b0446b582462d5439a93b9009e0f84292873309ba1acc57a8827251a101435a85bf19de5904b1d847701c620ec66780c7094933be1f887330d66344257ac3e10e662bd453f873f14f12bd639a8b5510f612dc39986b30a6247242068063088a2bd43e8838119dd2bd621b8af50c362d82677d63d01c51e46399879113e21cfc4f5479196aa1cd493d473396aa1cd493d8cef13da04bc67789ed16aa1cd40718b5d24aa14ec22b8b3b009e4cbc6778b650e6a2d5439c8b6310f612dc3f98b1d0de214c4b198ccf23921034a768b0d06960e04031824b0d4a1f4430c80990e6618b43c8532f99de4cba969c06b25a54cbe53d8b6516ba1ce45b18b550e8e038c9e7812313d94c9609480e2a54f4ed4ae4525596aa1cd429e4d1194f229ec2df8a7099df4a9c5aa43efa4aa0fba1d8c3b12189338610e81c696ab33845aa8d112c6633bc34896392c965212677cce10e6a33bc5aa4d11923a246c5aa963329093386997873516aa520468880e281a3034407b4b5599c22d5409889f10e7627ba5aacce116b62d6439c8b5499c34c9467080e316b61d1c5aa532599c2038c3a4963699c33384b198735078e0a8c99286910dbe218c69b87e92caf4f1c0c982a099c33384b2b965b82622772670d65719c25954b1987352cb30dfc1e1565799c22c246678a76acab04c44e05653824e27aaaa7c0232a9d59460918a76ac9f02f4a45564da03e3c44101905aa037401c80f8315203558865878363163d0a261449620ac9724bc3a08926ac9348049c48394ac7358e4492564793ba03244e056458246279ab21cb3f0e7e2ce2b20cb530e7e2d3ab1fc12314f558f6b1d87590e8e2d92b1dcb5d0e862d82997d32f2c762d6c39b8b58ac771d343a08b66a65f2d5c9978b62ac73246c3a0892ca64b4c945b28b570e8a2d72992d6390eae4c92b1ccb550e822d82a40d4810eaa1cf45ad5633860658ca009c013282558de09989f0ac670bec07183012c6658d609789ecac67038c3a19631825e27c2b17c1152c5b56d4040562b972a2efc3a48bcaac53167c01782032a65589e074801f00a158962ce85c510be491c10291b8a7f3167c2e293f92411588e18782828f17491c433878b2862171c16e8050989310040118c488b83219c2e055d3813e574a40bd25f004e121c40b53fb8b3e00bc9fd561585460a0ab08c81b0f160142b05c52b0edd57fe2cf9532a70f171c9c38050ab63063c36f5487aabe172240bc81701654f8e1f8805aa7b30ceca43532b84465472221c7af116a1eac414806b0c2e110a974c4f125d14c6627886ab05ee2c924f0c9e10271) (q (ReplayFast.packedGroup 6 0x24d609588f48e271c4c4b082c713264fd4499c13111991c4e37f847b061e1c4c47a852f01fe3792389c2c70e251fbe03788f48f7f1aac29780db28b51c4e09589928c4b144428584ca8c4705941324547989a186c5cc44ad8c46151c312448f891e563465144a986a230c2247d42f18c61d3462b40c1a4821f8a001c37f0702099c060800316ee580c59f4003870203041338003179e580c59e400386960e0400180c115de099c39d930111661f8425684a92c062f1c2478bb8895b04c406044a9940227f4247c46b19f1030600180c10702123c2908b32891f0d2c001838101822f145df873906fe2dcc35292bb115a0b241bd87131709099e06080030d661bfc13391c71671099e13380c1000657441bd837f07020d2c26c851f091e2da45c6846b0d4a524a247c0030a3e136413380c12ba20e04376848f08d614d442582c928762bf2247c51f09b20e041a5869d15e24a2433e8aef2af9099e060838104cd000e57780c10702000c133cbbf0262471c500400381820e040018bc50262471c503400386f60dfc1c0834b04ce000c3a284a917162de42478bba89531d141bd837f070211ac2548b71095a2dda254c74509524a1c5c18b89095b33e417f8691109e21f490844a9916222cc43e87e119f22ee417f86912421123e37886a5099e4da2001c26701820e040018bc317820ade3b08d6484cf03041bd837f07020d2c39f869d095a12a40988b73170a000c94380c705ba1bc4457848f25161e843f686790b760adc15a815704ce0bec0d5929f053912a61c080c106f612a45a244ad89b2134c5da44a9870212a48e389fc89530d2c39f923911661f840608381095233e48e389fe895311ac23489ff173e033c3df40c1895a12a4060837f07020d2c40f8ba116da2e9c49989350d4a149c39f9239115e215c3f687ef174a4f3c749876313f212d426684e30a7a031c16e928323962e7423782b50b7619e423b862f04ce4b5c39082fb27864a423f7c34b018212a41c0881f174e12b45d0873f247222b416485310fde2e045ce47ef869603042548381103e2e9c2568ba10e7e48e4458887d0a62053c22b846f1736185c38a87d0895b12a41c0881f058e2e8a254c3810fde12a41638bce89530e043f78945128612a43d18a0689530dfc1c087ef16f61a7c5e585bf08d224dc2688477018e013c16e84ad176611bc29e85390e6a12cc94191f90952045476747ef926e134423b837f0702149c3f787351282129435282c7178e1cdc5e493cf140214f4063804f05ba115c2378bad095a1ae4ae283f492831fbc1c087390e7e2d9c1c0837f0fde1ce439f89410d4a1cd406086f10a4e24dc2688477069606e49e78a030a7a031c2379597093e2eba4a0cb7903722dda3f7c93701820dfc1c0834b0fde12944a08b7913de0b1c5bb49efa57a1a748e28b5e928311a426883f103724f3c3b18b7713e614f491c85bf009e22bc42b928d0fba11bc4f747ef926e13440608381250e22bc3d08b3112822f240dc93cf178e2804063804f05ba1fba4a0c3811662250449f80c1250e22bc42b8937058e2f1c33e91cb0f462802598c0c1250e22bc42b86a516c6584c59883810a6222b416480c1126e2e0629087138e261f42598c0c10de20e045b381b90ec62cc45b7c46f0a792d8e0609287116221f4457928d10ae1a9449b84d107022d8c5b785bf1cc21b0c16b867917024f3c2779281009211a43ee951517612e062df8a050ec61c9c23485fd2ab213fa5b7cb6f140606e45024b6fa79e2d9e1638bcc96c7030494388af10ae1a9449b8b5f0702471c1638a0296bf13442df955492734c0c3ee493795de03041bf8381176e2dc449c8937177a2d8c5af87a313f92d8e39c873f177606e45dc4b5f8d4a4a1c45788572c260b1c5dc40c186f60dfc1c0834b16d22e345c386a516be1cd41dc87630eca2e2c5c492bb115e215c40f8b7f0b7e137494186c313ea19f406780c117052d7e1bd837f07022da45c68b8706964ee45c1887b08ee1a9425784cd09de13b427589f517122dfc063804f0e7e0b742df8469095a4a2c5c086e901fe493a5acce811693022c7174b45970a0e041bd9389017a2d12060c0c124992ce61bf838106962dcc5e28bc113fe2ce45e14b45826227d259fc13113e52cf60988a069673138416e873717ea2cce5778bb496630e04317837f16ee2f345d795971d261d8c71384cd09d620e41f08ba293df2dbca878b9a90bb1d043ab8bca8d8b0bf4b2744fd8e6e2fd21c2c13b0b422172144c2891efe03ac71e428981ce039474b425f820e1bdc1bd811d07860ccc19a82892739095622f861709f9094e2df928a80e724a44f7838500e6471c3b180e3037204bc59984430d6a27b44f889eb09ba0d5c12f85bf04aa1b1494584ff13ca1bc403c92a313bd01ce49489ef070a06e403980e3166214f423784571d26133425b84b5096612bc221880f0a5614c435a80ff081a4724031834b070210c403f87d10c5e4d243c88727003200fc37486f50cf2483ca8894ed0b72092c2dd82530d862d745a383e11055094e35a888d112a18b43c9872d0132013c4f84073901e06e4039812f13da04bc12989f096670b6416d89ec80e7203c43d84b7025e22ec45c80ff081a01cc8fb4b318d4a1a7c5b2438593de0e1459880e3025e471c4ee4b3193de0e1449487630372) (ReplayFast.packedGroup 6 0xc2c09385630ace15742aa8629122a04ac03789a9135e26744d6869b0ece343430b867d237d233623d8de48fbb423483381dd1f651286843906103ba3eb208bc445061e11ec00c81170a56128407f872d9bca14163968e9289430c2c08b8e13024e158c2b3855d0aaa23f447b84a112061a6c33e881f11e653cc2df8629120a185c8d944a191fa0c2c2228117024e00649e78763116e14ec47994f30b7e0beca76807d00b6098c0278e3500da239a08bc1170a0a128445b4505824e045c47c88fd08be1d5c26c830b079600646a788f719f201f4426928d28f623cca7984750b7e1f740428f408943045c133c13111f1045e459844505f6333c185852f119a53dc187801b0ace0a0c00c8267022e535403f4267999e049c283834b04ce24dc23085050e82128249bc94f128226ba282c13111c1128634e85050941233622280190e5b12dc39648b3910e111618588b3088a265c094812f13de23e446888cd09e624da4f7c81f088924e697a80ec926f14bc49b4445861622cc22294f3026a36b42b3856b0aaa158c2ae89a905de049c4d786290ede185c8da4937819e53da222c8b3088a24dc18589ef025e236a49bc9370616049c3ac89ef13fa4f0430b88af11624a34414887d025e24e446549fd825e238249bc30b025e27bc46c44459166111409488fc888b22cc185812713fa26344de88ff07c2116c3a389370c2e22c4414806b088927f645981270eb227f447989052782185c45788b1251a20a443e893893fb04a445949f3824623fa4f7c4ef1337033c5fe4999a12243940ea9176932f04d44594995818612724c8c34f27b125ce09788d092c34fa414b8496928704c44bb48b3824e25ec231830b12fa0f2c4c186f10e7e185c9f088b30fc225844bb8cf9128525864bd8127061625f44c1873f0c2e1bc49f088af251a22c4414887d1272207c4b7493988c613742df83e11271250e4ba8d4f13251ebe278830916491a3e11e807e86170c2c3d785630ace15ac2ae855512861a3c17789908d1f26544b982ff024e250c230830b0796265c46f868f23461a443b088cf0bfa1b7c46c88bb12c216ec427887d2ab1265e0988942932b1ebc18589431bd2159c18785630dfe1bf4adf8131116d25ce4a189730616264e09888c6932304c446c40a1999e02824a1c9730f5e0c2c4a18977132226b48d18761024e158c2b3856b0aba155431489a905de118c30b8431235526462b3830f0ac61bfc37e95bf1321250609385630aba0064001838100da1874319807f02f225024c8c30b0f5e33ea4a1c8e1026226ba4a0cf211e4e0a9c77e4887819e2502185c943110e264405e830b061e006c2b382a3050603bc0cc82989323250c185830f0036159c44382a3050613d42b1855d003218a4b0084c9019e1b8c03e8ec9017a0a6489f841d072a158c0bf95ea928300644a04943910e1ebc4b981270796158c2b3856b0aba15544bb846113061bc435283631a9e25d4267851d25120bbc4bd48b5825625da443c4f50f5e25cc443897712921efc09588f0910f13d43d7830f024e158c2ae8019116a221c69187bf06fa01f40e48633132211d44a184612779264602c85d71b51250e7038cf31aba36ec105945c910f0c2c09385630036157400c894f08c2129409588e9019e0e040018629110e01fc6dd8942916b1ebc251894f0036006409592ad11d11ebe4b98127116a0b1c18789910f5e06e44bf47af8dda14ac691894900d657244bd84630f5e260a45ac973116a0b1c1878991930a23c245ac973058e048c46347af8f5e22d43d588290c2e0da4ad2844492e726440948972932304d4097830f2c0623444c2c52f08f603fc0dc8de492e704d447c81b9026a23e409788b7003600642958d2311d20d341878901067a23f41cb81270ac615744828629071e185c8a8493786a624da4b0ccf908be23624a5c69106061b7a4a2c0c726424a1a4a1c475259524de37886170e5d24d61e583cf086923d6295810324e5233600c80db27fa01fc20645238dee148a093c12712e623d409788cc9267040c1c748f5824e25cc499812911e924ce499899309de14ac067945b126a252c3558bfc926b24cc4c984ef019e14ac151960329ed24ce093813512e51fbe27484988a4714bc0839272824f049c29189990dee56fc3f747138a563582291c1272832049c0818ecf0e26265c4c88523132624cc66345238dfe049c38989970796159c2aa9201133602ac9608497132222144ca41278a4626643898997126a252c34f801b0ace0a0c49b88cd05ba251409388f515de2644a8f8942824f1c4c00d8567126a0a0c2918937119a24540938992928b148c4cc8713132e1cdc4cd49438a461c4c2b3893500360a0c17d92fe926f0f2c2b382fd1a9e02f497f45238a46264c3b1801910f612dc3f7872d926e4722291c713132e24d44a5869f12c2148c26c806f11ea266c37883630e821cb445688af1166172c42b87a10fc2250c4c884770a3a33e422b9389015602f4246848b119a0b740639283107616ec1fb93351309250e0378aef11e924d64a189351325250e667891511e924d6667893492834ab449bc40d070201fa499c46b13291c4e2b3801b05fe0b1c4c9871313321d843489279126e0a0c14e80bd126524de38989990ec21a44390850b058e333c6918de911e91c4e16389930e26)))) (q (q (ReplayFast.packedGroup 6 0x1cac45fcecd258522ce9e68cf8910f1aa42d693ee82e705cc169483981d20142413c58316011efe1c6800307291cb62be91c08e27081410790728dd318e425246339d4e3a8431b8ea28a4714bc28d84bd023514162be93ea893b12f428d444581ce0b82185cad115b219f456b41518ac60ddc138832f2a16072a099c1330e9a1d044df4133926e26b2093ca071359045e8d291a90c6a46aa037c06f0266049c6f4920b022d049e48a813280df01bc099810f06161acc09385670aaa0064459844512fe25dc709869b12ea260c33e873700fa01ac3b48f5480df04cc0948151026601bc45a41518e26045e099830b02a2045c359845980de24543b34117822e2574222c12902650546099811702a204ac4b141518266045c93d8123118504ce1858151022e1164461849d12ba0b7c22295bf0dd2138409383cb079a25ac3a18133096e031406d894726a2259c1ab85e70156185c94588af14fa16ec3d0893912bd04ce08b8459093a2574185896b0e861a74222813312c6054446182df2b7e1ba48e4834b268e22bc42b89671cc2207c4af449d888a045c099845912c603fc297847b00321cb222cc15102661114297830b08b223446b089ad093a333c3f9894f096e1a7c16e9295133a4804055893726a9127622c8133088a14bc6b089ad0616054446884e10d6625dca2882df0a0a253c34f8523093a26743199344893b14bc6b089ad0796127433c95010c6729bc4d7452391a2253c34f897705be1acca2889ad01564d54061899c8a0b0ae42224459888a0ae42228107117e054418586b3024e116425b887b11ea4a5429c87350dd2115c3b4938b2402018c055850511be255c4df89b51346138430b847710720f8440f898e8a0b1414319852311c22214467463392b222144a6452389c21a7c16e9355134a185cae593ad07c2207c22f4505a93a12944cb899f11b20b74290882e88b3111400c91cf00fe4b820a8c4450a5e0c2c35980cf08b20544277850482a3111422c93f5019e04cc297830b0d660f3c23d8977135e1d0c15c8151129e53dc1a582db099a13a44ce8bf5137911662228133022e258c2ae830b0d66033c29784ef28b6159c35880ff019e006408d8119071201fa21fc827115e284a099c4450266221c08b88db06f64e5400c807f04bf098ca0e4133888a045c12f895d0266045c222825f0616049c06792ad081a0d2c031843f12be11644b5443f888a13cc18586b31335097e12f830b024e18cc09a89830d3a148c4bf851f252a12dc272896f087e473c4984633826a0c2c3df85670d661554291869b0a621dac12f897512fe19f43198931070e4ab44c947bf826a260a319c1270ac615740f6861d0c6646fa398c61d06b61cc222fc941130d097e18586b31a860c2c3a0811712d60c2c3a0874d0e6a097c4df44458f7e049c22288f911fa117c2b1830b1a1a136408b88ed0aba241431486171c523584481851f0d064b9a3dfc127088a0c2c3df88fd1a1a23e422f83cb1a9e23dc67c88490c5a208c4828a1328f623ca3dfc11711da049c22288fd06161acc4b489050ede1d9c30b931d1ac222dc00d801911d20b74a728db8888b14ac08b88ed0616384c6b088f72402240c0558905110a23f2185c4450f7e0b1c488830b022e23b43df852b024e158c2ae8629120a358448188fd11e2185c4a4834111c925262958d61120623f42b1855511ca184c3019172922304a44a489111305252609487bf088a049c48889490e6a1d7c4bf897b0c2e01ac231922310f2280a4a4c44510a21efa488c445058e1efa45fc52b079e11ec6a947bf91660c2c47c811712c6482c6f4430b9166045c3df8963117e0c2c46848bf825e24423dfc911088a045c3df896b061627f23dfc985037213b43df81270616252445f812f11bd22fe3a3861708c604bc45f8357162a22ec43c825a929304bc46c4911888a27cc16384ed0f7e045c093895d129225ec23181b912fe23d443d86e90e6a260c4888617116221f4501c71501c527ce45989771166045c4b189af024e27cc30b89a893e70dec083811d00c626bc48e89a9079e158c2b3847b0ad615742aa846305de56f443c8715137b4be44d641338266230a4b4c5630aba18a24aac4f1083122ce4598127079e11ec230812b026204d44aa88b7118e4be41bd88df11c222ec9ca873b00c6236430b922310f21c524aad20b1165244630b86a50e5522ce08b813512ba22cc46dc131118522ce08b8887025623b20f8c30d03e1141615c94f6888b045c4b488b313e60de428288f5137a14ac6b085670aaa384c34d844502062c9c4aa88db1342135423b86e9024e0064488807d239212dc43d87351366185c41c83e1103e26324f9c8b3022e25a4081844511b6006403f8911a71627ca459c44511b604bc4be4505888a236c09889aa888b111447f8b25088a23fc094891512f9111608b896906170064b0e891100fd045e08b830b088a26ac50188b2888b0c2c08b844515e2280c47f80190a09280e5018af1822e0c2c57889ab166222ce47f88b30262236a598c11706162bc4592c12b13552bf639d89bc95e30c2c08b8445061e158c2b386fd2b7e245447f4a078cfa26724f7c6f106c64a2249bc737135d045e4f78117126e37a2501c06f088927be08b89150889265e4cf867d1369250633e898e926f0f2c6a78117088a) (ReplayFast.packedGroup 6 0x342c13582911a9a0a5c6b584bb095e15042a4cd5f0dc61af40058d0b04d60a446a685110a260a2c19b8d4b097612f405e8a2101d632d40bf8d2d05a20a9c5ec45418016342c13582971ad635443848d63086635642bf83c90b221bfc1458d4b0cd204fc1488d4d0282060408d8d2d1ace184c49085a10bb61532247cd5f1a5a35340058d0b097612f42578297051635ac3718d4b05a21af41538b0c87ab12f425780f6873312e4257848f08310e4e1c98cb50016342c1cc82971a06007c0bd818f032634b46a68d5f005a167c1ea8d59080220e43c3924702c20a9c1468d4a87ab00b40058d0b052e340c00f8479240a0fc4146883912de352a1ccc3930016342c23c84b9095e35ac1cc817b031e064c6968d4d1abe15cc35e83d5240a123e217841a87ab357c2cf8cb5005a002c6858d590802171c42f924702c20a9c1458d4a8733002c6858399031e35321ccc393196a340c00f800b1a1611e4074817b032634b46af802d0b3e15cc35e83d51ab248141f893868727002c0c88d0a868b167c90342cf8aee167c2e2426b8a2604320b2c1fb2881046e2d382ce8017002c6a6811b030634b40ce8d5f068a32d40b28581004206f43d99247237207b41358264868b046c005819b1a990d0e247895f2b1a314a188c4af10f50b96218853e84d7059433c811b001635342898511095e0edc1de8d55066a35b4390887b1aa21c1423e847f05d20bfc1418d4b06224de20b2cd6b00163534289920e8237351c6a881dd0016353417d83ab01c5002e0058d2d023609ac0b242cf88fa11ec2c28b2a84d7351c0a182cf19be024413542cf810e063465a41658236351c0058d2d028605941a18cb482cb046c16b8149009206b208dc00b1a5a050c23e847b0236359c2d98185196a0084167839702ca17a42b6856f0b0a16340de8d5f1ad61ee435e87f901d60b9a0b2c00b1a5a061c0058d2d030a32d401082cf1aa2261c42187b924a2200c3fc8d63072e059423e847f1abe0e4c6ac82e51ad61af4384944d068a352a172c479095e10bc172930e8727002c696811b1ace061465a80211aa2261c42187bb0f1e358c3428d5b0d1e0e4a0b2c11b1ace0594317411b82360b3e0b2826482370b3c08d810f001634b41dd8d5502224cac66f42cf80160b3c696411b801634b416b84bb095e046c0c38d5f073235b437286bf0c7a32a21ccc11b001634b40b2818504ca32d416b85130a22143c25e84af077603dc29180eb13b1046e08d81651aa2002c69682d7097a12bc1d38185196a03dc07589f70c3228ba08dc00b1a5a046c6aa83bb059f35b40c38d5f0aee1afc2ce863d0b8621840c287b52a4a32d208dc61502ca144c28884bd06960cd408d82cf06ce4d8c0058d2d0a1e12e49958454859f2a0c30c8aa882cb098c6a8800b1a5a08842898511066a11f423f82cf02ca0a0a167cd5507320b5c25d84bd1a960b3c18882a517a50e4e0428cde8693024465a43439336022c66f414d8802100c6ac842f1ab5002e2a0814d0f72200c23e847f06920a8c1538d4b028e0a0c1878d510016266c65a83a70126356c1a18431130d002e4ce814d0a9235640148cdf2572359c0058349054635443dc87f905ae144c25d84bd095e04641d3808b1a8e067c6af83931ada21ec37286bf292d0e4e11483bb0725267666f808519690d266a8814d0a92356401487b90ff21ecc92382d7074e269417182e11a061acc06f80eb196a27cc6a381dd069226744de8d5e933b1bfc0a4847d13fa35ac14d8709028e358c4cd8585133a337a4fec587258127ce4de819f1abd26f63dd878f0f66491c957802b00b60fc41e949a5874e11124cec47d08f600bc95c81611ace166c59547a58e1224a22a4c7bd108e1eec3c48479085e356c2a48d5f27ba4f6c65a83f1004200b407580508a9311e42198d630b3e192c2e285c307e21af49878d6a829b15040a6400b801615062c1857d1ab210cc6b1400b80161f043da814d837a05340148d590866261c6a8400b9aaa0aa423c800b0f4a1ecc2a492af02c2357c2a081bd005200846ac93dd1969152623c8001005a06f4af38cb50b06357c9ee8d588017002c6a8426b933632d2005cd55055212ec16b84bd02ae0b4c289851108fa11fc19a82831a960c44134826b001615224cdc47b08fe54aa4c9c9871a42076c685498783c6075c6b149859a0e03a466149839a0a03a465c497f895e530a4bac5a128421886aa0862092df574c3c3444b889a58bc225496b8a9e1544315448f8d66123a4b4c01900f5123e247895f0e821cdc62a475392ce32a43a98cac92cf1cf43a38ca6889714b425c844b0a35257e24787490e861cf46504959865236724abc76f0eda1b4c392493d87f6209a498c9312202192488249318c6e18f487f47cb80d21f2a341c51f09b21a0c4a048bd80de22f41e683cf0ac61574315846f0899239e2008eca917b24f44988131025622f44738003255924c649e813512610d1617183450546588a347c449007e1a3a038c02700e122261828888904f00a4413494d80a6511a342c57b0d09252632b95d891d3160c47449478bd21f8a4a0c73725a918c611a863092070374481493999fe01ba49bcf5300dd206626e8818922b56bc91d425b8ea6096a255d46d0955244639b8cf482a71cec0a9490380ae54ea47ac35d19cd23a601483d691b7)) (q (ReplayFast.packedGroup 6 0x2c7e17d8b1e9a9706fc81e44a99a9a352c2548c5c9a9b2adc57083531551352e1ae8369181d351e87280911d6d350e2a985610c2534b62fb86fc9a1b12944558b949a17302c608867d1825340e8ed87252b822d8a67fc421242657c45cf4bab8c2e2eaa0b9c6af02e533ee1b6930099eb10c46f04cef80d23cd25c8c20120b520ae03494028cc7198c30c86171721198e623861d172910fe2df84dd08d21a74415843f07c2198c94680870809339e1c0937f00f24ec266fc3b907764312169c6af05a51b2e34f82db0d95331e0af95410c3d32d635e90dc995b25ac4904c9186b60d4c5414c8188b6198e2df8662870b0e143e44a13965e11cc96f8b0e9047160c0de46638c2e198c43c88230c5a284a636c2fd227d314e2d0961e989b1beca894a038ae2280a341c74d0d050dae290836a89fb134c27e47558eaa494a006c021001919de37c86768b8f16342e348038b0e200a60fd539293106ee29381ba903311a440c4951860625425afc74b16bd0dae3a7836a983315dc9fd4c178a2e58ba42cc59d10b1301e8148f1f0422444a1f7c52b103e54541f74bfd88722b2e1088974951f568c547806d15950ce695f833897eb013c7564ba78c3a2e9a5cec3cd079e2e725f0d12920e2082c7914bdb81ba05ac1684bd988ce555a1aac355180d2f3ea198bc8910711a4aab4339820e0e1c19c8882979b47acb034bcb8d521fac8f592c69787493c37d91eb0fd655325e0c143028a09025ded2410c252eee5dd829a962b18bc040861d1e792a762318617162a2a725ddd27f05312ee623792b0976f01dca914bb58fd61b8a0d1c1430282068a5d9d29909191d56a1a94750eaa1cf464f4bb1a2aa0e7c89647e79e221f9c82d4baf982e309460b8c19182e116c60f4bad895e493a5d4c61b174f01b49614ba5834e51e40d54ba380f24772270c469087e4a34270804f24b9095e1f0825697432e8c5d08c7f0c322ea25d1cc8119312e8630e8617176d2e7e28a85170665033e00180ce917f56cc30e806d117d236e31f90dc9057185c46d425784ae20aa5cec45500dd2cd62778b349717187475949e193c2324430d8bd093c31864a1e48e993c223a25bcc145028e0de41974b71885e4b6a250c4a116f2075c5b84b7996f23f625c1c1d720bd2e0625984b50b7107fe84681ff1e052dee37b833696f312840e98fbc96e3421c0e890da8ef752cc3bd950521c91dee3bd81d31f892dae1e683cf089a01ba5b4cde1241e1c9a5b3cde10e4e483c1e34b63a28a2d8c5b381d303c23ec25b3cfc103b63e925b1d145269a078ca3f427784ee489a5a2cec52b821c8a59fc195078d2cf617f933e8a0752ec2818722967300a4599c58325712cae59594b715160d9c56d4b3183f24032595d4b7154d2c9e98393a2964b2c9407280e71cd12c9671c80eb1ed12c2e2f492168a9f153c9594b0181e60334a14466588d61992578c7512b0d1b3614c9429021a00543664ab58ab6496a54ec8790cc121362358ec08cef09e433b44d78a722c2c29e40cf819e4f5c9554307860e4eec0774489909a215c42585cb09ae122420086c293eb03ac4fa48a18a421bac39e82df0d3a19f44509344869b519c54e834d155528b65168af10262048c55a4af1825e28b2562d07f21021ae483c41f189ea07c21c4c0db07124c3253ec0ff257e4bf48fb4a6faa224a443904a51897617cc3f54a07861233b436f4237846e00d4224807e940718d45b548598c6a21624fecc6d00d62b124f9c191085a48140c9841a937b1594a78899b022a17ca2c4c3030dc9101e2c48407099617644d2c4e707b9019e01e806687f329441fc84cf09aa295a4cecea91cd60c6c74747039d6a3adc3818eb0930f455488a831b21210b4e0b682d292df00bc2cf81f92a65259e101820b2075257e6f7806e9227580c489492188de107c97140b7817a580c09492a911ca238c05b801c91070e1c98648438466071a41cc8390c76194c70248399c32191c70045c788fa11e42e3480388fa11e4a2947a598ba316c39b8c58869307ec1a446858e86259a2e3c71d0d3516067068e1d0d7a36d21c9c1fb072515ce15384a48adf1c2470a447b828a11f423d85ef0b2215b22a6c7f90f8907de0fb94368a9317a42c6871d0c251506224958e891f16742b986bd24dd0e4e15383498b4205720b2c2a702b905363848cc28237557c2e2400b8016342c13582971ad60a2c6a58669052235346a883931a8e05040b28541086635642bf8349067e046c4cd819902fe337c6af8d2d068a1af43e0885b0d01046e247800b1a1609ac1488d4d052e35ac65a811b1abe0e6435e814d017a03ac51f411b8016342c13585410516352c1488d4d0726351c0a084bb097a06048fd811b1a5a359c15384a50c8e10c46ad448f9aa205941a4833f0016342c13582971ad615042198d590afe0f241458d4b0cd204fc148814108fa11ec25d84af0d661b8c67686810302046c2ed88831a5a359c2d0884086930e4c6a383490016342c1358291033205fc24745418016342c13582971ad635441c98d470a22358c39281e10f4905962a0800b1a1609ac14b8d6b0516352c33482911a9a144428983370726351c0a084bb097a15240cc818123f632d469682a712422f6c91b87250f8a046c0b28d668a93002c685826b0522353414b8d6b097612bc2a445418016) (q (ReplayFast.packedGroup 6 0xfecab0405f9fc200c48bd8001030e40f402f94d1086210cc8b4915f00c2160c014802d07fa2beca0942618dee040c333405f8062376c6ef85ef0fc657e47624031a2f600048bb803100be098484881d91ad509860c891770bba376c6ef8fe10afa03e410e82191e6a40f40cf91710c6a09ec8af813980524ae202fd17b22ee000475b813904c242440c991710ae218d402f819322e210bc0bd9169207a100cb124261a2ee1774000817b207a09848b885710c6a017c13dcddb1bbe09ea130c193000104e675b8fe10272098481e427b885e356c8b48bfd1e6909868bd91770062076484880210afa098495c8f3484c300046ef8ddb1ab504e68bb80311fc2076484880011bb6377c10c80f880bf3adc156915e806345dc000805f22e204e401881bf83223ada018c13922f6280c43788150fbe21ac9238ddb1bbe553c8af81bf207a571c8dc916903da53441078423006245520dfc17b000104e68bd8a0310de4854435922d248e00047f0800d1d6e04e484881851a9504e6501886f242a3f840068eb70fbe21ac9238635028a06fc81e82cf0e5a508409c83f1004a3cd48af8f8f006a0f2c0fcc31700b506fe7f0800d1d6e0614000405f8002064c8bb800100be01860cf8eb680bf3f842be917b0002017c0c3903d29a200b42d0877502bd017e2be80011bb6377c004903d27d61ecc0ce9247225a51043bb81ed22aa00ce999803192b2071a004c187000343946a38009006245a402f803300c245c40bf903d000210cc8af40018b3e19642ba83fb0b8a217c430924710260d141e98f35000232141eb409d90be2184923881302be00041e94061837e00ce02f803122d200248728fe1006645c432c80610ef6019464284330dce40f479a915f03da0fec60c40619fc200cc8b8803122d2027400440339fc2002402f85e90062169c019877b128e32142158ec5028a1bdc314872123ba113c8e983cd038100ce6a3800900be00c4019909121ca063481e85a722d210cc8af8139104e1ecc1f8887529fe3cd40d092f309ea14fc585823f07822ec4abb40338012351c6ed8ddf08563b144ac803280bf00c48b480091a8e43948bd8b6b0c8e017c0308141033245c40bf903d03f607e484885e5086610e48af8f350aea0fec01a9425003a02e4430955d1f1d07e60bf81950c8e44b481e8ddb1bbe10ac76286e712b21c348aa82a9094901868bd90e51bb6377c7f0877b0866457c014858300c245c41fd83d32abe5092030c42b1d8a25642f781450dce0634123803504f6199c37b87e280bf00c48b490e522f6191c0048d4700be06fc8b8806121221794219915f02fe0fec2ba8d632079018602f80091a8e376c6ef819500c23b142158958837f06646a3405f806245a40048fe100be45c404ec433127a457a02fcfe1006245a48728d9d21ca45ec0048d470866017c8af81bf2121017e373823300670684030403188620026018916922ee017c8b8857121ca19340048d47013a05fc81e859f006626646428d9c8067023c0198f35190a424204ec05f006245a4872917722e219340048d4722f62dac2ee809d133205fc81e81fb08723cd46a98195225a050401a8233003a455415494ab094902768bb917b0bba00c402f916921ca45c43268d470012280c435884502fe40f4629845d10b100c602f80091a8e45dc8b890e50c9a376c6ef842f084e457c018809d1332019464288730bea40f479a8235039a0d1408187c10f22204c19681f905260a448be925f1f1d07e68aa903d222a0abc16584a4813b15c4872864d02fe40f42cf803321220654439823500c100c68af917722e215c4872864d1bb237748bd85dd02fe40f401889991aa6359c0ca917b21ca40f40fd91710282376c6ef912d013a3cd4123896f12ea25643598fd1086e073414b94cd12c24eaa04ed12d21ca376c6ef803504660f1c8aa8bb112f60aa48f2801d094a34343c8827d2b8100c60fd813b0b3a17741e485710c9a216450183ff07e621ac4378871248e211442087df0fca0d240af861f0d461bbc2e1826106ae00c498f934680bf351c0cc80088067178c0f7934b0fa500268728d6d22ee43947f081df0afa351c6ec8ddd085e457c014800922e21934396882711d21ecc3dc87bd07e2491c3cd8871108e280c9f3860d0c1245ec2e185210bc6177c2f0909129f608dc44f88a71e6a20f44198345249640f404e80ad0072037c02d40099fc200a48bb90e503be15f46ec8ddd0b76063481e872d104e23a43d987bd09a2491c91688711f0a45ec0fc909103de51a401981a10012017c89641f988ae01246ec8ddd046e3cd40fc802f240e00cc0ad85a3080a207441b82b305624554318911487af057c0f79090855b577caa7955f1abd01868728bb10782038a02fc5e30af61ecc3dd87bd248e48b43c7887102b651a443483d70c160ab4155805f00c2148437685089ad706447f041bfa6d61ecc923922d037e35aa21cc43912e936760478f349adb025c8b44d6b831a40f26b3cd691689358e0f7859f0b8a211c3e94d618f6a55226afc6352845356e10e80f89ab30fec1e94d5585524aba6a9cddb1bbe03e44cc45a58322064c6a940338b4a00cc0af4a9995162a641b68ada9aa7577c8b84d51a9560072644c12f14a92eae644861917553226644861b17892fee6158bfb06be2f126a6c0bd1459) (ReplayFast.packedGroup 6 0x1d3c66384390be206746ac819f12ea103c0758d4b00ce3004437caf114b21ce452d45a5800210e420785898b12388c65187391941162639f87570e96329221cc74f198e103c62980010d6a10e49c088111aa6169418481a907860c2436f80010d6a4e046ac86b310ea25ec6bb8da910de509ca7889bd083e03fcb0b866f12fe16249274da98b3e170c42f9247005e58a495782a3054e41b414786cda4021b326a9c0010e9e354c21c4d9da70221726a9c6b52702067c42ecd512bde343221cc74f198e103c629800110ba05140e59333038e47cc2a88563020625fc304840506122f1cb0b819f0bae0f0c0a283770642129421c8067010214b45e18d351b4e301e1538d9a8873301ca46847501120a9c21c485d998e103c62980011aa6101418481a91b3a21743044d9d800218244138067284e554cb0092f29aa71d3c629819d0786169400086b50e9e331c0ce8d59033e25d420780eb1aa2019c6008a552b0a29822f8cd630be1308e6e786371ba526164c28da6927f4dd438693728be345ac31b916c8b4b0004202840f8e4e1a4420744938d1a24e4413893f0b45103e3a78cc700021ad46b388110e461bd4629849310ea25ec2cf840f184618f4324842f1fba422c8b98afb2bae00a4437949b2411103e6b380010d6a124c43a874f198e1c8c28a850b0a2237843938c530b4a36742f8855d0abe16bc2d88d532bde1dd421a849105f64c3c20781a89aa720444378d51040601a40cd907103e6354a6cec6b510ea209c42e83b7035235640869427006a1afcaa989b313620c5c97944938e9e331c39186f50a1614446b38de10e4e314c00086b5033e4cf44ba8db91b52308c6a58d9d23a653cca7a93150b521dd425b84930219367637a8d9c9b73169c2f84da98e9e314c0008cc70b4a1ad40cf8d671aa225d499e87230dea142c2888de10e4e2174033810d012626dc2498d9d88da1744037934914dd124e9bb84931d9213da6b6c6df1ad71a443aa4d638c7a19248b945f18e4617c43154d59a0e2449c0ec8fc69aa71afc56e4d5192ea352e042886e9a1b206c04989749847308c32785a704c618aa683c5b1089d331e3a7826318a526de81a9087040a45923bac7751d8d1d264d389790e9226da629c0010eaa3d3c3ad80008c9f193c8b1864922c1193e327865522d5308e61191650c6e458a611c6430c9e45ca5e4d2a5071e09222e4d38929e10ab643a8afb12f61004aa7878f10ce17142e4859d0559218673588611d652f1e372858909822f2a5d8c52f1459162625d858896933f7c0ec908c966300fc03f4afb903a456a501ca0322b2100c7554a0387f60ff4757497b8ae215dc7ee487590ea45aa4bace471d620764735481b9036458a4b3d16d2112082c796493d810a023400248e9a1063f540ec914e9023204481c48759fb6076484448718f962a42437cf2f10d73bac0ec8f0290d339ac759820b1c5d21861028e5a90bb218442e903b04024232430d08322a20814818485d841e08248064859860606a241ed33319c220f401e8041089a1fcc0404089a06a396c0448ef8907b01fc03d844d098e1fca413c827207640341058ef8904f209c4b382051e61209e84682111e0520767eb81d92109206e84381d91fb120467cc81d920191f96379933d19d11d3e3f28d6500021d3c3f2c6ef00011f7e862901f054e42f23e9c2ef0e591eee0ea90708f4b0c34516478b98462aca3bac52f25b907ce95f840c83df4afc090408f811e3c0c0f78ef8811f07cc598405f80be023a3a9c1a50b6657523a7cf4f0ea91cb64bd89b90e9226a2386c73b29291bbe3c1875a8d47224c1684685832e0f1c3ad46318b42331a310cbb909664e42211c07d0846495a306c25912f5182e24d83dc8c13518c5e445e18f4a1a143a9874f1955177e11980668b4b2f1c42e8bbe8b4707043f586e5096616e2282cde127e21c9a21cd129224e40ac79191230bba2ff2211c03d00f91016a2795d1280e32aa1ffcdd51b82121c683417182e235421f9c091169107fe0ff81f503e63cc21ebc31724d9023e717808f1d590b3e0478f308567025c8b142b183120f1a156c6bf225109f60fd941284f716742d09036837f022c797406180c2436a08dc22f2a39025604a916280c30224788405f812a021c7954031813602b2006c5a10c425102004c0851e2100060008009001a064475b84330326457c8b8817b031e16942ba80232a9e40f489688110f1e206c016859f0f1500360048001001a3adc7f0843322be160c014819f22e2534c13d400d801a024c8b4400d88620026018800122ee00248b8800d1fc206fc0068fe102f640f4030916900be063c8964061a7024244217915f1892080caf78f3480bf00b42cf95c70806217c43392470f1250c4b1382a71f1e0a2c88a400da70242442f181d9001a3adc0c2903d0b3e4e0484881d90bc615c49348f35045600d403f844922d2192c304941b10dd00362b8800d0f761ef43c788712a9e18248af864b085e45a2004c0310002002481e917703263f849c0909103b2017c79a88750f661414030405fabde45a40498060806300048bd803100be064413e91710b3a3adc218843322d2457caef863f0aea046caa7427d8002064c02f427b8aee10c4219916922be00a46ac405fa2f6017c8b8859d1fc215dc0188431086645a48af863f0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e743aa875d8d0e4742186d5f5028617a418687548563010415880088e9301040c6818700bf0ab4218805e8e1b280c63846dd8d0a2172186c6df061a1a1c3e945b1886621742d84685889a18f48b245b18b62457232dc0410f6e0ab22d8cf2904164212299c6e703fd0c360e086de8347040428d408992961d52020c0890b6235942d8830300820ab42d880890eaa252c2d395f50bd224fc18684310ad6068c3aa85b1127e1ad415695f5011201042f485a70bae066467685330942005c0a3874900b60974234846b226e1f7c5f4408980820ab42f48089045618ac2af855d156a25ac2d8865b140e1a44309465b80824874044c65b0b620ab4020808912d617a4309862b0abe24e455a8691140d196e0448264861b1f4c676408984c616c4020822903da0ab432d86dd03360c34218843308560224451870d089e131c342470daaee04bc25546dd855a08a413185e925ca10ac218844f0c5216bc37293ef096e1a1608f8a2c8cb70ab42f4819f0b4e18a42158431089e131c08f8c01145916c63ad8783080a1d6c15680410bd2098c6bb8b0b0c5e18ac2ae855f0b6216bc32d95d70d0a06440c782ad17ae3b24a4784f70eea330c6e18da71042371a342c0410eb6098c156862f0bd218ac2d8865b0abe1574342803529e203fc8fb468580821d6c13182ad16160bec0d4465b883e10c42274643a2c23ab42009156811310cc21891571d5a226c04445a3823228b21d9c0ff1265010632183b3055a35bc02043b38766190c07b82ad008217bc0a2875b0eaa1cb418185a28c870ab402081f900820ab43c68b9d076617bc0a2875b0eaa168c0c787550eb60ab4020878d173a0ecc2f781450c86066c2d1c6110b45190e15680410eb60ecc0d4830d0eaa099410d878d173a17bc0a28ec50c221fac32192d11459190e25b84c70e1a1b722d1c5a30dbd0ece3218041055a17bc2c286131d8a32c43f48103241e0f0a0e4c37706fa07221d8c3b30761190e3ad82ad0b0a01042e785328c13256412345338eaa17bc0a2893f0fa647420fcc2630dcd03de30485328083010407b81910f06190a07bc64301ee196c0fc8309035507e632d81f900820ab432180f70606098c36f92e509260a5cab288272712020232dc0f70c860c240208193078d190e3aa81f981ee252c07b82ad008224fc2e7814108622dac8e840f7808207e407b8b3f0eb514ce870863d21b907e60fc80f70a651826322865722d914ce998875a83f3010407b8684834b4e1452b40f7855a03dc218875b04c607e207bc8270eb6098c697404180820bec02080f7078d023e304853280831d6c3aa80f7011e0ab4218860f0c221ad449f8b6b094218243a487eb0ada33b42dc81a5034e0f94020830d00b51826321865b21c114ce86d864522c9124e30484930e8a344a249cbc50ea22f4207bc0f704ca0ab4249853306121d7421882ad04ca14cc2e7842b0f4a0c24afa86130bd6175c0cf83c300ce305c2258c01010214bc00180c1136e21846d380eb09551e965b5893f23a24d2495884b3098a4a4a299c43103f334bc5b589b70a66024c430819f284e53c401a844d2aa64e244d381f889270ab421880f704ca209c6978309055a10ccab887a509261824226846308d2175c5cd4493904e34bc156893f0c1e1f9c22684930dbd1f9e4138d2f173a175c67695a712751e9681a8fd922ca3cac59c915681ef0ab421880f681eb12f407a444d8caa190c8b640f78fce098c3ad8227055a03dc443842b0f4a06a49728035089a01f2443c75b110e1d5244dcc4922c1221e181888681ef2dac131875b0eaa24fc11382ad033e06742e7888723a2005c03e92b10966131c07b8a2c910f221c8e447e78fce098c3aa889b145a25ec186928527de52945e4497b833e46da44dc7e704c61d54181889a927f1a1c431489b881a221e34892668fcf098c3ad475d83524b94ab294268e1b16e40e0440f881e04c4437440f8e1a103a2dad5830eae1d04530408f811e09142c4d62b0b121d743a38bc483ff07fc3f34061861216b42da88870f5e209202fc05f00c23a02264d285110e05e21f9c4c92ac500265ac83f30011217620094872a9d1d3e04991628e5300dc44d464f854e574ca9a408f811e5932318c729041e18c2007d3330c5e003c6428d0689cf139c27892048b132e643a28b92880b162420245058be616bc3144439ab0211d2207c13114c10ab63a78001055a064c282840f087206440c786df052e1a44764828910dd10e60008505087216222d2c12b13a514163a782ad032600042078191031e141436f82970d223b249c4893e8a0b000420284398a0a0ab2207c1930eb6063c6b642ad80021d3c20782ad08724e0432744398e9e000420782ad0b4a1ad442e81850872354242ec0010e9e103c156864f830e17c22d2c265030e08942f842ad881e050c000874f055a08640e58d672666071c8f985510ac6040c4bf818703062f1c20242ad881e000435a874f055a06146ce4439a656333c42942ad881e1d3c0c280010d6a25d4207874f030e060c156842f1a19103e000874f198e10e42079381184603e46e586371ba1103e21c874f00021ad4408840f0b4a067c43a864f12f6167c324842f2bde3f748458f2f15f64824014949a8b4b1d3c000840f10ba1ad2207c00108721d3c62985f1033a0f0c2d280010d6a) (ReplayFast.packedGroup 6 0x47cc28d4c35843e08745ce4b738dd64c0439784a50c322dca618c5cf035530ae2e79598984701a49b74c05804e4f4a600ca1f0e7e2892198c33114012fde0d281230e8920d63ab8bf68e8b1d1441a4bbb9776309a5fdc86327912fd60918a0482e356bc0b84be982060cd20b8c1712ab52f9e53081fd149d27be23589ee97c30df4a054bd18c9643725e7c5cf2b35244633e89109797015ca5e40d180a603425e4c46727352f1e15080a505352f165fd836306ce2dca437c86f14a92e1630c934124e257ca5bccbfb16f20d8c5c24bb5976a1ce46154bc38d3a19f4a9892bc97774dec6154bb592ce30925d9c1231551275e4eb813126b1275e4eb8a589557048c5554b9b824629725ccc1230fbd2e4e3838ed496f30db45fd41a58b6a06925b5c69d0e6e4d525acc4d50919275e09589d695af04ac4ec4853885e166241acad7106a2b6a3f3c8530fce1d2c39f8ae692d325a449c4b3fa666019422a4ae58dce10d2406c80d05c11d163a2936d15c905465bc944b05fa0544ab9801c8d3f1a7c5af47458e821d1456e47518ea22b9c3a28ade967b09c41bb82e923ea586c5dd47518ea21cec5704b3199be44b2593c7f905c124fe69b893f2cad2c8e2ae85630c562daa580c34b015607f257dc461188d2bc60a3814105352bb62438ba0889b0e042264a9f8c6a193410a4a958c6a43e23abc4a50e8a1d5c602499193221d143ab8c34950b1a4418186f30dea4f2467681551769221e7e8912c90c321e444347df8fbe21820c5c73f03150e8e39c83a284ab1d1412a408f8e6e023a11ec7370479068e23f81a294cb15c46af4a5781ba5512528c73f190128fe3b08b3c943b14b45e14a0789762f2a0e7c1cf1601112e225845093ab1304528425788d2095a4dec67719da1b8a4dbc07900de4c1a4c8cc310e8230b21e2c3bf078a0bfc3b3483b986e1d146174011802243923fdc9e1179e32aa24fc735002109360d886f1069e093430c92ed115a22c43fd92631322085407d8b228877134406486a508ee149c21d849e8b6f0d4c2db47a98c3a49949f245098252314221dc0c908ee03f426883e1107614243d4843b2b9125ee0978a1c92cf1d4439d8c308d270c0c3499328929704ac53649459ef243bc2439106927704ac55149338c064c8a426c75119f24f3466e451f8ea2147a3d3c36101fa01a43d3960c8a3f147c426943a8dcb066c37247a78f4e5722487c12f147d23d609789ca917f4c7cad948a398f61ce463948279462209c52e48798eb221e2430c86114b9226e62187391881221e630873918bd21e63a5873f18c521a60918adc90c31f7c531873914c91f9e3f38ae290a72b7456f873715c1209e3ac874714c9209609489ca9043310c39f8c3e8b132a542c447e795ca1ce456e47df8fbe299c39f8a5e8fbf1cdc3a58a60887f1cfc21f47d38d3a22fa3d2c03b23f11e3627795148ee7207c3a4475d8c4e4eba3a9c35d19211d263a4801900b51d2602d8017006a07ca396ca330ebe28c238ad38d03791c362df8dec8ddf488c43c46dd81d6334a342c06b152d198e29389448cb728bc16e84a48c8748c478c45b786d20d9c54245b18aa24ea22a3c6630a8d0c7e378831e8b1310b4a1f8be68a672aec1b78be4885b23d421644c981ca3dc2229cea50122434a226d38f164d10b69e88a96884b11a4027800504ca3a121d8c12913a50e8e30b84630e290cc630e8a46861b04a409789d2857b0d5c1ae8a9e8563207c635418b86a6062a156cdf1085e053a11ec4d30cfa14845d941ad82462ae20c4c12f2809045629094fa81ef04bc09489d4811f148433e84d324c10006008800080bf1534170404181ee452a008c0410022023c02f822304c903de8b28209210d023e02f80110082088c01f8183011e596403d408f8022010402f82ad044600fc42981790b6e5594598401180221bba044c66915d9018650186428023010402f8061011e05fc0c483c7007e063426486df02860ab421280f70e5a50aca78899b104a4afc04484f10021023e04783090eaa0104030805f007e023c17b81790aba050c1568115274a01ea08ac30905ee0af41c681150dce2dec1439200811f018402f823d0ee64c640d682ad078e2c2c21883310762023cabb8c3d17ea28ba11ec04103021b7c1e38d6a80c3017c0208143055a08f411c816900c206340c480f707821d6c36f80898eaa1cb43ae406180c21d6c181804100be08e403082ad011206b42eb8431074655dc756809121b50226020818101120186020805f04720f1202fc04100be0614158804100be0ab4186842500c214cc2c440618082017c01c830d031a0624264817f00c2209498c8178884b00e40c68189099205fc3a9931900b5017e212805f080910963598425008200240c3805f061a0ab424986e710d2259c218844c80bf017c1868041055a10b40c381830f6e10c43738d2f10d2259c5f086bf089b1a142d8442d884a0c3415686e700be07fc6974425861a196a02fc425061a099402f44258d660c3402082ad061210b49728433084a228c3db8453089a455c75686dd22c110b61848041030e0f1a212c425085a4ba2212d2e508ea183c212890f08a90c36186870d00821d243ad875503064cfa386c2630619113622695a70e190c3618682b185621d6a186c749008200240c486df055a05a40a182b1061a)) (q (ReplayFast.packedGroup 6 0x4cecaf1417d8de2015458186b5109218b40be8ae906ce4f943978b050c2a554a0bec073025629ac48489070899033e03984cf0a3a1ad40678aff08d604ac29a8a6b109203fc31692ed15d2000c12a40cf819e242c4868073099e147435a846b0a6a21243168cc9025629b49c480032931033e3528073099e147435a89ee80ab01540f880730a3a1ad4067888b109218b40be8cc9250e2bac12f8003129505f603986b515fe04ac9768a6b15d2000c12f405583e201cc28e86b5019e222c424862d00aa0b5c0be825f06790dae0958a6a84ab141c9bf806304aa2c120bec0730d6a33240be93f52cb50cf603986b515d2486453493f50262276a16bc6b506960dec1bc930102fa2ba202ac1f100e6147435a80cf1116213c43e884b0b9621243168465099e24a402a92010156123433c91db0bfa0b5c1bc84ff1992186432e8b0c85af040c494867923b61bdc19a825f0dcd07c60f88073099e147435a80cf1116279c42541f1999e01cc28e86b5019e222c42481f1016e29a41be825e83e318b403986b525da252a0bec6b50f5a332453540cf80e6133c28e86b5123e248c0be8b5d03e229e405086a5056a27ac9fa80cf16360d9c5e442b5826201ca0f8c073056a05f45ae8073016e29e40f8813113d505f6039817d271204ac53c417d80e605f453c82b5817a594a0bec69d1246247c03984cf0a3a1ad453a949916360d2c5e440b7825601ce15a8073016e038c19e891906d602ac0be81fd110a2dac1a582d7077e098c3e8837106da028453c417d96c20ad419e891900e60dac055924b0b96223c41892030cfa05f405b80e308861ad4234869f10322d7c58889f1094e13bcaa38b3a86d7043407f836b14fe13f409189f089fb0dac05b80e3021a24b449784d182020c1a1b5c2b5016e038c08680ff24020cf448c817d08860fc416380730d6a0dac53684d1277e344453583631785134615a80b701c6043407f836b11ca238c080920100e60cf448c817d08860fc416386b51382344453c8bc309c24fb453987d1176e00721b5c2b5016e038c900812306d6122e36284ef05fa0f7ea8a93df00de2bda1b5c2b500e60cf448c867d02fa110c35a89eb0e1a277a19ec17d056a02dc0718443058e2d9419e8a7b06d627b427783df021a4efc07d8b0d25a654545a343df856a02dc07182c706d602f44f6436b856a02dc07182c72c7e0cf619e825308ee0ad405b80e3058e249c4928b6502fa110c35a80ff0f461e04294810d13da2c3458e866307be0f8405c8b47276e47e219ec2ad056905f615a80b701c6110c16384d109ba137c129891713d903663138bb8816f04a415a807306d61bac0be86b5088602dc245833d01b203fc08684fd025e22ec4ef89eb183e0ae41c389dd0fa2179c45888292a2a2ea44f244fd89da58d2245c0b70916043407f80d8891702dc06c836b09161f441ad82b508860fc40be874909fa1ea4097839713da13b48fe853904ca27ac00486190fdb150487047a9a9323aa402788ba8f434e3c4db850689fb04bc45c448b817204bc45d88b912a502de0be80b7238e29ea1b5c17d16ca04bc48989f082fb05f416f848b06d62c840928103056a246403986b514fe0ae4086932d16210dae245817d056a2464039812506d629fc45380ff1066546c086448b82fa0b7c15a8073123222841ce84fc82fb0ad40be848b241604a445d8103123201cc4e0810d1602307a245c6b3072e0ad403986ff2a3227c20bec2b500e61acc1cb86ff2a320ad403989f113be0d4c19e817c856b0ad42458a7701fe56b424289e889174c9415acb5b09162d5c3f68b09056a24a43d489e90f422c6435a8123162e29dc577825289171fb458482b512521ea44f487a11632246c48e86b516b64a1c45688b10246172c4148a7705fe126c9c48253015602e426a8521091611345ac83d10fa219e40f9801d276e00d45a192b7174e2cda3f6c7a90fda27a215ac7a913d20ad43f6cccf2ca10ad63d082b50d2228fc15b82ff0ec224fa3d4cec9017a246c48e805324d90ad615a8b190f43482c58389e8856b2d5c187891b123a1ad45ad86f10d3a2cf453b91c7199e2bbc9c4844d03e629f44f48b0907f202aca4c87d116f2018c5a180c705ba4a1c45787a10fda03b415a809105f62cc418a87a8967b246c48e812313d23b2402983d6962f19f49a74b07aca256b448e8a7586f6307c9c449e78b962cf218fc369063e48e24dec303137905f6039817d12330ab41294917817e10fe0a7842f27d1094e129843f025229d221fc25301fe043405e812f13cd094e6528b4d00e62d4c3758919122e1ad407182c708862d4426e843f14ea14a43d18ccf162e279c583836305ba094c5a7443f96a632945a682c716a2110c03986eb169e10fc5a0846f2c0a5912652cca50262279a652c12b238e29d2328c24b0ca21df227fc00309fe570a651c1e103aa422484786bd20e132464cc81d303c242da4c0d5f71302400c0ed8fb49303075c0f190b692e326044b8861712f13206231845d187931ee31a8639234931c6ae6910b236a19648d54a95952a43d487f863922012a5654a864b0c7e441254aca9521ed1df63be86470ca646b2328c6410cb2469a322c6450ca246b20b6c16d29bd31ae0ed8ee698c3094430c81b125da0d9c9324c5f964a39040ed828898a7071c5b14c37a666) (q (ReplayFast.packedGroup 6 0x476ca6b444398a601521e7c321077d0956177825500a90d962db836515790f3627a86e2879712ec2608666875735fc4548d048737160c01483fb271a579a1b6c01927490dae39c8ad886a70d4c4b3883a86b752fc52c4359a6ca0cfc4eb4353976a30a21a8d58910dd0d3e68e8d1f0a350cf60d88d2e8613484c42195c10a450bd64bf853885df2d8c02a42c180aa15940a281410aae184c5b142b5893e261a133c603223509561dd898082a71bdcaa54127803205e401f81f281f7127cadb40ef8032051400e40bf893e4552037c0190e4e57d427691e28037006424280bd0d8a134200cc06f017e006c07783cb0ac615742aa80191a9e4a5470980fb11a213944c4805b0c2617646d6804f1da502fe05f801b0796353c2988266817f2bbc00d406f80360f2c34c8994803701bc00d85630aaa184c49b406f8ac6155400d861301de02fc00d8771245601bc2ae8555024e095449a805508da17640a982b5137655b44be415380aa0bd48d8910322e209940ed8c352161049e07780bf00361dc491585670aaa1a6c8de805505ea44341328c352172076c8be40bf803602fc07d80ef1356049c2b385550d3601bc2b1855d0c2624d42368e1681f726b402a8603135102fe00d80fb017e015407787670ac6155400d86130ace03bc34d806f0796157400c893508ae11b42ec8153237a467c8d88255056a26844c6848708023e5476b80bd00b50ad600d85bf08bd095600d80ef132e26ca0a9c01b01de180c4dc89b3133e262c34e8683132e33e42448615109621545ce82c90f2a018c0a981e1013104ce35e910681f7006c05f89bf134603bc4dd805500de158c2ae85550ece184c4da825d08d633e4427887d126a11b42ec898f0b7e4d048818263117902fe077801b017e03ec09989ba81f703bc3a68afc817f006c07781331355006e07d80bf003601bc12a81230f1a231a12ac12901f702fc00d895f04aa0bbc077806f11fe23c447b88ed120a4f0426988af10ae04bc7a488b711fa23cc91985bf0d9623aa05fc01b04aa03ec00d88b504aa0b0200dc95f04aa25a415a8937126a115c00c801b285a0bbc02a826305ae03bc12f834b08b2095417780ef11fe23dc476890511f2147405f430585d20a0a15ac06f079e09544b483cd0862325412f4255ab7e01bc12a893708de1c6429e42558aaa157403780ef060a176400c801b12be50b402a82ef079a09544b189a9135e36b44c4825d08d20ad43b789770612440c1a993390452464215ac9af12c603bc4d580ff00de333c9bf88bd178a224212ac06f12be015407f82ef04aa4dfc8e38131118624e403188bd056a3184470427f93020a5c39342558032006c4af942d05de03bc3b7813512ba09fc12a830980aa0bd445e826529590c1603785630aba554c5d1862a85df1cd407782ef13660c2418289a885df15742b585670aaa158c177806f0e6a2dba184cb6f00dd0c163a089b8856f0adc1d583af224d0ade86f83a7219d094e744840121dd044e1fd8ebc81df158c2aa82530c2610c40778113258a09fc4b980ef02264b1409a827e84a7044c077893704a609fe4a188c684a724dc09a897282fb078c7e24113858e03bc133811302fa01bc29680ff1199044e13f825303260bfc08987fd0fe60dec9c492d9051e4882129c0ef003201bc0be827f07960f3c2b185550c2610d4236805b08ae092c16380550aba0c2413181132c2e22f4667873502f250640d485bb056a0adc4d689af04a62e1215bc131119e232c46f852112650ad646c81311351099e6f48267116d09fe0be82c700aa03bc037852d0796158c2b3827f0dfa2334adf810b1a4a37a419e427f82fa0b1c13f837b078909fe0be82c712d20de41e2417d856e098c8d184311645044e131896881f70ad447840ef80de14b46918567003603bc905828281df482c182806f0ac6155413f8613126a115c1e58d4f02fa095402a84f52a2a0cf42968d23119a03ec08580ef01e64a6c02480c50d9a06640c893ef0eda38ac1a58113011604ac4d48963135a180ca60411382261eac3c9809904ba349a19ec01b003223dc47c88fd120223b4267851e85eb097430642d79922266483581db22110b0609482b5826a23e213fc305017a1a4414e4255803615ac4db92a484a7253c35289ae82fb580c4b44173849e0152071c421248210d2067c0cf15062e341ae8b7c819f033c1ac9444819f2abc1ad8aa280e70d441a78a9280ab01cc09880cf00aa27c2067c05500e604ac8e38a7e8187030c2748d4f05fa1b141e5839a80ab01cc09880730256015205fc4d90581015605f805504a62bbc4e040bf819e038c02a825300e613a46a780bf17fe0f2c09588e32b71015602a80e3019f04d403940b7870605cc13f4055816e033c667805514e201cc17a9654819f01cc095817d019e040c03984852ca905f6067817d125207c64af8a7482fb033c9fa81f1109218b40be86a50d6a33ec9758615056a276c67389e50c2e27aa0f8c07302621ad40398cf9019e01cc095846b14f24fd44f5417d819e01cc15a89dd27ea0daa067c0cf163605f435280cf00e6133c28e86b506c64e6c2308073025604c40f88a73238e27920f8c073026204ac02a81f123ba247c4918a7913d601d4af141f194e2471c4f1417d80e61ad4483890915fe04ac535817d19f204c423089dd160a) (ReplayFast.packedGroup 6 0x3f6069809901fa048c0a88a61047702f4245415180aa0544900843f0916293c50f85210cfa0cfca51823b2741054605582ad017a2f9c1b8836f06d228042529619143d03f61638ca7195203f4616920b173503f6163812314ba03f42398c7281fb0b1c48b8c9701fa045691984a481fb148427783690dd610eca8a8c8a8133034c163852b279e1d8c7498a0f095e57e407e82c9013221a452e409981a61d8c5078e930a5612bcafc80fd05924f3c04c8bb3143d0266069876323c2283c749852b095e57e407e82c908ae13349e781150132298452789d308de528c52388ad11620f842e58829088213ec0a842c980aa4e245a2843104fd026604c80d2822b1d8c29d93cf147a0266091809881fb034c3b1853b279e045407e8123147903f60698115279e0b1c5cd81150246045474984af0ec64f3c163852b059257e407e88b48593045474984cd095e283c3b193cf058e14ac530846f2bf2291c45a87d325a6280417884a482a3054433c84310e4d054624680ab19ea043208ace93096e12bc3b1853b141e4f3c163852b08de57e404c8a6114ba22d451e89d3148e04548e440998a563a4c25787632bf2283c23784cd096e14ec8f082c701322b746548c9718e6322c61680a12392149c23b83e1018e1a9445f8002813314ac74984af0ec657e4507846f08ae133425b84b5096614ec02a8151199e02848e480ff081a527416e8431084e0e04001897f00c6575c393807f2692093c37a86790d2e00fc3fe85b90b761b2444688950c5a1e4c04c804f18d231dcad98c1a82a314ac74984af0ec657e4507846f0a762b845608ac915521f4c58f8a8c822b1f4c00140d381a6142408a88ec81a703ec64e850900aa0544612833f093e045425280d30142128cb008ec915aa0df43b394f119de2efa0a8c115094a1424179837727ea09c43e691f502a22e7c92c811b00ca1154472411586be142408a837904bd045607d8c9d0a120154612833f093e1bb41af861d07022b5464f838b26ea22b405e80c305921e8c6498115193518761af825f0a110d7e07d8c9d0a1201544d38bbf049e187456a8529184a071c19f835f115d187630e812314a9187602a8bbf01f632748e38ad50f4e482c61240fb8a1203ec4d388631d9103ee07d850900aa269c4758c2526ea327c1b6844d1032000c0e3862f190606c4127861d20cd23ae28481f126e9090e0e6824281f7142400d80fa90c7014c1eb40fb91e229544758c250106142402a88f710c62efc07d81b106be1d841dd83bd19360b746d580f920e5218e28489a7089a4dd207dc50905f6142402a88eb184a2efc0d8850311e22954041824b0786218c47980fa91ef4e249ba48638546269c43193c903261eb464d82dd158923ce00580550d220a5c64d82dd1f4e078c83d871b106923c628488ed81424dd2475c50903e2006c9ba48e595aa2efc0348c9f06e22c54641450980aa31442848ad511ca23b44758c2491db314419d8c89093e142456a88e518a24ab495288df044e096487248eb870e4ab464448e591ca23ac6288ad5241653e2475cc51238e3222472cc5129fa2efc61281b10676142456a852f04ca35e407c905a87070e0ca6448e3817a1e8e36287a31a3523860958f8091bf471c42b801b156d2366a778aa8915f06c407d908290af215c8e38ae090af215c8e3813515a9215e59a9605072e1cd447d891715a602f4919920b11b21294554875f26a24a1c56e88af05b6134c42b93170cf210c439248d98eda54643d1960091a3040c90086f7066a4e0c37388cf851e476a466c6cb11971fac37148c7947a30f40928ac091872ac419d8aa483a3002c46181d303a23452461cd7903ae343a45ed3890b1122ee8188ea9229231248a648b994420cfc53148b799420cfc61343058206040418248358216199a3abc8350eae4dc245acc01144122a689386bd22d5229e0ed905c8913229c24490fe914f074c0f090aa826704cc45381db2aea32d486248a7a0d2416435e90629143076c7334893a31a425c0ed914c8913076c83142e986ee0ba4b0d91f4867b0cf4244488f893e45da445d1631fb2077c86d431f81fa0c7a05bc5f50aa9006600c80b68673006419c4171803205c2442c019295d21be00c953c889b0064226485580322a12427c01913791f9600c87e48eeb00643ba43d780320f5a351c0190d4507ce00c81f283df00640f7484b80322f32424c019142520ee00c8a069067006450e483180324eda40cc01914f91ff600c8a6e8fd700643f5430780320c1a1c4c01907111f4600c89d48f9f0064986471f80321c7a3d6c01912a114a600c85288f570064a8847a980324afa3d1c01915ed1e5600c957a8633006418c478d803254fa3c0c0192a511d3600c94988177006405d4741803247da397c01911251bc600c8ce88d97006467646b580324bba34fc019165d1a0e00c93268cbb0064936460d80324a422f3c0190f9d0c5e00c8316838300640e045b780321e8a2b6c019122915ae00c91e48acf00648f54563803247b22aec01923a1155600c856c803b006400e4535811e039c11e451d94063ab2198c33114c113fea00896b0ef2248227ec52112211396145832e89b3074ca324133a1fe04cc86744d18aae54b2253c7351ad212264c88bba88cb11947fd81d7215511960f181db1f5d117e0ed905e88b3)))) (q (q (ReplayFast.packedGroup 6 0x3eb2457d0a503ae3fd2456c5072905229e72181db1ca1227e6358ef291331c7438c81f1053655bc41a489593b2272c52889cc83f307e49c09401077a207c298808f0ec61acc02a852b112a098c0e381cb01f248042a885610b624b042c0860313c2384435e8e24912b0ef440f8531011e1acc29582632702072c07c85b11b6a36dc31a8db290eb42cc8b981d720010ab615692cc905720ac567806d152511962328874910f2a940918a1690e3221c7e891250d7244aa434d14729fd218e5c890d690af215c0ed81d71fcd215e7d581e321312126a5d8442870b1af48a64163870a058a2f3c5690bcd04562a8811482972bc40a540c990da032241dcaf1119501be3af806e88ab051419c4383abda115206ec0dd0705203e31b8c7a8ddf19d437744ff828613fa05bc145016d1fce0a386710aa91f4e2b5851a849b1d1c12647cd89d621223e5c4c110751e9e0978a428f4b30e40278a288f47002c3d181d303b6362a3d1cd7903aa372a104c20f041239522d2c5a51d0502ee05d80b08f272fd454845438a8621c23c2ce2f03b638b22a1c7cb0a851df68f389fb13851d0e023801c8e7b187432e4737839a484c2a892e28e6340bc89e8c4922691c4675081db1cd11c0e6ac87031f4e078c83d470383ae076c7e646ef865a34b2376c6ed1e160cec55646ed86820cfca2a46c98d92343c69081e11a291b2636481dd03c6362a364cdcb03be35e2363c9930016372c0ec8d148adf34fc6a287091a6913ee288850f09f615bc6e346778e0619dc5c98ed88cef1c143848ed68cc74ccc43995b48bcf179c33b4651896654522e5c5cb21ed187605c801c8b6f187432885b71c8919460ef81e11c8d18767448e5103ba3ac22e5c1e31f7916de0f18e808b6b07747f745a583ba392a29ac1dd1fd9149605c80ee8a13179402e952689ff00fc00e404d8046013227dce0f1c1a146a26fccbb1972146a246cd812afd122e6c38d890a3503d625780f4816f169c05b43cd8d560f32212c25d07e2037c237842508ef016c01a87a488ab11543238653237511568d4863b23551106866863521a110ee8618635217d0ec633a86fc871710041fd8e9c86e326dc0f9435faaee0d7caa9836f86ae2bea1afc0d32aa60d5e235846318890cc672480851dd90bce10e821b0a0d0bc6513813514750b2623186ef074508f6054801c84730e1c3d041f18dee2fa20ddc5f5039906ce0d981bb21ce074c84c41bb83c2229a0d9d14f2106075486b41518b221de20a5c4af08fa2332096ca950ca219343be41158ab2108435a40fd8b721552076c49f1bb502866d381d31ae901362ba83fb0b3a5582025c13501a5004e53080ed145e0ec40768a2f11aa03fc0098a1f0142034c15c9389094a1d3435283871402012c52f81b90dee29743a1881f147a01345238ba71d9a1cc2026cbad2a29012e05080d3271202ac0768a2f0026287c15c84a506ae23543a683870e7a280467d941917ce297427688b11052545440f8a47174e28f2009c30f01da28bc46a88d711a602840699389103e01543a68a3d0e920cec12c81f3108648bc82d8e81036606c4025804d140226dc11c823f0136029480d801321c1028605080ed811e045452f80fd025a16d4076412d91aa1d843d640fd822a03f452f4115811e235408a85290b490456047873b01db287c07684a5250e0d8c45892630b4a015446a938906da02e40f989b7003a000c031807506625542076c0ed011d03f60f889d30256023a076cccf0b4903265eb849b0edd028609a8a2e8133006c04c80fb0142471ca484099814231740dc927b2c0a13bc04c8c590e6a043c48b869d189e545423984d3188e30f403583e1241612a40dd80c90229028605080ed025a215a076d27b01da03f2096c12d01f503f693d800081db03ec8e39491238e0154905833b025a2aa2050c1290295026655b88df101d023e04c80d3058e023c39a927b0fbe028409187e681431cd443d84b7058e49ec3ef93b90a7a14ec02a8ccf01424e243a491c9081a1fcc05583810006575c27f80ed1956329c63a8c8d0fa630ba076c0c701da32a463b8c8f19320b74a4e85250cfa0fd2076c737185a228c645833f009e2e2a047c09901a603f404780ed0296274c46a8a6114be02849c48529143e02ac1b182ad17cd052e46f927a81db0b1c4d88add0b6e2972047c2c7103e023c6398ac118ea02849c482dd01564df41568c6e811f207c02a804f029611bc16480ed15be2b84564869d02a2129404782ad15a611dc290867d05e208f40fe833f06962aa412f82712b550bc626f80550156038490091c31552227c388408f8d3a01541568ad326aa023c055833f24022aa20a8c2f1055a2b4a076c4df009e207c06f8ccf01424e243a4949d018e0b7405580ed0f0a2264363867905f62bc475387a902a10b2626f80df058e01544d88ca715ba32a4645852901421d241f08c2d067e3304331414b809e207c16380550a7a14e425b82c9029626c456e85292392103461680030776210c19f93a682970b1c40f804f0a7a14e425b82c9029e01540a88ae115a60bc4252814b15520cfc29a42f185ba2c5c46c937c82a3037c0a880548593037c02a8adf194e054605091c90e920b7400183bb0772093c73f40fd8246034c07e960501320b1c52e8a6102a2297a07ec09901a6048c07e823b14bd) (ReplayFast.packedGroup 6 0xe6c0eb846b214d0e6e2358ff6870b3bd40eb8f0c840f3cc4046916483f3098c3b181f9040e3d24166c46f2802053c6564207a28e48fca0041f9917e1d943b1815d04c60eec1de873500aa18bc11d881f0a3a141c0fc85fd0dce111c218843310d213342718af90736150c547838507462e84290867d040e16fc4fe86190931081e8c78f4b215e0b341038a9287470e8c85681d71ff90e8e2df89fd05421bac4a080ab1162332c43e83a318c90e1631783850b8e44a48bc86bd22d9171e1098ba10cfa45bc2df8498873718bc2e386c503ae3ca4796839b1e551b1677a8ef10c7e3bba2e3cf0d1e1218fc783451d81024d241b641f9877605743b18765117e098c40f862f0a56092c02a85070a3a07e407c8a8f19ee33640f18cea8a3b215c43581110a862a3c3018875042612645498a511511139636283d6888f10c429c42e9882a067c20942e788e215b2139c31709ea034208ec517088e0472106c20f0a9908265c482e916ed05761de805511b2064413984e502ba08063888e9682bb0ef41dd88d904e60b9c02a819102f6139428e859f04c60e5c1008e6d055208240ae87c50ff20b841718c5f0d7a0a5c73c420980aa098c46c8191077a0eec13982e709ca05ec28e82011cea39b40a081490412083473b87852bde0db48db8e4d0c96232a100c2e700aa06440bd851d0b3e171c02a851d0b3e0e5c0ed8ebf05520804189815d0f8a20241b9810f022238dc03d802b0246017a28ece651cb6076c72a44e5877a0eec46c827305ce05ec0c881930282098c02a84e50a3a076c389873101d6221c82288e1010a00ac4758efa910f10bc049904a8e6301540ed802d110e1cc447488e12305221e3988093085e4622398c397110d1c4e0ed902f22620804398842f012644ea28ec4e5077a0eec46c827305ce05ec28e9127223e40ac1008c49237244843e4842f108e571c891451d84e623641de83bb05ce05ec0a0826301d61c4c28e903311c202140158ef911d70db403d451d82f609cc81c88d9077a0eec1738191085e147481a471381d60e5c01688e10e26017c217809322951c4e1cb805f2291139613988d9077a0eec173817b0282139483d900b11d6037c38990770c9622fc1b694828e2741cc217907518921c4c106907d2bde3c02475c02d012641dc21788e120e9139613988d9077a0eec17380eb09ca00b44768093212a10bc84988e18802553c011961089cb09cc46c80eb077a0eec173817b03224054272900f085e404428ec64b236e004a272c4012a9e1e3c049808510ce404477b8a652bde405a173c17b0322064c02a8397112609d4173901320f21534106820f1e1242b4af788ea85cf0e5c1739125110e40da173c055072e076c89e888720a109d67698eaf03b639ca139c191032623640a4826307760ef413982750a3a3a7c7578ebd1ce60c4c10084310866393420b84e511c20b9a28ec2730326236428e843111d7024c85148878402153228ec27303260eec28e84310126461a28ec27504e606440c988d904c60eec1de82010a39153601680eb05520b842a6815a8a3b46dc27284310126458489c831313e909d6139817b0322064c731843101264122139c17b0322064c46c814102920eec13982751cb6397472a8313086210cc72684171cbe0fec27291b706da221a13ac27504e605ec0c8819311b205040a482630776147473684310866393420b8e6f07f646dc1b68499041239dc0a885490ec21d8ca068e788b8f3aa4154820102ba1f143fc839705c20b8c14486bd052e3ad228ec2730322064c0a08263077610cc2e38ea9040210c420b851d236e0db424c45c784e6064446c814904c60eec2e384311c9a0fec75c831304021394470c469170d171e2188191032623640a082630776015420b84e5236e0db424c81b1110d12664fc8123150d0b9e154831304022db41748b7e84eb09cc0bd8191032623640a4826307760ef474c8e971cd239641898201086210cc72684171d360fec2728b7e84e70b9c13983bb077a09d413988d9077a10c4049907684eb10c42198093226609d4897438b88060e2c89942e784e605ec1de8431012640b2139c0eb07760e5c218843304e600b402f85c705ce1acc35e84988b8f1fdc409954f012645fa24cc431077612642a48093231512662198431077612648c2918b009a465224cc083085610cc218859102f606440a0826307761262139c083085610cc21880eb0b2205ec0c8814104c60eec1cb827311d60b9c35986bd11c2126638e82970b8e2be45de836d093215acb16889e91d71fdc409954f0126410a470d055208e013482642738862064c0c88433082e16440bd88d907760ef42f481510a921d843b1871911d62fa413991b726be47fc35e88e1208123b6016839700bf3554154805e84eb0804624404d8c7e0132139c2cb04e609d42b648eb82820db21c2d153070a447a474d13101d63afa46cc26307762362472c97f0f961b8a46cc1c72b56040c9f942b188c611a415848d780aa180c40f8ac30a72048c2778a4091ab023443548d38e06234c10f81e32251234e381821f1f9d01de1f58077089d233605e930889cb139490048cba90622fe298808e916b3fcc0f191a0915f570428d4743897a12e423f8742913f12cc25b804690af215c474486b9de621ac0f1889e9037206c45781db03c6)) (q (ReplayFast.packedGroup 6 0x564138950d0ade10243018709180e1292204c5071b150e660c0817f073105660ac856900aa0f061a1847927ba0a4c2cb847d052e09c414681930a2e02dc1de83c10932362a1e0c1e10a0d05660ac83a5832e15a20acc569068610cc0ac4271897211e4257834313e6145c2e8847a82b311fc271815904e212ec25e83a5038e50b4550884328150e960c987a300a9056602a84e3051612f41a184790ad24f748f4840908fe11f4141859707e2050428884bb100a060434f85d10326176c437854902b2145c23d8321016e0ef441c83c1074a316a1e0c3c1117e1d9a28bc4330f45056623c8d051b2634c465c8983027600b400f805114c6284446e8a530f0e36c433f867b0552210428b8d7d02b20de450245498a9235d22b4c343028214722a4cda703c210cc6da451d88fe12bc2178bcb0039145e5f282dd1465138e02a84e30686050423f84bb095e145c28381e11b4e366c2178dc3003a194c5ed8bcb030212941538d348a2f10cc1a145078686092c2cb814108fa11fc25d84af1b6a368c3d1842f003a2f6c5e58181016e34fc41c857289c70d0c2888479097212ec25e84af09c6201428389f31a6e05ec3928db51b46160416884a31a7d141e1a184e30866362a271c0550932133669b81910731128e1538c0289330d0c2fe8597028211f423f84bb095e1e8c2178d83003a2f6c5e58181016e2fcc3748d8e829b053466a4447897612f416884af0dc637f46d78d9f1a7237dc38482a70d7a300a20ccdb3054e34f2203c5b9293d0ef607a8dcb1af226146e8863b00250d0e135829100aa0a5c1de84730282144425784070e4a187422384190bae535c1a187711c42376c0f08d96883312bc1de8291080e050430e80bd0a220a5c392844708e612e425d84bd08321b8c4cd840d29ae28b2223c193299d101e21883bd897212bc20a8199082504fe09d813d027e40221ddcd291a56146a051c0a701460a72169c2d31b8a370c92043b1807a00021d1c77b094219547df439b9a5207746cb4385939604ac51d40e581ca0e1414440e581ca0a221c2cb2503a63dc40758e3a81cb2c9407280e703a639fa1b3cf7503a63db2197c3bf007a0f0a191cf8722ce4594576915685a7099c9208d8503a63572133c00b03a6360a106c4ff0355081e0e983151ae507e61ac800081630bec14c4041807a015402081f90e3a10c42508433259217ac8a3854903a232dc41a820704ce2be49f480b123a60832133c04103f200f438e8055259217ac0e88cb7106a081c21884a10a921d94369820d9f7e0474a4142078e3a10cc3f788e315f1047632c863f023907e601e805505f601040e88cb7077e0a8441a85190e3207c4a748325053504763ee811d21c107c65de87190ccd04760eb8fc282370c94191866680830bbc01ec11d03e2046c020852d03f2057413183bb077a0154106820700f653c4995803d07d606a420f92b10b4e2c2c42b86c7086a2cac203929d04cd081e103841f2ae217a41c2420d87764724263811d0082098c1b692b10abe1594315411d80820eec10682d301fe047429142d3841a015413181f1023601040fc815d07760ef421888570d8e2cac927810b0202522c1838267a6ca04ac09889d906ce270a106c1f107760ef428c810d041a1d342b28af10e2e19ba106c26303e2046c02081f902ba0eec1de8735041a1c6438b829b00aa215c5958af10de6146408693c7014a128ca41936504ce25ac30e958100c604ac09889d918c2270a133c6f505cd083628c810d00aa07c408d81f907760ef410685650ac217ac3b3826705a64f1c05286ab241a0072169c15d077a0a6a133c519021a0a3c242826684e715a437e420d83e205741de820c84cf520c4eb826726c908361d8866f053507c608d80410a5a07e40ae826307760ef402a953903e20cbc5f48103240219d428885150df61d3405282d3070a0834ac0801c841b1d9c22b80a50e9a092c39a861512d618ac3e887790b66215c435820d02220074139856d0e52520c4eb84cd19ba22043f093d515310e16227845107d218aa169d4f1265608363b386cb0351046e1dd814506da015413191f3008214b40e3810307764d6c0e585590aa21b9c9c081f902ba0ef41cb948d023653c40d480f92aa60f5490085d9051e1d84a4189d70c0615bc6da8de71c32083466942139fc6075c84a4041877a0eec1318041042618bc0fc815d00aa0b4c28b85190216040415086cd0e3a1a5c34585fb0ad90b4e04181f1021a0e1438c871d113220d457886ad097a0b4c2ae43858a3a141c43583852b5e023440d8475120618721c2c85710d64ad4415421391a2071a103c8d51035010602081f902ba098c1dd83bd0ece081c10984f501a21392109c0550a3a141c31789d70c060e1421784750bae13c4a678213028a071c00e865d014a56aa109c85710d6084c43a438580aa18bc1c2839b10ea11ac5d5439b828a4ccc0e381cb15ca56ac90081030aa21f2c14788050c150e1640d8e031c0203e2103c1f904c60eec471851d115901060fc815d04c60eec37384310ece147402088e311590106283862f00aa01045d58207070a01b66118a8b00da2b1a020c0550c5e0e6c020846b22c90106317846b1e56452c0208446873718bc1cd846b0746075c7778fe30416111e088946087473c1c84a82138222084ca2f882a8737) (q (ReplayFast.packedGroup 6 0x51c18382fb007a0efc07f8103003a1c4c1469591086210ac0b5837d00ee039414142cfa8de06aa072c5610ab6059c01e83bf069617f402a87350c5251bc0d585bb059e034c0728a4514b6097454e42cf807a015439a94a901ca004c12e846b116619920b5c1c905f600f41e783bf0516029c0a3830701fe040c00e85190a1a144c1469591086210cc215859107fe1cbc0b583230c5e02041678903083a147c26d84cf2b29147e02a89d72906147c9b2432387d6112c22785e90c56169c01a81aa859f034c01e80550102240c3178bab083a0d6419182cf21c110763b0878d09ee4ddcabc43ff85f600f41e783bf01fe040c1ca43cfa7e607221dcd245102a057c69c8d0124be3512195c00b07fe074c1d54305860a0cac0e985fa86573c7478984871dbd0c167828f0f090e3b72143c0a706560c1407c94710505072601e805503920a1c1dc86c9150219c407c828f021a0c14a3886cc877319c401e871d0b1a1c4c658810d083a4b02143c1c900820a3c9c441c9828e00f402a83cf039232dc02081d101fe199c1b6867507721cc20e4c3cf0bde00f47628279050e072239fcb131d891cc61bd837f279107261df832103924f22389c32b1d890f3e17d83ce850f0a1c900810d039a158418243cf807a0bbc1e7803d05de21240e6856128e24f2207ec4b908fa03f21b7c72900b50d5e1b7835701a51c4609a8ad8879b460c2008ebe85f30be41e641638792058a310c7630c411ba6081884a8dcb175c3b74455820e0e1c13b845506691ab62958bb0893312f424c438387064424885863921f9090601a8039048206ec12342d58e5e0b520d6c75b0d5a1cd40d6927b104d06b63ad86ad0e6a037c09788610a76208402781ad0d7714ec29593890a7a21ec3a48055086212bcafc8b450dca1c9a356c0550d761acc3ad88790eb21cfc39a853b104249ec3568a351ace013c0918abd27121d24372c2970add1b1617582828d7721e439a86b315ea1d6a356c6b30eb61cd439943dfa12639b4200909686030c041ef46979bc637ac31a8de687bf593c1ef441983ae36f21efc0bd09de0f7a206c141028a0bba03cc0550d2e2d2c2e38b4b0832098c03c840d0d5a04c446286b986da089c0f946ad81a6311430b8c56881b04bc0098135148a185c52d407980f24ce4263840c8d2f098c6a646859fce3cec8c99183166640fa2e5c88b0b9607840ee8ff48cff32046238469187119be44294b10039182e49d8c0c8bf73ccc79484871dc10e2607f83888b8f21d426681db03c63eca2c0c6f72b8115ce049881a8adf25d445381e303ae39d22b6d20102064e5ca2c45338a66318a2b4c0ed1a52078c7104549851e042c199451da072422c797962922d5143e7968ef90f0a141e6248f2889f7476c3928589071e1bd40e6885682eb379c6de81e31a31050e0a18175063102fe762838f0b123fac05f81d72135084e762838f0b12084a271c433082513365a488748947447c89881e31f91126668c82d50b111066956822725490d8601e8264869b10641a68ab906c22f8a23dc61d113e21ea223d16b1892456a20cc34d18211026438840703b62b1485786bb2161101e203956922861ae489e4407880e46f435e91b0880f1afc35d91ae87ab15ac3c843c38d0a2f7a1e0c19f0dc90ef686c8e8121ba312480f43a58f961eba1ccc03500390d0e28987290ad50b9639f808e84d71a4457887ac829b144c24240f581d2205a078c26b01e2144c2888297051603d419b85ef068503d60bd80f50299057629c8a2c829b06440a084310e8612bc29c839903220f5428985110a1e28b4917852281eb0e9400584bb095e0e640c986e302f6064402a81590282144428784b902ba098c21882e507861c843a181512c5a5594001840503622ebc70440f181e20a2c13540f18a2603c4086805503260e6423c8159240a0504289851108fe0a5c392833702f64e0400e8191005602f41de80f51bf236d466986dd11c103d625d84af0dc611e40ac920501ea053422343bd897612f416885110e4a144c27d8cd11b4210645f68a10829b05341de84012a9e1e3c4338a651c4a1af46db43bd997e1af466a414d897612f416883bd197e32f4659814d09450ef6200885d0c0631e207acda71b82371c6ea8dd119861af431a885c81e301540c9839908f2056490284bb095e0e9400580f1052e1b8c07a81db1b82371c6ea83bd036206446618c4902f634d21dec39900aa0e9400581db1b4e064c6e386bd08f205649028dc1183a10040c88cc281eb12ec257839903261b8c2888725074a002c02a84791b4616046e58e1d062a30cc1a087051a16057471040f1874a002c0c9839908f20564902819101ea0ef46fc8db51a12368c7068cd3080203a40788315142d0ef602a81db01e10e960a0817b19c206443a140f183260e6423c8159240a12ec25e8da71b82366c6e3819102f603c4661898505a234d420082a714150e6628994428687144c28883370666086c0e54159874a0562138c4b90976101a0acc1590dfe0d0c02a83990a2e4cdc1a1805504e20e6428b8549097a55ac0ac8597028211f423f84af085e00745e58057078202dca8683bd0e12362c6848cd3107203a40094399868605040c9851c84e30a5c14584cd00aa0e640a0847f04e206ac02b801c84e30d0c2a484bb097a0e6414582d1052e) (ReplayFast.packedGroup 6 0xa2c2cd9205027e147c01e805502de03ac0b1c8a11d0104fe09f80550bfe15e401e839704ba081c80d816f0cf6058c0ed905720be0a9c1e4880c82c7416c85e8e8121c243640d882a7005a058a033c055008200f417d81eb01ca029c0ff94831b7e0154177935f0266066422c815529060efc20683590cbe1c9437a86f3260a183434f80b90b5216ac27b8625081a0974294864308ea221403341ff80aa00f402082fb03d60394053935f29060bbc2068397052e0a349009365021a15ac0ff825d042e437c83283152181085e12e802b05de085c12883e721ba10bc2df90d9070a238402b8e8084a306040cc841c842f0bbc10b818103320ffa10bc1db04ba00ac1f38489085e16fc82f838511c2015c733416f807a0154128816e83ff00f417d83bf00820bbc02a8c5f033207fc10b80e702de0784128c1db20b1085e1068f730c9a3e22106c1e103b63d9a0ffd10f01ce112ca6540a781ca07aca418041007a0bbc02a8761014e0a5c90089d70c060d646df40a7807a0104177840d0936029c2cb842f07ba139c2eb8bcb0e79029e02a803d00820bbc07281eb29061d844eb80a10936180c17d83bf06961cd412e90cf21be43bc1ac87010e160de471f8207014e120c14590c103fe0834098846b138a4d9c56b420da19e28344e882a70a9e05fc81241ffa90604ac0918a0d105a2dcc4ff82a7116201a430c821683d7238c01e804105de10340f5828d0f0107ae02081eb251e12120f5c0e50ecd028610680a082df015489387bb19bd049e4eb935f0cfa07ac4e7813106150396020803d05de03941488055008200f417780e5021650441458297117e1d8c3b2840d077e05bc2a9855b0ac602e42428209026609441c0837f024e2ad40d581ff1062509a128c25d04a2180c9ab4251a1be419486088b9062a2aaa105c1d31ce9082640f85d882df00f41df804105de03941458055052e042c45f87630eca14ac3d1840d02d60ab405c848502de148c0ff84ff00ce187440f9297006a02040d5800326ee094429b85290c061fec15890f883ff0efc177805504ba07fc78c8643220a437c83290c1219e06640bf8315041604cc81282a7041107fe02a860303fe000c3c941ff84ba0bbc0ff81db09b6419c0cc86350911153e74480eb219d148e0b7803d00820bbc0b592970c5d05be156803d077e01040728055021622fc3b1852b0f4610341bc816f047e17cc2aa86fd0b4e1e441f38f4d078a122432c808d1e3105be01e83bf06f2583c02080e50216015424280b9117e1d8c3b2852b0f4610340b7855902d21bf41228791110a4fdc29185290c06235c158854f14ce292430b90f88a9f048c5718acd09c22b9a294cf4d01263a22291c25d00a9147e0f081d50c7642320b7c03d077e0df4b07804105de015415687650a561e8c20685550d6205bc0c085b1048a3d24275842282df00f402080e5081a05bc30e42ad808200f40aa82ee81cb1d9401e804105de1034900810d271204042b582c1103e05ac94b82ad05f60efc07283950506154c2ad85610bb218a40b740e586fa0392156c041007a1d8c3b282fb05de1034160816b252e207c086856b24020efc9c4829d25fe0ab4a66854f0cda18a45ed816f0729136e1278eff049e021473344d98362443c83782a72029112e7b781d31ef1107685e90c5203e3dcc3278e8087ff07840ed900720b23d9c733864f20ad0f9e1e7848903c2076c3259060879f0f3c3298bd0879f458432690da878b025c86f42d3a1be45ac3209172826704cc1068ca309b222a2160c14f085e2582050d5750142441a106d57503c2074c85a40a7928a431c38480a183b641a2020c0a7079e0284106804102821e02106d1c701430b04050938901fe14bc1e78431007a015405c820d0ec20f14268837b000607cc1f3883103a20564005879703622ebc169420d81fe14bc1e784310856029c01e80550ece184438c8b7b03e2148c0e881590016000c1c0820d03622c2c2258baf059f099c6e1420da71202e40a082fb03e6187401a820c840f07aca538ad083d704ac526416f82ce0b3a050c03d079e010417d859100aa050416084310866029ca4181eb021a187414b80a103e2142c19b936502de081c12e8d7a82df09746a440a188fa14440058337027a02849b281b1036a0ffc437859b02de107418a81d31ae110766cd8dd51b8234d4334857f079249240b243ffa906184c3bc835905a637443238d7883d7010417d8149014e17f402a87350206042c14e86790e3a275c1ac870f114a1f6412e81ea85830f3c21880a7007a14ac3b287630582053c29c8d43095e0f9c020879705f617ac41a92fe87cf03fc294866729d22ef21e7ccb1007a50721b7c473256e535a191c4350a720f741f38a9b29ad0c163578bda81cb072414281c9051607240b5803d077e0b141bb88bf014e01549df80e504ba071c94b862f1742441483381db21c103960e4816b051a22fc29580a7007a01540e387a3103e4a5c04080e5060a14dc3be836f18bd05ae40f920481cb18bc040816b025a066404092fb038e481462f877d0609029e0e4803d00aa17f4146828b05f610cc2189591079e029c389810301fe0efc1a580e50eca22fc3b185391a86054425a84b7050650045f0808102d60c142a18a8f09fa20aa0b5cba104ba43e40468f1a81cb072414583cf014e))))) (q (q (q (ReplayFast.packedGroup 6 0x97422094c682bb04bc09188c3157a057455c405f945a0e9c02f82e305c2048c4618abd02bb2adc2708ab280bf0e9c3fa87f7248e1ffc0ad834700be039c0918f5f1ec63d9431d8ab680bf1cd439689c90026289c51a86070e19011602287f50fee491c3cc815b1ec240ac819902901ce3012022c05f02ba437489280451f1105760ba815d2bc105d615b863506190576170812301ce532c55b864d1ee5017e87091291f1a01161d7844480830434081850d0a2603e40a2865d037656740f68ec5006a00e40159389048206440cd819f00ae010421784750a62017c7ab815d008a504c0af859f22d901163e087c50f6a1ec43fc880902ea05e40228fc72bce44920bccfd52bce4532022c3a1008905d679695e71dd505768189039206e40ac81d8ef9074205d202fc05f02ba3e7c0bc8fa082bb078c0f5902f1df63d8c1ce811101ce272202fc1ed02ba078c02f94130f821f143da87b10ff220240f5839d039244f489a81ff8052579a0f5cf91004a1a120e4c2a9008a0b840738ee280bf46b48c9914100be3e4a0aec1ed039205744698ffd1eba017c7f441c99fce3d6c7fd805f1f9905e67cb8f9b1f3a3b941d38175822218d455b415da8261f143d887f9101205747768edb1de23ba402fc39d01ce017a0aec15d1f96128c31a839d02222ada0aec3a7008a3d647f280e70c6a004a022c111055204dc55b8ab115660b8c2708374808304340818ec527121cdc21f8a2c806f051401f80410336067c022836d006e51f42188175095e05720bacec5086210ac01f8d5709ae1db201bc145007e0104022836d006e28b209fd213115d00de0a2803f008201141b681910a56207c02d803724265704a7384bb2a1216240ba4037903e016c01d8037008200fc132810b008a067c0c88185270205140e2813f02f216043b484d709da10bc31287eb0d9e16620bcc52b007e0ccc3c8853909da233c3b4413f838a051425784bb0a2214e407e854910a5011610d82648083042c0a2803f00820114356813f0d9202c403a8233084e107c0f985cb145a05ce40f84ab02c704bc33f413f852e066401f8041008a042c09f819502c601d428a84270e4a135a0b1c4af0976144437187250ed104fe0a2803f027e12f44cd85a2827f01d428a87250ed901d64ac88ae808b042c21584311d8a1b9c19083292bfa01d2020c145007e0db409f80450082016a09fc10b0dce071c8f9945901632a0436480f8808b00d401d8039028a0db41208247038a01142158431089e02c48a38628816310c4215810b007e1c6403ac97f02b90116022814506da00d41208039048e0714085803f15021b245168bb70c5201d42d386f715e501d63b4862909da1aa43944045828a0db41208057038a042c01f8199032a0a5c03a91db008a28b203ac28b27061e5a022c2c1240a05542b6853710761da2020c81f145900fe17d8055007e00f41df807506f2484c11a8233070207b402280b102fe066402095f12b82158406888cb025a10bc0938163298e09746c68f19204a441487794e70f2250847bc82870f82039c013813f2181058e02a816303c2193431d916c82c70efcaf88561072e11040b1848b220236248118f17050e042ca10843b1eee1f1415380e7164d058e21786351e36364481390f1005e539c3c8859f02be3dec14387c101ce009c21d813f8f324f4a093d47317de361c31a8d8e80eb00f41df80b100ea049c01f832727e1049e0e3803e80eb00fc0e3813f00aa00fc9998045016205fc0cc803d077e0104206832106f60ca419391db02aa504414e80b92be221cca78801d0bb600ac02b958111ca0f745728075024e14ac45f879128e62fac5f787fb1b1d01d6a8694e71bae01d40f08d94827f0114068c05309c902c601f803d077e0104af885f90bee034402a4045807e010401e804500aa1b2454081c9016203e40858cff0a3617dcaf8825e816301140e480b081cb2e7c90940d18d922a040e494e70531021e3019482808b0bec02240759a8237ec70f8d8d1b4a386c09d827d0b420f242bf8b54808b00f41df803f0082103402a80450b16021c99980d12be2071c8f98559064e0dec03a9419241648044bf82970c3a476c19189d7085e0dbc3b39483087211d430185df106609746c540d18bea485a043c03d077e0de41c0837d007e08cc022858b0b760d2caf895c10ab23b2403a9365008200f402a873500120d643b087252a6e4d7c1fc86790f3e1b0c446862d2472336c41640758eca0822022c045007a06aa022c181007e00f41df822d2666071c8f9832712fe00fc01e83bf045a011425d84c10065019e66981e11985011602a803d077e00fcaf8822d038e0c9ca08806506f60ddc43b855902f203440228b3f00860104086829723b61b8c0338127117e0fbc5f5947317de27842a18f1a80cf543407c8cfd19ae021c6ca403f827e00f417d83bf00ce03fc0728041081a4e240f9861d007a0bbc02a8297081a000c29787a300ea00fc0b1842f0f2206ac0aa8475256e1744306876682c700f402a8163049e14a20b1c03d00aa05cc053809302c505be01a83d6827f010401e8067081a07cc01a861d2711029e83081db21b5019e01e82fb077e039402082ef081a01540f59483014e4d7c0aa81ff01421164099936503020664033860313ae197c39286f50de64c1430686f10d3e) (ReplayFast.packedGroup 6 0x6601f8768801b006486f81bf005e006486f840d001a45cc224803127121d34048823f284e3ac2018c02f001a45cc224801921be4fdc028402f806200660069173003200f444791770a7a14c404795ef1e5e0214758819f04c60ccc8b540258602004a00cc00d22e64e048458019207204ec1258055004a3cbc046808504063ac40cf819b032209948b591271fba08a42cf8577229e482408883a105521f043e2880906e60dd418781b522360c740a387a111de2adc216883f0d4200bc39a866124e21caa017d177048206b2012c00d243a45ca00cc00d22e6061475880190d1e0dba00cc1850e9e3ac2006c00d22c6009400c80931d61009686f82b3001b003475880250122437a006c02521be06fc30a800d005e05041cc807b2aa64fdc22695da80f70344979402f801a0504017807b02de4bca03dc0250c2a00340cc82d322d6025481c90df00f6422c0fa83f10816456c2ba809c812b05fc006402f804a01ec006802f02fe40e2017cf2f21be422c0fa85e5001a18546e48dcd02ae1684903802f048a1f043e287c9033248a49128847101606548b582d30a12475c893861f061e10f42479175052e0a347c5911122360a9c04f831b072209b408785450cd602549fc851d09ba1afc98f923880f701540d7800d004a437c30a819922d60b4c2ce819502fe449c81c80af1e5e01ec8ba848f10be491c0fb8393229e4444190884280f700340d7819922d60654893817f207202bc797803501de07ec2ce82971f160a34888924302ca0a9c03d93f70f821f2411984372452202c8a788ab095a18141cf8369152d02be0fd859d001a05246e48dcd068a00bc3e087c50f9248a4423880b091e45d414b8f8b051a4444153809f0c0a09b42a2854b0cd625bca128acb0c3e1afc36083e1063e025441b87d503d1025607080ca804b003401281911d6100960128dcb1b9e01246ad8354804b422c00680191d62064c0bd9039040a10bc22340198322003600c802505de437c206800d012a08cc028803507324e3c1eb807d08da4bca04ac2ef1b96373c07c405181223ac2012c051004a003400c8615012a449c17d8264812b3f74217915b0b063ac401080eb04ca0e5c01e888f22ee3b2429882c7037a1ee43ef87b10c4204dc087808080a33f740128eb10042003400c81ed044640e4a2087c10f6a10bc1084025818a00640cd91270c2a0e140068fdd245e06148a790390eee1f0421787b503fe456a006c00d1d6200940cd8031878a458a012c019001a3ac489380351fba01447c5948b004a025405780312bd206f48ba858322b610449ee805b092203bc06680f28063003475880191fba3e2c01287b90f36532c1cc80311f1502be04a8fdd00a23e2c0128019001a3ac401a91630c2a45ac27c85770b3a579c3dc87bd05421e6c42385c507e20fec8ad859307ba016c077848101be026c05740959fba01447c58025291600640068eb122c618541cc809b06fe45ac27c85770b3a579c3dc87bd05421e6c42385c507e20fec979915b01be164c1ee8481015d0146893800d1d6201448b5839d0f660dfc0068eb1003200d430a818d01de40e404d80a522220a9c0cf90df06921f0404a922928d50e76028916b001a3ac4923818d2072449c00c82ab051e44441c9819f21bd0dfe0cf82ee85572bc45e3839880a300640068eb122c63f7430a85bb0aee167431f80950f7a211c2e185c5115201448ba4095806a3f740de802922b602f4292842925e60bbc98992fb00f2509a028c3f107f612548ad400da2c6025486f82ab001a373c00c821d1b96338430a93332c5a041c61b400d9fba061c81c802121160034075819d224d003610294410f8e1e242f2802d00a21174234800c85573f7401091630c2a45ac27c85770b3a100c9cf42119046456a0f3c94d006d006600c81bf21bd006600c8054818b067c8b540198c2a0dbc758824b1e5e3f746e48dcd03360dfc0c2819f224e458c27c903922d62ff401782110aee176c2f295ff1832422c0f384dd0d6e1af41fd83f7028a072c0e687d70f3a45d48ad8103018a0aac2c9801909490e1601e888f22ee067c298916b1ac6023a1bfc36f1d623f740cf916b030a15dc79790391fba10bc09c915a86df01241aacf2f010a3ac2199cd630caa18bc2379162864f06b42f04323807e0f1a092c12515910c2e65b81d110690b8e23e81d1028a17bc2aa42c19a52075c6ed42bf82160bd215bc4bf034606da158cff922d2075c85442ad8812101c35f81db158902762cf809d0b890a7601f8956850f58b420f808084fb040c0e3425fa00a078c8dd4251812615ba120c6ab243d08b649886570c89085e10b91b5236218ec88141218a5e03fc24e8120842f252488486350c9a442a104d0db11b64382103c5d30b3107262c6815c83830d545734179807e1cca0bacbcf038105762f786128227448c86581d320ed017e0c995b0808b545c726404180823aec8bf8401230d01060208eb908064602020c3fd022500de0a2803f006e197408693890a2614340818ec5039a15642b08041008a28b440f843f0e6e14dc39482bf0da21ac2022c037021a040c01f8041243607342a8850d0a2603e40a2865d037656740f68ec5006a00ec01c802b271228b440f843f0e6e0f7429b8729071e0a8ca6286ab0b621da437f928f0cf2011402f815d0026)) (q (ReplayFast.packedGroup 6 0x6d40df80d302fa06bc0f281e91302127c381832f06b6039c075856f030a0d64667800302de0d4c0cf81b108ca19247b7828f09b107a64c0849f0e062224150926706b6042c075856f055604641ac41e580aa034c0be81bf035e05cc0da803d03220004764835b18be0a5c1458d16837f05cc0da803d234637843938055090a043414b815382a609fa0dac03d02fa034c02a82ff16d206be65088b7034f180c006417d82fa06961318172830708b410b417d82fa071c02d817d088600f402a86b3038e10144c0417d838e05cc17d86b301a6015401e8193000205f4ab481830c920cf483d4183a27a076c83c417d83223b2402a803d0002064c17d818302fa10220c1c055007a00040c982fb0d7e1af40c184070337076c85c418383223b2401e800105f605f614b817d1bc204320bec05518be0d6a0bbc2ad2ad105ce01f8782828f051c0ed81d3219d05be5fc833f17a905b636f935f06b221c20b1c1e102f9055e10d832e8297140c0264147a0b2078483d40e19e32076c77f40df8c1a037c345872081bf18342ae8722809b016c0c98a3f02f6098c0c8803d04960bec02a814102920cbc1a58ec901be0e543df9649052e1c9c40c81f30bfa10c42198063082e03840f287d50fb6085402681a502622eac069404da16239ec850804d21510386317833d03622ebc82782052355037e0a0847101c24e6408680df0e5e0a346f08431182e0b442d7855c81c311c40aa8141052e0a2c30e83050e3d037e0a093990cba0a3452b84c50d45016e0a5814700b6130c01f8bd702ae183c308843104d6037c28987f102160404345948b0d9a19743fe83070e5e1abc1f684cb09ee1a7c02b948e81bf051c02d803f02ae0f1c02a816304d610ac21886110c1e03840a584c301be199c005833d02c9037e08680b9007e09ac19786f30e362bc414d8bfb01be1ff43a0941f02ee53c4b1687e50351058e0ab805b007e051c1e380e1065e052c261805506fa0e0400d86cd17f6042c38d86910cce2fdc0b2415780b600fc0a383c7029601548d189810e4e3784242810d02a70a3c38182631a5e129c0d28131024603ac06987450ade333c0cf81850eae119432484d88297051c02d80550a6208ec3b1853b058e21eca768a0f011e52e40bc80e108de09543938de10e06035408685c7051e18f423291d304c605b40cf87bf0ade186430d80eb1495051e17d805a81c300f43f486f70206038202dc0410d22016c308860f098610ac082871906060a840a594e6820b0c0c13540bf88fe04140f8407f82a6259419d8978808301043b7807f00b610ac02086110c1e130c02a875b0ef605941328bd71aae02fc17594ab05ce089c06f871b106a199c14c948b0ad61fcc16182c512060fb4265894d09ed037e17594ab05ce2f5c3908af105420a6c3fe801d0e5e02f4162890307da13dc312407f80b610cc2158041098601543ad877b04ca07b40b292f92bf61c6c06f819b0306067403f80011ffe428480c8c491cf5037e5fd8af1178e0e2203fc77b04ca07b40cd8183033a00047ff81d71fe23e8c6248e5280830104399805a8083016c38c804100f34e24218842b057d010602a80790082099407984a1060205ca020c05b0e3210c421582f500b610cc215843100fe01e438c871d0c1e130c02a8513106a0a8406f8147060215ac40f82eb02ce16241c78243033a066c02088c702ae084c8a5415782c651b20a3c5131aad01fe03c805b0c1e18a42d785b30ab618bc38c84c300aa10ac0d1807f097a144c0e8800b0452502c19a85890506106424c407f8986016c21587190346183c314855b0e3a20d4150829f1aae1b1203cc05b0e32183c261841f08de500403c8265161618ac3db855f02de068c1cc81a680f3107c02d87190e3a130c02a81a30ca247e490e830b01be221202dc2ef00b603340ab80790edd016e02d80798d22055c3af82ef0606099403c82a080b7055c3b7814700b60154177826500fe2d2c1b889710b8d016e0a3815700aa1b1c17784c30602207c33f881b0a6e109c6ab805b10d648bc90e93f710ae171c2b784a90b121e2c17586170e0603ac51a405b8d8e130c6ab82ef049602142b7819b00b61ca40d78857071e0b1414d82990e2e539a0d7c4a902221e2c55e8ab114a22ae20a3c2ef00aa21b4180826503da06bc39291db0de606d49fe80d12792207c1b8819b033a060c2ab856f08ca0f740a3833b025e23020dac1af0e4a1bcc37a805505de0c0412584fb05d652ac57887030f9a0c3407b82df036906be40f82ef04ca0c040d780ff01a21d2490791df06e106be18082ef049606bc09780f7036b04a444a41af86020c320abc05513023d3c3ad81ad0132055c009418d89e2173415d416f883e562a0b2c2c10015055e097853b002630f4091804f0d762ada0a3c00d026f2044624881c81e710c417740ef87d21d72076c50d195e0eea070cbe916f60de41bb828f2c91037e0a3829e8087568400b879504e22e041f684cb008616e206ac2290c5d01fe00a80d500fe034606a8227271d033640f846f083e5004a8a82cd0456550a065d1d3030e16a416840c58e261cfa057c39b01d9027e0a2807504661d0a04ac07b012a0ff473d81d31d19027603d809507f6440c0e990b0812b43cc0e990a080f743f40e990a880a303fc1ac403190c6407a017c3172891) (q (ReplayFast.packedGroup 6 0x5340ab4163816a26da06cc3e901b1032e03180cb029a055c1808824829b04d403140cb80c6032c0b1811980c60c040dc890e8197018c0b18301019604bc46440cb80c6058c1b6834b019611e40a640cb80c6058c9c480ab06021d2434e80ff0cf2181c90780b9052e0a3c0978a3901964c5ca70882e81970c0435980ff00c60b6c50594dd01b6032c08c84ff0351053607f852f2772053c38b879080c7000c0318157029a000c03181570262471c513416da6760f5a0a6c12b1561018e001806315620c040918a2680c7000c4b6836d069630f403181b909da3104621889b00aa545412e8603153a05320b2c33f0019018e001896d06da0d2c9c48c3f017205940018c430d3a30f44b6805506e2099412e8b8f03e6206430c934300c6053433f862f11622a7444890e124c6076c54f4165800606b461e406f8d220c0c0374163826a055e00181571876471c0948abe82af000c61d812f1475054e0a98135157d054e18088f4829b000c0a68c67060228dc0978c38829b000c09a8c388083000c392868b075a0a6402081470a3603e40769507043a240a0a3c003097a1b24132821d1541041600184770cfd03b608194ea81d3073417740d581fe07ba066c56b047901a608185628067000c3ad80330e6a041201fc003145900f600194568067000c3aa401b828e03a40d7400f85520a948144003807e0bec0018055007a00cc00d800f00d226046b4840480d30cbc001803300360c8c10d81cb0ab20ca40668145001e01a2066c03d006635a400d4033807a00cc6b48b450066000c02d4033807a000c0198055130221ec27684eb09de06fc3ef8087009e1d242b74033819a0cbc2958311006503360ab8322807b05e4007801b0006033402d842b00aa0cbc081941101aa0c94202803c81ab0cdc14d86f929690336658832e81030204024c0cd00923f82066c16329c50206008806d82c64422034c01b0206015420284210ac2154401e85ef1a6615a4425403d82ca03b428d400f864600f400780cd01aa10848a3801b09a257d42b3815d0206158c1e5897f1fa61b82007c3230036040c01e961704c601540349333028a003c1d880cd0006072c2a885f70f9625fc3d783c108ea493c0a6856906a2275c38386dd1b6901a6131803d019a006c00180550d8e585c08180692b524caca7880810352493c2e985cf0acd003e02a8003019a01b400d803d04c6003c3639617020601a4ad4932b29e2020414381a9249e2ad44b586f0801f006c131803d028a003c081883d039655c42a883a502a501b601e806d093e45a2036c00300aa206c13181cb0bee4e04999803d019a006cb0b8103107a198c1a7808f03c601b48d4408f9dde078c7a14069800601544c0886b092601a43a88adb06d6023a066c01b00061d846b487610c1e016c0a287e902ea12bc25880cd165203e20a9d5a7011e118c2348c6681ab57d430940cd86f200ca061c16d0019020e43882ad080e05dc041819a80db150c036873b1055000e001817280bf03847884003834a00fc0a080f1032205ec02f852b02f221ec29e84b3096e000c3c880cd07aa03fc9e240038186064c0c8805f02a603c40d2852b006605540c7817b0282146408682970516000a043cb990fcd000e28c810d007e21ec25a84b30a760b1c298808f02f23b2402a80cd01aa11ec2dc80810ace000c0438531011e00fc02a86332ad206fc02787de810f225c041808702de17c43ef8705009e1fec6198e77062a3a52043d4d1117203ac0f440838d7a102202fc01b007e073c3f480f1034a030c02f80830065017e061803f00aa006c0e7810306f6077c02f818f032603c44eb935f010e101c0aa80831779077e905801a839f040c9f841bf8a62023c0b7874b05ca31f20b7c8a318f105b68b8863522f5054e0aa80c302f6064c01f81411d26283c06f846f01aa2e020a5c51b0e362ef207acb7112c1030e17d832e80a3123426f8d0501ea35d2026c6cb18561fac2f3404983be003200dc04d003601240b9803d0322000476480f1010616440288054809b05cc01e82630295012617d832300363b1401e80c300aa006c0b2804d09860bec024832f02a6490407f81f882a7006c02a8d430fc64b24398816c8187013401e82630036015424f84c3009210143498353092606c4005805180a22ef2024c2fd018602f40e784f51199006e0df8173007a054c02a801b0282012417e83b7050a0db41ac82b526c901260b9801b032606fc01e815300aa01240f281911d9101260b78173003606fc01e8049032207d2024c173007a054c02a804900023b241ac416f865e05cc00d8193037e00f4125815302de01548e38aef00060794ab48191000207d40758013010a024c0fb833f1436289430c884c83ef299c6308a2283eb015400081e99cf6076c76b41e5880a0d440c886df052e317a00dc1bf02e600f40a9816f00aa260400d840e837f05cc01e921b26a6071a0bec17d001a3dac0ea8f72836b41c40ea90c4835f06bc1058e88835f076c0f08e6682fb08342254153807e2d9c01e8de102fa043402a803d0e4e468c14a8297017a054a0bec03d168905be0b7817d007e359a0bec17d01a601540d782ff064601540b780d302fa06bc17f921b065d05be0be80d300aa05cc01e81b5037e06bc0f281e90d1205bc636877f0a0105be02a8173007a) (ReplayFast.packedGroup 6 0xa9c33480b302b61f04409885b107e0f4c340859b07e21acc2ec40b3a03e416c0f682052bae4382018d01f20b6025c21780b3006208143f640b7815a025c206842f084e03e41318d5703da071408187910df202cc36580030032351a059c24f077902b62db80910d922a04177822f012e0bbc217837500c6073c2db901f005a2a04364800d081a02b408580090f2204fc07c8c85046631342c086f906b643943658018815b018c0278f73005a3edc01082ef001a55243d987b9248e1e6c05993d3015a431c85e809b0b0e19c405b90e10b4251040b081ed041e0a8c43f8fb886eb025c177842f016211cc0f68011062e0ef21b9ce8103aa39aa1b7c58104190dae84283fd210d0da66ab8ec486cb096412e81b286bf1604392435ba1c2435c2ee86370c610d5612c825d037d0c460b78d56849f0974127825900c20a640fc8091198633142188427001a16dc0ea8e6b04c6355c1548239060207a40918012855308340004263803e04fa117c0f9045e0022121c1ed04c9089e1ad81e082230d5402a8431001a180c13281ed031e0504113842f04c608a49c080d51176143c121808502223a5c1d081de84c7089c21882630019090e0a080f1031e09940f682a90a321bdc38b8741085e10c4006826503da063c0a083f3113e1b8ca67806303e604340f0828b048616fc5ed8229062222ea154c427085e10c40a08725052e0a340b78d570f2215ac1f98bdb05e20b0c45d422786aa015413281ed031e089c1158431085e003445d860106b63abc81b916d224a4564a2082a900461f043e288130ff20f4c02791d886b718d4759903b189245721aac05500120974218842f001a0bec1de8541190a00c217dc2fb21c219348b641cf9d02073c86e42eb8972138a170c20b041a1b4c68141ab9d5a02347174097812e06aa13ec3010415098e0f082438c6a3acc120c0851e61078675780851e59073e20090d88357436c0498e80812f025c0488eac81cf039c04b808b1e55039e86d808d1e21009e86d90dd07f6436200fc0ff236e0d540858103039a06ac0cb85bb236e09f4206856b02ce158401581ed0376040407f851903c2039c013801f1ee2073c7b9401f81ce007c12081cf2192407486894130f821e649e980b32176121c14684528483407c87094130f821e649e980b3217a0a3486341cf874e073c10b833f04824c1439180c90cf21a4439a82630486134c6f6823c804f3a0c7458e571c763a0473f9413004e0e9c3e087c50f321fe49e982e12c2a39f2073c2eb1c76039c73f42eb81d613220f0c1ab032e46dc0f08e4104ba004a0f0d1b70356065c0f0825d0512004a0d5c103236e09f4206856b02ce07b407f81ab05264a3c17542fb8c7618d486e42eb85d60d6c17d800886b7210c16882fb11760d5601f8353885e0d320b5c10301fe10341778155236e15ac0b582eb02a505ae08582ef032e060462f8355081a1cbc1778197021605f4286851301fe00fc21f881f02d6004c12e8357102e0284146835329be1aac9bb4357a1b2117c8774355820603fc0a942eb85d62f72030c41700c2018a1a9c28d27fd0d46120833f042d0d360a7816a86935004a8a82b32a410cae79280851d3107460e8851705160caa05fc52f017e0ce20b1d2ad254a4e240b181fe868b015c031433d81d6431219ac3e300c50cce16881cb1f710cbe29d8062864f13ac0314323abca018a190c38b22710c7e275841283eb090c09181f4863b02e4086400380060c9a03fc00300fd0c6e0018532862f000c372431180060d32185c0030cfd0c1e001860a860b000c1e141ad800606b217fc00308490bf600187a485f7000c37642f580063c2a064c00301910bc600188bc85db000c1ab42e780060d7a172c00306c9033e00180ce85b7000c4b842d3800648ba168c0030b110b36001865a858f000c2a342c580061cb2161c00307650b0600182ec8577000c31142b58006582a159c00324390ab600195768557000cacf42a58006540a14fc00328ed0a66001897884cb000c132429580062f92143c003188d0a0e0018a2884ff000c604427180062f7a136c003188909ae0018c0a84c7000c51542558006312a126c00318b509160018c548487000c5184241800628ca11fc003141108f60018a348477000c608422d80062f4a10bc003142908560018c0c8427000c4ad421180061daa106c0030ed9082e001876e8407000c63141ff80060e320fdc003172d07e60018b9483ef000c4fb41f580062ae20f4c003156d07960018aa283bf000c55d41cf800627220e5c003071d06fe0018c588367000c62741a7800631720d2c0031829062e0018c1282f3000c607417797020aea0b9c4f1134905be00183ac82af105c0314153800616241c781b2829b013c0314119903e018a06dc41f2626018a065c00309ad01e624280cb236d018e03c8063029a055c18087a68197014c2b54079819605340ab807900c60c0408c815300c605340ab830102de05e402a818b05b6282c9fe80db049a27e20b7c14d02ae05e40124119825e285a065c16f029a04640ab40798006018c0b7920b02f2004c3a386f702ee0bc4065807923b505be031812f000605cc031816f004a135c02a819b8c060d04218800c82f304bc0314177904a018a0a9c0630252054a0bac0550862069a0b9c16f0602018c0978a4082df)))) (q (q (ReplayFast.packedGroup 6 0x1afc1d481be824b100479b4115a3623b5c200919e8223428c8d081db22c100c60758030805b0444132852b0082115c016841f01b22edc08a805b01e205542b586b4822b087c10e8450805b00b4031846902220c04009804f04ca115c962804108ba322c14382df022a086c1b68124822b00b4031805b0326063c0c882011d3e0fec2198e9a822300b4085c06308d2119c07d407383260644033c00900ce09d403983fd03b6427a07ac33b001103ae34c9204808305040a2805a805b115c066805b028a1604016804101d6105c02b856b01ea0c7c20984b109e2199c1058d6681eb115c066805b028a00b4075841700ae15ac0208581097e0f9433381150f560d7a075c041019a016c2c08145033e17542e88265043603ac20a82b7036e108490980e505021552075c4b109d60c5cafc8b44808312bc25c82e8805b115c066805b028a10cc016847f028e0072016c457019a016c132821d043608642198d6706be10a49c095530b020514016819f0da6067415a94e700821f4a016c457005a14ac15a82ed0dae5222016c1a30fa6015c01640cd8282064c07584330b2e10a406683e50c1a0ada066c0eb0b2e06440bd81411536106c25b84eb00620a5c14680cd113e0acc0bb820b01bd03ae0c88193082d029e0538f4c80c30d2c03088ab05a1030e88b8e910802446201ec03d02521c42054c0c30151033e279806281870cec1a08c288153091419f821481273d1c04590fc810f0bbc2f585ed0ab215441718cb70a3501b607f816f012603e200ac0150d920bbc206816f01f201b40818087007e024e3d4838708aa1f3c3a6832d0151021e905806d85de0054364840d02de04fc07f804980f200fa00ac6c905de10340b7830101f2030c00a83710126033c01b8851010e012403690e4819f024c061816f05de1b2407c80090b6e0244596830300d9024e061840d02de0bbc36480f9002a0dc41808d67006e16dc04985cb084e541c6ab833280db000c00c806c8187103439e40b382d6043204bc103066d022673881db0111011620b8063116a02240f180448113239c8cb40739da60ff48ce406788060fec76181db1cdd018603082e5019d01863a98073019d01767488e99054e3972010c25321fd003e875840121e900260108009031e01748db80130512008414b800e80bb02cc02e80090042019c0c9806102f60444061400f80420a2c00780b3001a0174004802100ce064c0bd818f1d563acc74b8e5b1d5e3ad474783c90af609ec2ee863502761af4044400f80420a2c0048067032609940f6817b031e025c07580f505a622ec16580bd001e0e8411f40f58012019c0108193010a05ec085850703c102ce00480670042064c0b0405d80ce0024010819300c210c400480670042064c0308265045207b4af7938102f6003428780b31d5639ac72d8eaf0bc60174a0487c1244a204c0e1899d051a0a2c75a925f1c7902ce004802100ce064c030817b2bde09940f69381001a02142874097a24a4484624902a804300240108097044a099204bc0b3001200849c080f50ade0acc04b40f58b0a03d2059c06700c210c40338009048600849c0800d0ade04dc2324021801200840ad80b3043a09920adc0090042086413240b38012019c05980610042090c0d4815b0862061c0d5836f0416083436b87248357019c030800d060206ac009804f036906ae0338226830f00040c380c38be2030a0c3c3010026013c197415b80ce3aac7238eb31cb62ce471740b38042019c004818701663aac7238eb31cb600a42c18265043a0762059c0090042099410e824104ca087405980851dd502ce0c3826503da08740598431001a042ca208d610f81042e0428ef88043019c0ad81ab02163acc8ae8583004210c40e79164821706ac0ad8067021606f40b041d9a57238ba0dec0671d5600a42c18009033a061c74b8e5b257206f471787b305a6491c3bb8ea8839f0ff438a410b80ce073c030815b001207642c18265030e07b40498021021640d20ecc09322ad073e21881ab82b6019c004800d0ade13340ec81ab21220d8404b81ed004200342be8223021620420d5c735093e06ac1b583228357003431b849f035606d623980628357013c012415b9c8e3f7c0ad809702b606ac0048e47030e204413281ed033a1c0c1698857074215320d5c0671fae056c006857b1f52391c00484650802167431a96251f32299442f922d108a179413282bb03da088c11084a50c3e21ac42b83630a11056e0ad8e4682c310c4030415b812610c47ec413d8b06526a085d49b288103d602d8778816f0da499b4067801209942178067043a06ac059c093010a3caa033c067015b10bc21985730add019e21780b325f602b4033820b0d220aa2059c0ad240a0d4c03386990d2a0842056c0010a7603d49024097810a21aa033c43300120aa4018c7270b2e063c0c987250dea082c0b9883a805b007444f8b0e80471d0c3044009812e10c40048031015a05bc01680230302019c0e7806321b2003486e85711d02025c347847321c20becaa78001041616743c786b30b81019e2178096806302b40b7802d0046060404b842f049d00b66bc809100cd008e0568097001a02dc1b98009085e024486c905b203e0f242bd8023027a178c0168031032e162c0b581b5067a46dc0868013052e0a2c30190e3217a) (ReplayFast.packedGroup 6 0x3df4ae780708047006c02d8431086610ac011802d0082002c0bf816f032a06640318047004e01bc875811320c2408487a85750b3e01d402e80791e2a48243e0881300f61c6438e883521f6497c1b3407b805a1eb40d6809c80f310cc016801b00b606640318431008e009c0b781950c2201041cc92f301460c04019809c80bb00b402e96291e2901d601686bf0d7a01ec38e90fa80df018c00d846908ba119c07d830108ee041419d8c20808f00b400d843104b2097402e8047055a0c04082405d80360264979404781ce074c0458f068017066425c81590016266c2278063003e09640e9830b1b85007e2898511003d008e00d8199005a1bdc0818097062248f4146815903a2018c1b2801f9afe360c1fd848a8037008c023871d0e32007c3af852b00360024016805b086210cc21586e71d8a017424b806f00c653fc06c8d57057e01d4234830b08ba09641d58c7e80eb360c0ee8d1c80df011c21892fb003d011e00d80ec8047006c01680230e46160417740238e66007e00d802d0066007c3bd8b45010202bc4328260803f006c016801f0046183c020805b0c2210c4219842b0dce0174105804702de173c18c40478206007a011c01b005a0bbc54086c9003e1bdc07c829d1aae040c137842700b9007e00d802d002a006c762805a8037008c219843100361c7438c816f003e0504004802d00f2011c41a806f000e0d9c03a8063009e004c12e90fb102e43aa03ac16f0046006c38c801f0862011c33380ff028201e403a406f82de008c00d8719003e10c4023866701fe050403c806f00c601d697d803e80df11a40214047801200b4257815904ce14e40854023803e00b401182970165008e00f802d001206bc04887250de61bd4016801f0142006c0a086ff0046018c34f8047272e0d5c239820b0d664754038829102f9011e00d81410b2e10bc306818d25f6082a011c3f100460324902402387e21c9437986f5251e007c0168009035e1e8c0b7801b02824e5c1ab84010912162c36585d9041616a429b808501c233343a0401f8b0200b40118725052e007c086402382de160400d8141001200b437f85910bde1b9c762871d086610ac05b950b03da0c3c05f810300ea039418c84bd0972050c015859b008e027c1559459050a0ee4400834704b201446c9401b828200b400d8b451ace1b9c2c0842b0fd2040c22a940f038a05bc14687ab019a0aac011401b828200b40aa801b00660b5c21884330c1e037c04a855b00c61a7c20b401b828201bc3998009005a1c9c16b8297052606b40be80990036004a07bc16f04c503b6016801481d71bdc8ed828d012d039603a801c812b025400440238b5a169c01140cd805a17bc37385810e421eac0b48ba4801f105c03180cd01ca003c74240e587f6100c74140cd882e0334031405d882e018c00480e500ba03ac1fe8e8703ba393a075c5b521d9039620b80630012035407284030a6a003a072c5a5001103561fd84010009033687a8e8707fa43b2061c297100d01d60b7847f021201d413b40a388fe1c7405181f080bb3fcc0ee90f4808b12847df83fb004e2e0c7dd404380260c3409181e8806303dc0fa402d806205142c0802d084e10c46b383610432087402281a30086007425c81e70e850116217852b097e14b415a8475053a473401b8954808700c401684311ace0d8410e84270b02086c090821906be10bc9c081450f22068c6ab87d329ce19bc0e685590ac2010c0dc830108e600dc03191d300120fcca8482f101da01140c7832b00ba38c40928f3880bb0e9c042805d06090116004833103c607aa021c43900ae49ac14e9392805b00c42c0802d0086359c5a281030a7a00cc7048e0b0ccd010e0188265043a086c10c85812702051401680430bde1844219842b1d8a1c740819235079601141a780c3018a03f40cf8742818733cc6fa8d3b1c0e37fc09c404581e20c42021c03104ca086c1af8043019a0a3407580e50869010e0188265043a00b4022819f00860022022c0c30062099410d8145043a03542c0802d04fa00fc0228429057e207c900814f0e6d011601b80450011030e018869106bd010e0028085011d00c6021802d0062016c0c98191019a018c0618111011221b490240c380620c04021805b019a018c01681910292393402780090026063c0c981b904961bfc2198321035a01fc1a483a705fa08f452882c480ff4694200919a8063010c016805b03260644066806300fe044401880898112002203fc02d032205247268085019a018c0c98041086638cc8db82d306da00fa021c431085e010a030c0850add010e02d80430e4a1bd403f91db251e063c0c88193028209940aa860d00c2082c8ea87eb01de11d2030c191032605041328537021a577405c828b00c60dc40c88009031e064c03080c307be224c0ed83cc8187063c0c9822903961abc97b84c70581010e0c7817b0322064c078814100fe099438b82970b2a0a340b78691012e1e4410584730ad603fc180806300c2317c00980c305a608a416183f30085030e00483df0186224c18a85bf144101fe6f0872700fe00cc09b407f827610bc03f413b8322016a03fc7271bc201fc09bd3f1130101fe004830103721c8c37a8727035a004c03f87ab026e064c2e8814d0add04de09b804f00c613acaee4137801209d42b7818f0402)) (q (ReplayFast.packedGroup 6 0x48d43c884bb051e213a028c051004a013c009801b05e600f419f817480a3013c10c821f043a004c00d8431018210bc179803d0c06400c00d803d0c06467c2c18050807b00f418080e480a3006c90580e50c063d448298139233d013e13280b10282013c009825d08624ccc0298009003610bc43981c723e6040c0b780f9097a12ec0938d8b1b1e06040cb86030c6e35d46cb88032a1a014414591fb17e60e9c14a404f8862014c004801b0166013c1a08013016a076c07d846f0c5e278483340b58166004c00d80fb08de18bc4f0910481670974009404f80a602cc3d18009016a03ec2958301036a1e440278103016d02d6217835700a602cc004801b002603ec18081b508de013c20081f7050602dc02382570df61be4365800280a710c4058819901fa02ac00d8053036a0832029c431081a032c0298431081a03f405a810503e610c400d80e500260974301819b058e4412082c0712b02032e1eb93e2816b0e64a1380350b9202d406540fd81fa11bc31740fd90e610c407dc01b0066083416b40f389821e42058c0b101e50366193804300660362076c387020e2f040f740eb8db61b6429f40e98e524f8a064c93d0191039e638801281770c6c15e80ba80af017402b40d781ae082432c864722d903960c482f481c31fac00c40dfa4020092034c06900490366009821118e102562c7809481af08248b0864122c9034e231846b1489033e2348074806f00dc0ab40cba7c601c2064cf451e8218d47a1407b819e13a403d40899b06362c31c8d8e80cf019c04440638326064403d80630113022408840738036000a031c193032201cc0ab405780ae018a01bc469006d031e2c880a300a902ae0c1801280d7032c106404b868a1cf2020c12d0025009602a80250082004c06480c705ee006c01284ed0156062c0d282a50c061ce4035827f05fe11bc018833500f222741e8806f0cf209ac26a804a80d7006c0c581a50e72180c109825d153a0b241a5806b06da0792063c0c7004a04bc11640c78156031c151821303ca0db49c481ff019b02e41b840c9819202ac016818a81930324009404182620102064c0c70156084c11d81e5034a03fc02a860306da0d2c27e941104d5031e0918024815704bc0124099883e0322025c52126150096012804b06020102025c0250a6204d48e38306804b085c0258025042e012c04c846f005a032a04cca19013204645128617042e1d1c22d802d144602acac988b110fa096c02a40ab9182085c1a5835d06da271a04cc217009704d4020c21512f601048e38aa6808304a410a40138026012c012812f0025009e11c83872a71004e01380550026010414c81f3008203fc14c831d136d004e00981790036093419f81f904ca4e9a013c04100260a6407f830903e5004e02082b9094a0a6402080cd034e149c352809906da0c0443d938910a24ee41a58013064e02ac0df80270366031c1fa81fd0cf21fa41264099834e0a64020803301a604c400992ad17fe02641a581b3049a148426786eb251211840b68286819b0a64020810f0e6a237c009813101a60db411c834b03f2069c06681b909da49d41269301116220a4a8a81b5174e0a1a066c02d0031032619a844e81631b9c05840c380360d62047c08f1e5500be080802e8183097c8bd40bf8bfa0f9a05dc1c1040502de00d8350816706bc00440a9803602a2057c01b0391028e00d815c8143006c0a8409f80361e5a04ec01b0ef1025e00d87e2812b006c309409180361342046c01b228d022e00d8d428103006c4a3407f87e211d203dc3f107b9018e20d806280f3104c0314075882a018a038c46d00c501be1ec806280bb1744031405b87b6018a02cc5d500c5015e1f28062808713c4031401f803e0302020c0410602010a020c04b01a604ac0f4403780fe3b42018c5d700c500b600d8054801b0f3c006401b8082006c016801f081a05bc018875f006e340c36482ef05c21b5434386d70d9e1a341a180b1027e559c4254037808200c43af801f005a103400d81990d221c948ed836f006e0be40b18152806f007c018869100821d7c392836f003e03ac016801b008200c43af803f081a4e243a48297018613c442a8724806300b400f80150062006c016801f06be0a5c020840d0cba014c01b4031803e00b4177801b032a01041058057060200c400d83010ee5015e00d801f005a0bbc0cc804701d61034099829706024e240a994ab003a015c03185bf0085011e244800d21ba07548444041805a007c6f087230e4e1bd437b93f101d1009e252801305b20b740df402384ba49f200fc01b005a008c0a28ec5086210ac00f80271aae266c6c1808d19c5009e218942b1b0a0234672401f8036007c0cc80231d8a040c2c083cb085610c430885ef0dce0514016825903421a0c013852b282e0b9c3e140278036068412e8259020600b418c8d570b9e266c1da835501320b3200fc01b00463b140818581079610ac4bf84310c2217bc3738145003e096412e816f0632355c0d180ef05d6266c19c830b050e07a40358cf0803f008c7628103085616044bf8433086200b418882eb003e018a011c02d0036010402d8431086610ac005816f032a066430886ff00460fc402b80bb00b200742b5861d0146035c0a587ad0a7600cc013825904ba0d941aa82cd1f05009e87990d5221a) (q (ReplayFast.packedGroup 6 0xcc88191090c96024a002c25d000200b4001808d086610ac00780050dce002c01d8077002201e4a0a80d88023000c12e80010866003c0058039006a001437381ed005a4cdc23480231f7a43ac78a9021005204f4a04400b800609740008433001e001401693370122007423f800b08d24f8c3e180c5005d002e00285ef08660234000802d0006002c03c80d9190a0264314400b8002000c00285ef011a00b419a862900d6046401980e6800b000c12e80010866023400283a3008a12847df811d000e0cd4a0a4007800200b4001806100f2010c3b34005800609740008433001e10ac0458091011a00b404f80a10b2205bc00580e301ae037407f80b48003000402a819d000a065c00a400580aa0004016808d00da0014019820d033a065c3bd40058b0a0004016800301d600649e5832e800301540038013000a09940cf80f50012000418080b70232000c4414001800e067c004800501ea09940008193005a000c3b380a90da600c45ec82a1017a02da000c013000a004400f846b00aa02a4000401f802200cc00380050006007c7a3800304ca067c49e401f8006064c02a807f05610046001853c800f001c009800500aa000c29e825d000600cc00890fd08d602a2003c01f002600f402a804f000e11a408c400780da09740018006809f00f4009805500da007c12e8003009e001e2508f1503320214003404f805a004c3b384690061007e0168013053e00f402a806d0122007c00184af0972145c167899b019d007e01e858500aa024404e80050006007c08080ff009e4ac41f5801c809f00b403e8035016a002201fc49b0ecd00f602a801304ba0014001803d0162022400a819901c900f6009825d005a000c053846900620062002c01300aa0014234803d007e000c0278c850bea026493b404f80da00b40018031035a00641c1403f807a05142348265009e086c02e80590aaa014401f80ba807b11a401e80810f461034177858b02de0174034803f01b902060c9819f04a100f6234846308d600b4001808101b600f40cf811900eb0024643834104d900f62c28091011a014404b842b086611a4001804900d202e4043897f02de03340cc84b900e90016001805504ba00146c28d83007a128405381410b16022c04680dc807b015401e806d8b0a028a01ec14500aa097400180051b0600b487b860300da00f2002c003032600140768073056100160018265033e00140c9804f043a025c042808e81db00b4001806a80c30c9c03c400380060152012c061004903a6076802481cb0c3c07b40a9861e02a2013c027004902de18780b681bb1ba401240d196ea0092036c06d0049030e18780c2819b046c01240bba46a009205ccbe9004902c618781ba81570c3c0e6407f861e3382038c84f004901462b38024809f0714012404d866e0092024c103004900fe13c8024802f005c0708728803701f4211801701c1000e0018051086210340278021081a0122001c00300a210c4206804f0602006c0588021819a4e2200dc301036a0144218840d27c600d40f980030862004c0128053003600f2001c0510862013c0818021007e0664026852b036a11bc18093e302fe06540388013004e0c04295800300fd01c601a8051009e12ec038850528de0ca4123407f84ba4f8c06e807f01d1000e009825d003614dc276800280ff006c3d181271b1608d430180bb1af901360818051003600cc026801304ba08346cc8d970f2101c625d80f2809b014421880fb0a1614440198021007e0664081805108621034027801b0dde0ca402680710026083412e80ab21d2442411b82310a0a180c07682d50175013602780510862008401f832900361bbc0cc817f032a0b2c019801b0026083403f825d01561124874910901da180c05d403f80a210c400a40218862014400a805108621034027823902060144218840d009e0434010858b032e0a2c01f846f009a169c93b85f50ac50136009825d081a006c626804d0032000e00180b322110086010803fa41600fa010c431085e01440da801304ba006c01080b38c0600f2028c04f03da006c0098051028205ec0c88193085e10c403986b90172040c059810d052e0834004801b007a180c3398677233e312482940b98012006c01280b5867e00f2059c04f0036009c01e80510206043414b852b01e21e4437d81b500e610c421781910326063c009801b0c06045400c853702aa20ea058c0090036009407a833f03be048c05b406182820a2c2b140518862014400d80731302006402880731302006c10680510036013c0398981053e1b1c0da846f0a6e0c040598103016208ac282886b01d20182059c04f0026006c0128053007a03fc068879106e2159413940b180a2171c0278073130214dc237801b053e1b1c0098c4d004e040c01e810d0f22066c37c82db0d96187418180b902ce06a41cc82490e520c94367829a80e71cd4019885100e5014600d80510e6a00cc428800280a7180c0b2405180a610c400d8051053e013c00c80b1028a086c00d836d0032484c10f8013039a57042b0830302e24f2436682d10da61a5ca7340b18d561a9c36786d12791014e218801b00a2013c0a281c5003210bc02980e10d9e081a029c04f038a014400d821b053e00640a2820d060214dc02986f90d9614440da821901d22162029c103021a) (ReplayFast.packedGroup 5 0x2a800b0006024402580008007002c002811900020644039802d000608344c04003801600041a281450e7900060058005000e004c000802d0006055c02d8009001a087c05180730232083408b80c1101e18fc8d8400d8012002c0018001015a055a004c00b000600040ab806f00b600140038013005a063c0bd800d00e610cc08c80090ab6015c25a84b702e601ec5c080ef0ece1a6c114822b2942020c08f935d01a500260058119000600040ab800d0282016c0048007004246dc0618049004a037a006c00300160014003821d0132004c0168119001a118c2358074801b00140638007043e0874009800100060322005c005000e004c000800308d2002c0c8800d043a087c06380c8801b00140058191002611a4000802d000601cc00680672942165c1a6803f00c500360018005001606440098073000200b4219806b006d002e0098469000200b4001800b00e601ac8d2400b802611a40168003001601cc03582b08017001400381450006002c06a8185002616f423481ed005a01cc065802b001a00a441187b3248e057c035904e801b00b4001806b1ff1002e00984690016003c039800c801f0014003821f002600040019157002213e2006c01308d2002c007800c802317bc04a400f800a001c10f801308d200040168003086601ac08b400d800a001c0058219043608740f680031fda37cc6fa8f3f22fe410c0f19409232e1f042f780af015603149149199223a0abca1c400b8006206c2198fed213a075c8ab400784ca0016009825d000e11a40018005014e00b40008041016221cc64280e9016643da003c00300020014020802d001621cc64280b101d202cc00580030002001402080b1000e0124642809910e608d40328429081a003412e802d1b1a43dc6c5902521ce034423190c10a0a0abc16a8bf1068209c2005c0030002001402080070f46097405380470caa02fc884800b081a0bbc0b7800f0c5e419402d802d009217cc07d91ef0032141419380270b3616cc1818c3100e2005c00d902523e20a3400e805f2182026c90482a70f8248a4134400f80b600b40018099066a012413785f300a208340708627064e1dd2005c00304ba00140538463000202fc8328007085200340168053067606c4189825503f6439c19a8c94800f000c0008005001a097401693971256002c02380a705de02fc32a84632212001c25984c5066a003c029833b04a9003e000802d009a0a3414286e30031002e002800304ba00049cb8041081a21cc64280b1046a02ec005801d014a1972005c0030002003c01d8061000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37016 : (runProg 6 (evenMask 217) (s37016,get4 s37016 0) p37016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,Z7483,(R u1 Z3 1)⟩,⟨Z1159,(R Z4975 u120 120),Z1159,Z1159⟩,⟨Z1853,(R (R Z5704 u120 120) u127 127),Z1853,Z1853⟩,⟨Z2747,Z6658,Z2747,Z2747⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3831,Z7596,(R (R Z350 u69 69) u72 72)⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2155,(R Z5842 u127 127),Z2155,Z2155⟩,⟨(R Z2968 u26 26),(R Z6820 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4246,Z7679,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5444 u86 86),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2307 45),Z6178,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3165,Z7097,Z3165,Z3165⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4586 u127 127),Z7798,(R u84 Z1019 84)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6468,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z7253,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z7506,(R u1 Z38 1)⟩,⟨Z1179,Z5009,Z1179,Z1179⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5734 u120 120),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2810,Z6698,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7617,(R u65 Z434 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5257 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2212 43),Z5866,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3011 43),Z6844,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z776,(R (R Z4355 u86 86) u120 120),(R Z7734 u94 94),Z776⟩,⟨Z1503,(R (R Z5463 u86 86) u127 127),Z1503,Z1503⟩,⟨(R u45 Z2335 45),Z6334,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7125,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1035 84),Z4684,Z7833,(R u84 Z1035 84)⟩,⟨(R u16 Z1631 16),(R Z5555 u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,Z7408,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7544,(R u65 Z127 65)⟩,⟨Z1195,Z5027,Z1195,Z1195⟩,⟨Z2018,Z5759,Z2018,Z2018⟩,⟨Z2847,Z6760,Z2847,Z2847⟩⟩,⟨⟨(R u90 Z501 90),Z4078,Z7639,(R u90 Z501 90)⟩,⟨Z1397,(R Z5281 u120 120),Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R Z5993 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3072,Z6863,Z3072,Z3072⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4408 u120 120),Z7763,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1534,(R Z5488 u86 86),Z1534,Z1534⟩,⟨(R u49 Z2490 49),Z6388,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3270,Z7158,Z3270,Z3270⟩⟩,⟨⟨Z1067,(R Z4922 u86 86),Z1067,Z1067⟩,⟨(R Z1673 u94 94),Z5578,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2649,(R Z6574 u94 94),Z2649,Z2649⟩,⟨Z3500,Z7430,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,Z7572,(R u1 Z213 1)⟩,⟨(R Z1223 u20 20),(R (R Z5053 u120 120) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2058 8),(R Z5787 u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2864,Z6800,Z2864,Z2864⟩⟩,⟨⟨Z568,(R Z4120 u127 127),(R Z7657 u94 94),Z568⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5309 u120 120) u127 127),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2252 43),Z6120,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3101,(R Z7044 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z960 u20 20),Z4528,(R Z7782 u94 94),(R Z960 u20 20)⟩,⟨Z1584,(R (R (R Z5505 u86 86) u120 120) u127 127),Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3303,(R Z7206 u94 94),Z3303,Z3303⟩⟩,⟨⟨Z1110,(R Z4956 u86 86),Z1110,Z1110⟩,⟨(R u43 Z1789 43),(R Z5668 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2687 49),Z6608,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3546,(R Z7460 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3610,Z7490,(R u1 Z8 1)⟩,⟨Z1163,Z4992,Z1163,Z1163⟩,⟨Z1875,Z5710,Z1875,Z1875⟩,⟨(R Z2757 u38 38),Z6670,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u8 Z360 8),Z3849,(R Z7600 u94 94),(R u8 Z360 8)⟩,⟨(R u90 Z1337 90),Z5228,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2176,(R Z5846 u127 127),Z2176,Z2176⟩,⟨(R u90 Z2976 90),Z6825,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4324 u86 86),Z7684,(R u109 Z663 109)⟩,⟨(R u84 Z1457 84),(R Z5449 u86 86),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,Z7102,Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1023 84),Z4604,Z7804,(R u84 Z1023 84)⟩,⟨Z1615,Z5539,Z1615,Z1615⟩,⟨(R u113 Z2551 113),Z6476,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7260 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7513 u94 94),(R u1 Z45 1)⟩,⟨Z1183,Z5014,Z1183,Z1183⟩,⟨(R u102 (R u70 Z1976 70) 102),Z5745,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6708,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z455,Z3880,Z7622,Z455⟩,⟨Z1365,(R Z5264 u120 120),Z1365,Z1365⟩,⟨(R u43 Z2223 43),(R (R Z5870 u120 120) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),(R Z6848 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4362 u86 86),(R Z7738 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1507,(R Z5468 u86 86),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6346,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3220,(R Z7138 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4696 u120 120),Z7839,(R u84 Z1039 84)⟩,⟨Z1638,Z5566,Z1638,Z1638⟩,⟨(R u113 Z2603 113),(R Z6536 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7414 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7552,Z141⟩,⟨Z1200,Z5040,Z1200,Z1200⟩,⟨Z2032,Z5771,Z2032,Z2032⟩,⟨Z2851,Z6785,Z2851,Z2851⟩⟩,⟨⟨(R u43 Z531 43),Z4086,Z7645,(R u43 Z531 43)⟩,⟨Z1401,(R Z5294 u120 120),Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z6005,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3076,Z6869,Z3076,Z3076⟩⟩,⟨⟨Z883,Z4476,(R Z7769 u94 94),Z883⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5492 u86 86),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u49 Z2496 49),Z6404,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3274,Z7164,Z3274,Z3274⟩⟩,⟨⟨(R Z1090 u86 86),Z4927,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5582 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2653 u20 20),(R Z6585 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3506,Z7445,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3800,Z7576,(R u8 Z308 8)⟩,⟨(R Z1275 u26 26),(R Z5208 u86 86),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2068 8),(R Z5798 u120 120),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u49 Z2902 49),Z6808,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4206,Z7666,Z579⟩,⟨(R u90 Z1440 90),(R Z5419 u86 86),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2272 107),Z6132,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z7072,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z969 84),Z4544,(R Z7786 u94 94),(R u84 Z969 84)⟩,⟨Z1588,Z5521,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7217,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨(R Z1120 u6 6),(R Z4961 u86 86),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u107 Z1827 107),Z5675,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z6616,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3555,Z7465,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7495,(R u1 Z14 1)⟩,⟨Z1167,Z5000,Z1167,Z1167⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨(R u102 Z2777 102),Z6678,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3860,(R Z7604 u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1347 90),Z5233,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2195,(R Z5852 u127 127),Z2195,Z2195⟩,⟨(R u90 Z2985 90),Z6831,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4334 u86 86),(R Z7701 u94 94),(R u16 Z732 16)⟩,⟨Z1467,(R (R Z5453 u86 86) u127 127),Z1467,Z1467⟩,⟨(R u109 Z2323 109),Z6304,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3181,(R Z7109 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u84 Z1027 84),Z4652,Z7811,(R u84 Z1027 84)⟩,⟨(R Z1622 u127 127),Z5544,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2555 113),Z6484,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,Z7268,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,(R Z7531 u94 94),(R u1 Z102 1)⟩,⟨Z1187,Z5018,Z1187,Z1187⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z5749 u120 120) u127 127),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R (R Z2838 u120 120) u127 127),Z6740,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3884,Z7626,(R (R Z484 u14 14) u26 26)⟩,⟨Z1374,Z5268,Z1374,Z1374⟩,⟨(R u107 Z2227 107),Z5972,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u127 127),(R Z6852 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4384,Z7744,(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1514 u94 94),(R (R Z5472 u86 86) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨Z3236,(R Z7142 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z1044,(R Z4710 u120 120),Z7845,Z1044⟩,⟨(R u16 Z1644 16),Z5570,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2613 113),Z6546,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3472,Z7419,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3762,Z7557,(R Z165 u20 20)⟩,⟨Z1205,Z5044,Z1205,Z1205⟩,⟨Z2046,(R Z5779 u120 120),Z2046,Z2046⟩,⟨Z2855,Z6789,Z2855,Z2855⟩⟩,⟨⟨(R u107 Z547 107),Z4104,Z7649,(R u107 Z547 107)⟩,⟨Z1410,Z5298,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z6010,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3085,Z6873,Z3085,Z3085⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4498 u120 120),(R Z7773 u94 94),(R (R Z907 u20 20) u26 26)⟩,⟨Z1575,(R Z5496 u86 86),Z1575,Z1575⟩,⟨(R u113 Z2507 113),(R Z6414 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3278,Z7169,Z3278,Z3278⟩⟩,⟨⟨Z1096,Z4932,Z1096,Z1096⟩,⟨Z1731,(R Z5586 u127 127),Z1731,Z1731⟩,⟨(R u84 Z2664 84),(R Z6590 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3522,Z7451,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z326,Z3817,(R Z7588 u94 94),Z326⟩,⟨(R u90 Z1281 90),(R Z5213 u86 86),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2080,(R Z5807 u120 120),Z2080,Z2080⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4216,Z7670,(R Z613 u80 80)⟩,⟨(R u84 Z1444 84),(R Z5424 u86 86),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2276 107),Z6146,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3121 45),Z7077,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z979,Z4562,(R Z7790 u94 94),Z979⟩,⟨Z1592,Z5526,Z1592,Z1592⟩,⟨(R u49 Z2523 49),Z6450,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3316 u120 120),Z7228,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1150,(R (R Z4965 u86 86) u127 127),Z1150,Z1150⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨(R u113 Z2718 113),Z6628,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3574,Z7473,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7500,(R u65 Z27 65)⟩,⟨Z1175,Z5005,Z1175,Z1175⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨Z2796,Z6690,Z2796,Z2796⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3864,Z7608,(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5253,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2203 u110 110),(R (R Z5859 u120 120) u127 127),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u90 Z2991 90),Z6840,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4348 u86 86),Z7707,(R Z772 u80 80)⟩,⟨Z1475,(R Z5459 u86 86),Z1475,Z1475⟩,⟨(R u109 Z2327 109),Z6318,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3186,Z7114,Z3186,Z3186⟩⟩,⟨⟨(R u84 Z1031 84),Z4668,Z7821,(R u84 Z1031 84)⟩,⟨Z1626,(R Z5550 u127 127),Z1626,Z1626⟩,⟨Z2574,Z6492,Z2574,Z2574⟩,⟨Z3413,(R Z7402 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7535 u94 94),(R u65 Z117 65)⟩,⟨Z1191,Z5023,Z1191,Z1191⟩,⟨Z2006,Z5754,Z2006,Z2006⟩,⟨Z2843,Z6751,Z2843,Z2843⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4062 u86 86),Z7632,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1387,Z5274,Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z5982,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3063,Z6856,Z3063,Z3063⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4400,Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,(R (R Z5477 u86 86) u120 120),Z1518,Z1518⟩,⟨(R (R Z2483 u80 80) u110 110),Z6374,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3266,Z7147,Z3266,Z3266⟩⟩,⟨⟨Z1057,(R (R Z4720 u120 120) u127 127),Z7849,Z1057⟩,⟨Z1658,Z5574,Z1658,Z1658⟩,⟨Z2626,Z6560,Z2626,Z2626⟩,⟨Z3493,Z7426,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3767,Z7568,(R u84 Z187 84)⟩,⟨(R u8 Z1215 8),Z5049,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2054,(R Z5783 u120 120),Z2054,Z2054⟩,⟨Z2859,Z6796,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R Z4108 u120 120),(R Z7653 u94 94),(R u107 Z556 107)⟩,⟨Z1419,Z5305,Z1419,Z1419⟩,⟨(R u43 Z2248 43),Z6110,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3096,Z6883,Z3096,Z3096⟩⟩,⟨⟨Z954,(R Z4512 u127 127),(R Z7777 u94 94),Z954⟩,⟨Z1580,(R Z5501 u86 86),Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3282,Z7194,Z3282,Z3282⟩⟩,⟨⟨Z1102,(R Z4936 u127 127),Z1102,Z1102⟩,⟨(R u102 Z1768 102),Z5660,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2675 u120 120),(R Z6597 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3531,(R Z7455 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z346,Z3826,Z7592,Z346⟩,⟨(R u90 Z1287 90),(R (R Z5218 u86 86) u120 120),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5814,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z6816,Z2946,Z2946⟩⟩,⟨⟨(R Z617 u80 80),Z4236,Z7675,(R Z617 u80 80)⟩,⟨Z1449,(R Z5428 u86 86),Z1449,Z1449⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3150 109),(R Z7086 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z988,(R Z4574 u120 120),(R Z7794 u94 94),Z988⟩,⟨Z1600,Z5530,Z1600,Z1600⟩,⟨(R u49 Z2527 49),(R Z6458 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,Z7234,Z3323,Z3323⟩⟩,⟨⟨Z1154,Z4970,Z1154,Z1154⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z6638,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3585,Z7478,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,Z7485,(R u1 Z4 1)⟩,⟨Z1160,Z4976,Z1160,Z1160⟩,⟨Z1856,Z5705,Z1856,Z1856⟩,⟨Z2749,Z6660,Z2749,Z2749⟩⟩,⟨⟨(R Z352 u69 69),Z3842,(R Z7597 u94 94),(R Z352 u69 69)⟩,⟨Z1306,Z5224,Z1306,Z1306⟩,⟨Z2169,(R Z5843 u120 120),Z2169,Z2169⟩,⟨(R Z2971 u26 26),Z6822,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4248,Z7681,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5445 u86 86),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2308 45),Z6182,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3169,(R Z7098 u94 94),Z3169,Z3169⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4588 u127 127),Z7799,(R u84 Z1020 84)⟩,⟨Z1609,Z5536,Z1609,Z1609⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,Z7256,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7507,(R u1 Z39 1)⟩,⟨Z1180,Z5010,Z1180,Z1180⟩,⟨(R u102 Z1970 102),(R Z5737 u127 127),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2811,Z6700,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z437 65),Z3875,Z7618,(R u65 Z437 65)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z5867 u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3015 43),Z6845,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4356 u86 86) u120 120),(R Z7735 u94 94),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1504,(R Z5464 u86 86),Z1504,Z1504⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6336,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7128 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1036 84),Z4688,Z7834,(R u84 Z1036 84)⟩,⟨(R u16 Z1633 16),Z5556,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2590 49),Z6518,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3437,Z7410,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7546,(R u65 Z128 65)⟩,⟨Z1196,(R Z5028 u127 127),Z1196,Z1196⟩,⟨Z2020,(R Z5760 u127 127),Z2020,Z2020⟩,⟨Z2848,Z6780,Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4080,Z7640,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1398,Z5283,Z1398,Z1398⟩,⟨(R u107 Z2237 107),(R Z5994 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3073,Z6865,Z3073,Z3073⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4418 u127 127),Z7764,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5489 u86 86),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2491 49),Z6392,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3271,Z7159,Z3271,Z3271⟩⟩,⟨⟨Z1068,Z4923,Z1068,Z1068⟩,⟨(R (R Z1674 u80 80) u94 94),Z5579,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2650 u20 20),(R Z6578 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3501,Z7431,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z300,Z3795,Z7573,Z300⟩,⟨(R u84 Z1232 84),Z5054,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2059 8),(R Z5788 u127 127),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2865,Z6801,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z571 16),(R Z4194 u86 86),(R Z7658 u94 94),(R u16 Z571 16)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5310,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2269 107),Z6122,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3102,Z7049,Z3102,Z3102⟩⟩,⟨⟨Z962,Z4536,(R Z7783 u94 94),Z962⟩,⟨Z1585,(R Z5506 u86 86),Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3306,Z7211,Z3306,Z3306⟩⟩,⟨⟨Z1113,(R Z4957 u86 86),Z1113,Z1113⟩,⟨(R u107 Z1815 107),Z5669,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z6610,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3547,Z7462,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7491,(R u1 Z9 1)⟩,⟨Z1164,Z4993,Z1164,Z1164⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨(R Z2759 u38 38),Z6672,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3854,(R Z7601 u94 94),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1341 90),Z5230,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R Z5847 u120 120),Z2177,Z2177⟩,⟨(R u90 Z2979 90),Z6826,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4326 u86 86),Z7686,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1458,(R (R Z5450 u86 86) u120 120),Z1458,Z1458⟩,⟨(R u109 Z2320 109),Z6298,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3177,Z7103,Z3177,Z3177⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4608 u120 120),Z7806,(R u84 Z1024 84)⟩,⟨Z1619,Z5540,Z1619,Z1619⟩,⟨(R u113 Z2552 113),Z6478,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R Z7261 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7522 u94 94),Z88⟩,⟨Z1184,Z5015,Z1184,Z1184⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z5746 u127 127),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6712,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z3881,Z7623,Z459⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨(R u43 Z2224 43),(R (R Z5871 u120 120) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),(R Z6849 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4364 u86 86),(R Z7739 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1509,(R (R Z5469 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6348,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3232,(R Z7139 u94 94),Z3232,Z3232⟩⟩,⟨⟨(R u84 Z1040 84),Z4700,Z7841,(R u84 Z1040 84)⟩,⟨(R u16 Z1639 16),Z5567,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,Z7415,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3759,Z7553,(R u8 Z148 8)⟩,⟨Z1201,(R Z5041 u127 127),Z1201,Z1201⟩,⟨Z2035,Z5772,Z2035,Z2035⟩,⟨Z2852,Z6786,Z2852,Z2852⟩⟩,⟨⟨Z533,Z4088,Z7646,Z533⟩,⟨Z1407,Z5295,Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,Z6870,Z3077,Z3077⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4488,(R Z7770 u94 94),(R (R Z904 u20 20) u26 26)⟩,⟨Z1572,(R (R Z5493 u86 86) u127 127),Z1572,Z1572⟩,⟨(R u49 Z2499 49),Z6406,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3275,Z7165,Z3275,Z3275⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4928,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5583 u120 120) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u20 20),(R Z6586 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3517,Z7448,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3810,Z7577,(R u8 Z309 8)⟩,⟨(R Z1276 u26 26),(R Z5210 u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2069 8),Z5800,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u49 Z2908 49),(R Z6809 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4208,Z7667,(R u16 Z582 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5420 u86 86),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2273 107),(R Z6134 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3108 45),(R Z7073 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4552 u127 127),(R Z7787 u94 94),(R u84 Z970 84)⟩,⟨Z1589,Z5522,Z1589,Z1589⟩,⟨(R u113 Z2520 113),Z6442,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3313 u127 127),(R Z7218 u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R Z1121 u6 6),(R (R Z4962 u86 86) u120 120),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u107 Z1828 107),(R Z5676 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),Z6618,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3557,Z7467,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7496,(R u1 Z18 1)⟩,⟨Z1168,(R Z5001 u127 127),Z1168,Z1168⟩,⟨Z1884,Z5715,Z1884,Z1884⟩,⟨(R (R Z2782 u86 86) u120 120),Z6680,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3861,Z7605,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1348 90),(R Z5234 u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2197,(R Z5853 u120 120),Z2197,Z2197⟩,⟨(R u90 Z2987 90),Z6833,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z750,(R Z4336 u86 86),(R Z7702 u94 94),Z750⟩,⟨Z1468,(R Z5454 u86 86),Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z6312,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3182,Z7111,Z3182,Z3182⟩⟩,⟨⟨(R u84 Z1028 84),Z4656,Z7812,(R u84 Z1028 84)⟩,⟨(R Z1623 u127 127),Z5546,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2556 113),Z6486,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3395,Z7287,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R Z7532 u94 94),(R u1 Z104 1)⟩,⟨Z1188,Z5019,Z1188,Z1188⟩,⟨(R u102 (R u70 Z1988 70) 102),Z5750,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R Z2839 u127 127),Z6742,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3885,Z7627,(R (R Z485 u14 14) u26 26)⟩,⟨Z1377,Z5270,Z1377,Z1377⟩,⟨(R u107 Z2228 107),Z5974,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z6853 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z796 16),Z4386,Z7748,(R u16 Z796 16)⟩,⟨(R Z1515 u94 94),(R Z5474 u86 86),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u16 Z2455 16),Z6364,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3237,(R Z7143 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z1050,(R Z4712 u120 120),Z7846,Z1050⟩,⟨(R u16 Z1645 16),(R Z5571 u127 127),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2614 113),Z6550,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,Z7420,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3763,Z7563,(R u84 Z175 84)⟩,⟨(R u8 Z1209 8),Z5045,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2047,Z5780,Z2047,Z2047⟩,⟨Z2856,Z6792,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z548 107),(R Z4105 u120 120),Z7650,(R u107 Z548 107)⟩,⟨Z1411,(R Z5299 u120 120),Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z6014,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3089,Z6874,Z3089,Z3089⟩⟩,⟨⟨(R Z908 u26 26),(R Z4500 u120 120),(R Z7774 u94 94),(R Z908 u26 26)⟩,⟨Z1576,(R (R Z5498 u86 86) u127 127),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z6416 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3279,Z7170,Z3279,Z3279⟩⟩,⟨⟨Z1097,(R Z4933 u120 120),Z1097,Z1097⟩,⟨(R Z1754 u38 38),Z5653,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u84 Z2669 84),(R Z6592 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3525,Z7452,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z343,Z3818,Z7589,Z343⟩,⟨(R u90 Z1283 90),(R Z5215 u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u102 Z2086 102),(R Z5811 u120 120),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2934 113),Z6813,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4220,Z7672,(R Z614 u80 80)⟩,⟨Z1445,(R Z5425 u86 86),Z1445,Z1445⟩,⟨(R u107 Z2277 107),Z6148,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3137 109),Z7078,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z980,Z4564,(R Z7791 u94 94),Z980⟩,⟨Z1593,Z5527,Z1593,Z1593⟩,⟨(R u49 Z2524 49),Z6452,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7229 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1151,Z4967,Z1151,Z1151⟩,⟨Z1840,(R Z5694 u120 120),Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z6630,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3575,Z7474,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,Z7501,(R u65 Z32 65)⟩,⟨Z1176,Z5006,Z1176,Z1176⟩,⟨Z1888,(R Z5721 u120 120),Z1888,Z1888⟩,⟨Z2797,Z6692,Z2797,Z2797⟩⟩,⟨⟨Z406,Z3866,Z7611,Z406⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5254 u120 120),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2204 u110 110),(R Z5863 u120 120),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2993,Z6841,Z2993,Z2993⟩⟩,⟨⟨(R Z773 u80 80),(R Z4350 u86 86),Z7708,(R Z773 u80 80)⟩,⟨Z1477,(R (R Z5460 u86 86) u120 120),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),Z6320,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3189,Z7115,Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4672 u127 127),Z7822,(R u84 Z1032 84)⟩,⟨Z1627,Z5552,Z1627,Z1627⟩,⟨Z2575,(R Z6498 u94 94),Z2575,Z2575⟩,⟨Z3417,Z7403,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7536 u94 94),(R u65 Z118 65)⟩,⟨Z1192,Z5024,Z1192,Z1192⟩,⟨Z2012,Z5756,Z2012,Z2012⟩,⟨Z2844,Z6752,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z492 78),(R Z4064 u86 86),Z7633,(R u78 Z492 78)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z5984,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3065,Z6857,Z3065,Z3065⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4402,Z7755,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,(R Z5478 u86 86),Z1521,Z1521⟩,⟨(R (R Z2484 u80 80) u110 110),Z6380,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3267,Z7148,Z3267,Z3267⟩⟩,⟨⟨Z1063,Z4724,Z7850,Z1063⟩,⟨Z1660,Z5575,Z1660,Z1660⟩,⟨Z2628,Z6568,Z2628,Z2628⟩,⟨Z3495,Z7427,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3771,(R Z7569 u94 94),(R (R Z189 u66 66) u72 72)⟩,⟨Z1216,(R Z5050 u127 127),Z1216,Z1216⟩,⟨Z2055,(R Z5784 u120 120),Z2055,Z2055⟩,⟨Z2860,(R Z6797 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u107 Z557 107),Z4112,(R Z7654 u94 94),(R u107 Z557 107)⟩,⟨Z1420,(R Z5306 u127 127),Z1420,Z1420⟩,⟨(R u43 Z2249 43),Z6112,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3098,Z7038,Z3098,Z3098⟩⟩,⟨⟨(R Z957 u20 20),Z4514,(R Z7778 u94 94),(R Z957 u20 20)⟩,⟨Z1581,(R (R Z5502 u86 86) u127 127),Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3283,Z7198,Z3283,Z3283⟩⟩,⟨⟨Z1104,(R Z4952 u86 86),Z1104,Z1104⟩,⟨(R u102 Z1769 102),Z5661,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2681,(R Z6598 u94 94),Z2681,Z2681⟩,⟨Z3536,(R Z7456 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3828,Z7593,(R (R Z347 u69 69) u72 72)⟩,⟨(R u90 Z1290 90),(R Z5219 u86 86),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5815 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2949,Z6817,Z2949,Z2949⟩⟩,⟨⟨Z618,(R Z4238 u120 120),Z7676,Z618⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5429 u86 86),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2299 45),Z6160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),Z7091,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4576 u120 120),(R Z7795 u94 94),(R u84 Z1016 84)⟩,⟨Z1601,(R Z5531 u127 127),Z1601,Z1601⟩,⟨(R u49 Z2528 49),(R Z6460 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z7235,Z3324,Z3324⟩⟩,⟨⟨Z1155,Z4972,Z1155,Z1155⟩,⟨Z1849,(R Z5701 u127 127),Z1849,Z1849⟩,⟨Z2731,Z6640,Z2731,Z2731⟩,⟨Z3591,Z7479,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,Z7487,(R u1 Z5 1)⟩,⟨Z1161,Z4977,Z1161,Z1161⟩,⟨Z1862,(R Z5706 u127 127),Z1862,Z1862⟩,⟨(R Z2755 u38 38),Z6662,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3843,(R Z7598 u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1335 90),Z5225,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2174,Z5844,Z2174,Z2174⟩,⟨(R Z2972 u26 26),Z6823,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4252 u127 127),Z7682,(R u109 Z657 109)⟩,⟨(R u90 Z1455 90),(R Z5447 u86 86),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2309 45),Z6186,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3171,Z7100,Z3171,Z3171⟩⟩,⟨⟨(R u84 Z1021 84),Z4596,Z7801,(R u84 Z1021 84)⟩,⟨Z1610,Z5537,Z1610,Z1610⟩,⟨(R u113 Z2549 113),Z6472,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,(R Z7258 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7508,(R u1 Z43 1)⟩,⟨Z1181,(R Z5011 u127 127),Z1181,Z1181⟩,⟨(R u102 Z1972 102),(R Z5743 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2812,Z6702,Z2812,Z2812⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7619,(R u65 Z440 65)⟩,⟨Z1361,Z5259,Z1361,Z1361⟩,⟨(R u43 Z2214 43),(R Z5868 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3018 43),Z6846,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4358 u86 86),(R Z7736 u94 94),(R u16 Z783 16)⟩,⟨Z1505,(R Z5466 u86 86),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6340,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7129,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4692 u127 127),Z7836,(R u84 Z1037 84)⟩,⟨Z1636,Z5557,Z1636,Z1636⟩,⟨(R u49 Z2591 49),Z6520,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3439,Z7411,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7548,(R u65 Z130 65)⟩,⟨Z1197,Z5037,Z1197,Z1197⟩,⟨Z2021,Z5769,Z2021,Z2021⟩,⟨Z2849,Z6781,Z2849,Z2849⟩⟩,⟨⟨Z512,Z4082,(R Z7643 u94 94),Z512⟩,⟨Z1399,(R Z5284 u127 127),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z5996 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3074,Z6866,Z3074,Z3074⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4420 u127 127),Z7765,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1541 u26 26),(R (R Z5490 u86 86) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3272,Z7160,Z3272,Z3272⟩⟩,⟨⟨Z1083,Z4925,Z1083,Z1083⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5580 u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2651 u20 20),(R Z6580 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3503,Z7433,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u8 Z302 8),Z3797,Z7574,(R u8 Z302 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5055 u127 127),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2066,Z5796,Z2066,Z2066⟩,⟨Z2866,Z6802,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z576 16),(R Z4196 u86 86),(R Z7659 u94 94),(R u16 Z576 16)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5311 u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2270 107),Z6124,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3103,Z7068,Z3103,Z3103⟩⟩,⟨⟨(R u84 Z967 84),(R Z4538 u120 120),(R Z7784 u94 94),(R u84 Z967 84)⟩,⟨Z1586,(R (R Z5507 u86 86) u127 127),Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3309,Z7212,Z3309,Z3309⟩⟩,⟨⟨(R Z1118 u6 6),(R Z4959 u86 86),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R u107 Z1818 107),Z5670,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z6612,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3551,Z7463,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z7492 u94 94),(R u1 Z11 1)⟩,⟨Z1165,Z4997,Z1165,Z1165⟩,⟨Z1877,Z5712,Z1877,Z1877⟩,⟨(R Z2760 u38 38),Z6674,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3858,(R Z7602 u94 94),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1342 90),(R Z5231 u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R Z5848 u120 120),Z2178,Z2178⟩,⟨Z2983,Z6828,Z2983,Z2983⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4328 u86 86),Z7687,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1459 84),(R Z5451 u86 86),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2321 109),Z6300,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3179,Z7104,Z3179,Z3179⟩⟩,⟨⟨(R u84 Z1025 84),Z4612,Z7808,(R u84 Z1025 84)⟩,⟨(R Z1620 u127 127),(R Z5541 u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2553 113),Z6480,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,(R Z7262 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7525,(R u1 Z91 1)⟩,⟨Z1185,Z5016,Z1185,Z1185⟩,⟨(R u102 Z1981 102),(R Z5747 u120 120),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2836 u120 120),Z6735,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3882,Z7624,(R (R Z480 u14 14) u26 26)⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R Z5872 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R Z6850 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4366 u86 86) u127 127),(R Z7740 u94 94),(R u16 Z787 16)⟩,⟨Z1510,(R Z5470 u86 86),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6350,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3234,(R Z7140 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u84 Z1041 84),Z4704,Z7843,(R u84 Z1041 84)⟩,⟨(R u16 Z1641 16),(R Z5568 u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7417,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3760,Z7555,(R u8 Z154 8)⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨Z2043,(R Z5773 u127 127),Z2043,Z2043⟩,⟨Z2853,Z6787,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z4096,Z7647,(R u107 Z542 107)⟩,⟨Z1408,Z5296,Z1408,Z1408⟩,⟨Z2242,Z6007,Z2242,Z2242⟩,⟨Z3078,Z6871,Z3078,Z3078⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4492,(R Z7771 u94 94),(R (R Z905 u20 20) u26 26)⟩,⟨Z1573,(R Z5494 u86 86),Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3276,Z7167,Z3276,Z3276⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4930,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5584,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2662,(R Z6587 u94 94),Z2662,Z2662⟩,⟨Z3519,Z7449,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3811,(R Z7579 u94 94),(R u8 Z310 8)⟩,⟨(R Z1278 u26 26),(R Z5211 u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u102 Z2076 102),(R Z5801 u127 127),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u113 Z2921 113),Z6810,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z589,Z4212,Z7668,Z589⟩,⟨(R u90 Z1442 90),(R Z5421 u86 86),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2274 107),(R Z6136 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3115 45),Z7074,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u84 Z971 84),Z4554,(R Z7788 u94 94),(R u84 Z971 84)⟩,⟨Z1590,Z5523,Z1590,Z1590⟩,⟨(R u113 Z2521 113),Z6446,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7221,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z1148,(R Z4963 u86 86),Z1148,Z1148⟩,⟨(R u107 Z1830 107),Z5678,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3559,Z7468,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7497,(R u65 Z25 65)⟩,⟨Z1172,Z5002,Z1172,Z1172⟩,⟨Z1885,(R Z5716 u127 127),Z1885,Z1885⟩,⟨Z2787,Z6682,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z372 8),Z3862,Z7606,(R u8 Z372 8)⟩,⟨(R u90 Z1349 90),Z5247,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,Z5854,Z2201,Z2201⟩,⟨(R u90 Z2988 90),Z6836,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z764,(R Z4344 u86 86),(R Z7704 u94 94),Z764⟩,⟨Z1471,(R Z5455 u86 86),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z6314 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3184,Z7112,Z3184,Z3184⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4660 u120 120),Z7815,(R u84 Z1029 84)⟩,⟨(R Z1624 u127 127),(R Z5547 u120 120),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2557 113),Z6488,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3399,Z7289,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z7533 u94 94),(R u65 Z115 65)⟩,⟨Z1189,(R Z5020 u127 127),Z1189,Z1189⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5751 u127 127),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2841,Z6743,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z486 78),Z3886,Z7628,(R u78 Z486 78)⟩,⟨Z1383,Z5272,Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z5978,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3057,(R Z6854 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4388,Z7750,(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1516 u94 94),(R Z5475 u86 86),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2456,(R Z6366 u94 94),Z2456,Z2456⟩,⟨Z3264,(R Z7144 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z1051,(R Z4716 u120 120),Z7847,Z1051⟩,⟨Z1647,Z5572,Z1647,Z1647⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,Z7422,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,Z3764,Z7564,Z176⟩,⟨Z1210,(R Z5047 u120 120),Z1210,Z1210⟩,⟨Z2048,Z5781,Z2048,Z2048⟩,⟨Z2857,Z6793,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z551 107),(R Z4106 u120 120),Z7651,(R u107 Z551 107)⟩,⟨Z1412,(R Z5303 u120 120),Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z6022,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3090,Z6879,Z3090,Z3090⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4504,(R Z7775 u94 94),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1578,(R (R Z5499 u86 86) u120 120),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3280,Z7172,Z3280,Z3280⟩⟩,⟨⟨Z1099,Z4934,Z1099,Z1099⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u84 Z2670 84),(R Z6594 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3527,(R Z7453 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z344,Z3823,Z7590,Z344⟩,⟨(R u90 Z1284 90),(R Z5216 u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5812 u120 120),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u113 Z2937 113),Z6814,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z615,Z4228,Z7673,Z615⟩,⟨(R u84 Z1447 84),(R Z5426 u86 86),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2278 107),Z6152,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3139 109),Z7079,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z981,Z4568,(R Z7792 u94 94),Z981⟩,⟨Z1597,(R Z5528 u120 120),Z1597,Z1597⟩,⟨(R u49 Z2525 49),Z6454,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z7232,Z3320,Z3320⟩⟩,⟨⟨Z1152,Z4968,Z1152,Z1152⟩,⟨Z1841,(R Z5698 u120 120),Z1841,Z1841⟩,⟨(R u113 Z2720 113),Z6632,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3581,Z7475,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3652,Z7502,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1177,Z5007,Z1177,Z1177⟩,⟨Z1889,Z5722,Z1889,Z1889⟩,⟨Z2807,Z6694,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z411 1),Z3868,Z7612,(R u1 Z411 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5255,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2206 u110 110),(R Z5864 u120 120),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3005 43),Z6842,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4352 u86 86),Z7712,(R Z774 u80 80)⟩,⟨Z1481,(R Z5461 u86 86),Z1481,Z1481⟩,⟨(R u45 Z2330 45),Z6326,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,Z7116,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1033 84),Z4676,Z7823,(R u84 Z1033 84)⟩,⟨(R u16 Z1628 16),Z5553,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2576 49),Z6504,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3427,Z7406,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R Z7538 u94 94),(R u65 Z125 65)⟩,⟨Z1193,(R Z5025 u120 120),Z1193,Z1193⟩,⟨Z2015,(R Z5757 u120 120),Z2015,Z2015⟩,⟨Z2845,(R Z6755 u94 94),Z2845,Z2845⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4068,(R Z7634 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1391,(R Z5276 u127 127),Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z5986,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3067,Z6858,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,Z7759,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1523,(R Z5479 u86 86),Z1523,Z1523⟩,⟨(R (R Z2485 u80 80) u110 110),Z6382,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3268,Z7149,Z3268,Z3268⟩⟩,⟨⟨Z1064,(R Z4728 u127 127),Z7851,Z1064⟩,⟨Z1669,(R Z5576 u127 127),Z1669,Z1669⟩,⟨Z2634,(R Z6570 u94 94),Z2634,Z2634⟩,⟨Z3496,Z7428,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3774,Z7570,(R u1 Z206 1)⟩,⟨(R u8 Z1217 8),(R Z5051 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2056 8),(R (R Z5785 u120 120) u127 127),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2861,Z6798,Z2861,Z2861⟩⟩,⟨⟨(R u107 Z558 107),Z4115,(R Z7655 u94 94),(R u107 Z558 107)⟩,⟨Z1423,(R Z5307 u120 120),Z1423,Z1423⟩,⟨(R u43 Z2250 43),Z6116,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3099,Z7040,Z3099,Z3099⟩⟩,⟨⟨(R Z958 u20 20),Z4516,(R Z7779 u94 94),(R Z958 u20 20)⟩,⟨Z1582,(R (R Z5503 u86 86) u120 120),Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3284,Z7199,Z3284,Z3284⟩⟩,⟨⟨Z1106,(R Z4954 u86 86),Z1106,Z1106⟩,⟨(R Z1781 u66 66),(R Z5662 u127 127),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u49 Z2682 49),(R Z6599 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3540,(R Z7457 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3829,Z7594,(R (R Z348 u69 69) u72 72)⟩,⟨Z1292,(R Z5220 u86 86),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5816 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,Z6818,Z2958,Z2958⟩⟩,⟨⟨(R u45 Z634 45),(R Z4240 u120 120),Z7677,(R u45 Z634 45)⟩,⟨(R u90 Z1451 90),(R (R Z5430 u86 86) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2300 45),Z6164,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u127 127),Z7092,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u84 Z1017 84),Z4580,(R Z7796 u94 94),(R u84 Z1017 84)⟩,⟨Z1603,Z5532,Z1603,Z1603⟩,⟨(R u49 Z2529 49),Z6462,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z7237,Z3325,Z3325⟩⟩,⟨⟨Z1157,Z4973,Z1157,Z1157⟩,⟨Z1850,(R Z5702 u120 120),Z1850,Z1850⟩,⟨Z2734,Z6646,Z2734,Z2734⟩,⟨Z3598,Z7480,Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,Z7489,(R u1 Z6 1)⟩,⟨Z1162,(R Z4978 u127 127),Z1162,Z1162⟩,⟨Z1866,(R Z5707 u127 127),Z1866,Z1866⟩,⟨Z2756,Z6664,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z359 8),Z3847,(R Z7599 u94 94),(R u8 Z359 8)⟩,⟨(R u90 Z1336 90),Z5226,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2175,Z5845,Z2175,Z2175⟩,⟨Z2973,Z6824,Z2973,Z2973⟩⟩,⟨⟨(R u109 Z660 109),(R Z4322 u86 86),Z7683,(R u109 Z660 109)⟩,⟨(R u84 Z1456 84),(R Z5448 u86 86),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2311 45),(R Z6198 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3173,Z7101,Z3173,Z3173⟩⟩,⟨⟨(R u84 Z1022 84),Z4600,Z7803,(R u84 Z1022 84)⟩,⟨Z1612,(R Z5538 u120 120),Z1612,Z1612⟩,⟨(R u113 Z2550 113),Z6474,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R Z7259 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7509,(R u1 Z44 1)⟩,⟨Z1182,Z5012,Z1182,Z1182⟩,⟨(R u102 (R u70 Z1973 70) 102),Z5744,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2832,Z6705,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7620,(R u65 Z449 65)⟩,⟨Z1362,Z5263,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R Z5869 u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),Z6847,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4360 u86 86),(R Z7737 u94 94),(R u16 Z784 16)⟩,⟨Z1506,(R Z5467 u86 86),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6344,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7134,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4694 u120 120),Z7837,(R u84 Z1038 84)⟩,⟨(R u16 Z1637 16),(R Z5558 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2602 113),(R Z6534 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7413,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z7550,Z139⟩,⟨Z1199,(R Z5038 u120 120),Z1199,Z1199⟩,⟨Z2026,(R Z5770 u120 120),Z2026,Z2026⟩,⟨Z2850,(R Z6784 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z522 43),Z4084,Z7644,(R u43 Z522 43)⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨(R u107 Z2239 107),Z6000,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3075,Z6867,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,Z7768,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5491 u86 86),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u49 Z2495 49),Z6402,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3273,Z7162,Z3273,Z3273⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z4926,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5581 u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2652 u20 20),(R Z6582 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3505,(R Z7444 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3799,Z7575,(R u8 Z305 8)⟩,⟨Z1254,(R Z5056 u127 127),Z1254,Z1254⟩,⟨(R u8 Z2067 8),Z5797,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2893,Z6806,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z577 16),Z4200,Z7663,(R u16 Z577 16)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5312 u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2271 107),Z6130,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3104,Z7069,Z3104,Z3104⟩⟩,⟨⟨(R u84 Z968 84),(R Z4540 u120 120),(R Z7785 u94 94),(R u84 Z968 84)⟩,⟨Z1587,(R (R Z5508 u86 86) u127 127),Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3311 u120 120) u127 127),Z7215,(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨(R Z1119 u6 6),(R Z4960 u86 86),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u107 Z1819 107),(R Z5671 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2700 49),Z6614,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3553,Z7464,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7494,(R u1 Z12 1)⟩,⟨Z1166,(R Z4998 u120 120),Z1166,Z1166⟩,⟨Z1878,(R Z5713 u120 120),Z1878,Z1878⟩,⟨(R u102 Z2768 102),Z6676,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u8 Z363 8),Z3859,(R Z7603 u94 94),(R u8 Z363 8)⟩,⟨(R u90 Z1343 90),Z5232,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2179,(R (R Z5849 u120 120) u127 127),Z2179,Z2179⟩,⟨Z2984,(R Z6830 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z724,(R Z4332 u86 86),Z7693,Z724⟩,⟨Z1466,(R Z5452 u86 86),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z6302,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3180,Z7105,Z3180,Z3180⟩⟩,⟨⟨(R u84 Z1026 84),Z4616,Z7810,(R u84 Z1026 84)⟩,⟨(R Z1621 u127 127),Z5542,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2554 113),Z6482,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,(R Z7264 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7527,(R u1 Z100 1)⟩,⟨Z1186,(R Z5017 u120 120),Z1186,Z1186⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z5748 u120 120),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z6739 u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3883,Z7625,(R Z483 u26 26)⟩,⟨Z1371,(R Z5267 u127 127),Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R Z6851 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4368 u86 86) u127 127),Z7742,(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1513 u94 94),(R Z5471 u86 86),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6352,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3235,(R Z7141 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z1042,(R Z4708 u127 127),Z7844,Z1042⟩,⟨(R u16 Z1642 16),Z5569,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2612 113),Z6542,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7418,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3761,Z7556,(R u8 Z159 8)⟩,⟨(R u8 Z1204 8),(R Z5043 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,(R Z5775 u120 120),Z2044,Z2044⟩,⟨Z2854,Z6788,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z545 107),Z4100,Z7648,(R u107 Z545 107)⟩,⟨Z1409,(R Z5297 u127 127),Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z6008,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3079,Z6872,Z3079,Z3079⟩⟩,⟨⟨(R Z906 u20 20),Z4496,(R Z7772 u94 94),(R Z906 u20 20)⟩,⟨Z1574,(R (R Z5495 u86 86) u120 120),Z1574,Z1574⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3277,Z7168,Z3277,Z3277⟩⟩,⟨⟨(R Z1094 u69 69),Z4931,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5585 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u84 Z2663 84),(R Z6588 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3521,Z7450,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z320,Z3813,Z7584,Z320⟩,⟨(R Z1279 u26 26),(R Z5212 u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2077 102),(R Z5803 u120 120),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u113 Z2924 113),Z6811,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4215,Z7669,(R Z612 u80 80)⟩,⟨(R u90 Z1443 90),(R Z5422 u86 86),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2275 107),Z6140,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),Z7076,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u84 Z972 84),Z4556,(R Z7789 u94 94),(R u84 Z972 84)⟩,⟨Z1591,Z5525,Z1591,Z1591⟩,⟨Z2522,Z6448,Z2522,Z2522⟩,⟨(R (R Z3315 u120 120) u127 127),Z7223,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z1149,(R Z4964 u86 86),Z1149,Z1149⟩,⟨Z1833,(R Z5689 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7498,(R u65 Z26 65)⟩,⟨Z1173,Z5003,Z1173,Z1173⟩,⟨Z1886,Z5718,Z1886,Z1886⟩,⟨Z2795,Z6688,Z2795,Z2795⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3863,Z7607,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1353 90),Z5248,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2202 u110 110),(R Z5857 u120 120),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u90 Z2990 90),(R Z6839 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z767,(R Z4346 u86 86),Z7705,Z767⟩,⟨Z1474,(R Z5458 u86 86),Z1474,Z1474⟩,⟨(R u109 Z2326 109),(R Z6316 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3185,Z7113,Z3185,Z3185⟩⟩,⟨⟨(R u84 Z1030 84),Z4664,Z7819,(R u84 Z1030 84)⟩,⟨Z1625,Z5549,Z1625,Z1625⟩,⟨(R u113 Z2558 113),Z6490,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3412,Z7401,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R Z7534 u94 94),(R u65 Z116 65)⟩,⟨Z1190,Z5022,Z1190,Z1190⟩,⟨Z1996,(R Z5752 u127 127),Z1996,Z1996⟩,⟨Z2842,Z6744,Z2842,Z2842⟩⟩,⟨⟨(R u90 Z488 90),Z4056,Z7629,(R u90 Z488 90)⟩,⟨Z1385,(R Z5273 u120 120),Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z5980,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3061,(R Z6855 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4398,Z7753,(R u16 (R Z800 u14 14) 16)⟩,⟨(R Z1517 u94 94),(R Z5476 u86 86),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2478,Z6372,Z2478,Z2478⟩,⟨Z3265,Z7145,Z3265,Z3265⟩⟩,⟨⟨Z1056,(R (R Z4718 u120 120) u127 127),Z7848,Z1056⟩,⟨Z1656,(R Z5573 u120 120),Z1656,Z1656⟩,⟨(R u113 Z2617 113),Z6558,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,(R Z7425 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3765,Z7567,(R u84 Z177 84)⟩,⟨(R u8 Z1211 8),Z5048,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2049,(R Z5782 u127 127),Z2049,Z2049⟩,⟨Z2858,Z6794,Z2858,Z2858⟩⟩,⟨⟨(R u107 Z554 107),(R Z4107 u120 120),(R Z7652 u94 94),(R u107 Z554 107)⟩,⟨Z1413,Z5304,Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6024,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3091,Z6880,Z3091,Z3091⟩⟩,⟨⟨Z936,Z4508,(R Z7776 u94 94),Z936⟩,⟨Z1579,(R Z5500 u86 86),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6420,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3281,(R Z7193 u94 94),Z3281,Z3281⟩⟩,⟨⟨Z1100,Z4935,Z1100,Z1100⟩,⟨(R Z1756 u38 38),(R Z5659 u120 120),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u84 Z2674 84),(R Z6596 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3528,(R Z7454 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z345,Z3825,Z7591,Z345⟩,⟨(R u90 Z1286 90),(R Z5217 u86 86),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5813 u120 120) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z6815,Z2942,Z2942⟩⟩,⟨⟨(R Z616 u80 80),Z4232,Z7674,(R Z616 u80 80)⟩,⟨(R u84 Z1448 84),(R (R Z5427 u86 86) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2294,Z6154,Z2294,Z2294⟩,⟨(R u109 Z3141 109),Z7082,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z982,Z4572,(R Z7793 u94 94),Z982⟩,⟨Z1599,Z5529,Z1599,Z1599⟩,⟨(R u49 Z2526 49),Z6456,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,Z7233,Z3322,Z3322⟩⟩,⟨⟨Z1153,Z4969,Z1153,Z1153⟩,⟨Z1843,Z5699,Z1843,Z1843⟩,⟨(R u113 Z2725 113),Z6634,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3582,Z7476,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3654,(R Z7503 u94 94),(R u1 Z37 1)⟩,⟨Z1178,(R Z5008 u120 120),Z1178,Z1178⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5733,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2809,Z6696,Z2809,Z2809⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7613,(R u1 Z414 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5256,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2211 43),(R (R Z5865 u120 120) u127 127),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3009 43),Z6843,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4354 u86 86) u120 120),(R Z7733 u94 94),(R Z775 u80 80)⟩,⟨Z1490,(R Z5462 u86 86),Z1490,Z1490⟩,⟨(R u45 Z2332 45),Z6328,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u110 110),(R Z7119 u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4680 u120 120),Z7829,(R u84 Z1034 84)⟩,⟨Z1630,Z5554,Z1630,Z1630⟩,⟨(R u49 Z2579 49),Z6506,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,Z7407,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7542,(R u65 Z126 65)⟩,⟨Z1194,Z5026,Z1194,Z1194⟩,⟨Z2017,Z5758,Z2017,Z2017⟩,⟨Z2846,Z6758,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),Z4076,Z7638,(R u78 Z498 78)⟩,⟨Z1393,Z5280,Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z5990,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3070,Z6859,Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4406 u120 120),Z7762,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1528,(R (R Z5480 u86 86) u127 127),Z1528,Z1528⟩,⟨(R Z2486 u80 80),Z6386,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3269,Z7152,Z3269,Z3269⟩⟩,⟨⟨Z1065,(R Z4732 u127 127),Z7852,Z1065⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5577 u120 120),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2645,(R Z6572 u94 94),Z2645,Z2645⟩,⟨Z3498,Z7429,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3793,Z7571,(R u1 Z211 1)⟩,⟨(R u8 Z1221 8),(R Z5052 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,Z5786,Z2057,Z2057⟩,⟨Z2862,Z6799,Z2862,Z2862⟩⟩,⟨⟨Z565,Z4116,(R Z7656 u94 94),Z565⟩,⟨Z1432,(R Z5308 u120 120),Z1432,Z1432⟩,⟨(R u43 Z2251 43),Z6118,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3100,Z7041,Z3100,Z3100⟩⟩,⟨⟨(R Z959 u20 20),Z4520,(R Z7781 u94 94),(R Z959 u20 20)⟩,⟨Z1583,(R (R Z5504 u86 86) u120 120),Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3302,Z7203,Z3302,Z3302⟩⟩,⟨⟨Z1108,(R Z4955 u86 86),Z1108,Z1108⟩,⟨Z1784,Z5665,Z1784,Z1784⟩,⟨(R u49 Z2686 49),(R Z6600 u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3545,(R Z7458 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3830,Z7595,(R (R Z349 u69 69) u72 72)⟩,⟨Z1293,(R (R Z5221 u86 86) u127 127),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5839 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,Z6819,Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4244,Z7678,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),(R Z5443 u86 86),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),Z6168,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7095,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1018 84),Z4584,Z7797,(R u84 Z1018 84)⟩,⟨Z1604,Z5533,Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6466,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R Z7248 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1158,Z4974,Z1158,Z1158⟩,⟨Z1851,(R Z5703 u120 120),Z1851,Z1851⟩,⟨Z2738,Z6648,Z2738,Z2738⟩,⟨Z3599,Z7482,Z3599,Z3599⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37016 ok37016)
