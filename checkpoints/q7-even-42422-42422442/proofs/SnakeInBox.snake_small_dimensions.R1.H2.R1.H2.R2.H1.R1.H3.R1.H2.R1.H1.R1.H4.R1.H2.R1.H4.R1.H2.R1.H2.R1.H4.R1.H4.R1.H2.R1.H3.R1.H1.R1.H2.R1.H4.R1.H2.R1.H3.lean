import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s29883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 7674701315354766327856) (lf 57349)) (node (lf 26940786663433) (lf 9150296712871999160344) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 7822347328837284118582) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 6272532570977943535624) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 954846692342661144) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085573325) (lf 954873077803057216) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 882793497290637324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023082331209736) (lf 107213659013160) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1515577) (lf 8855364983772758523934) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1008918475173527628) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164312) (lf 765699907515662356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959644179) (lf 136352529055808) (lf 3959644179) (lf 3959644179)) (node (lf 175926222979120) (lf 136347495383086) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345375905) (lf 950352989795991572) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326229) (lf 1098976176351641650) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1153051259730493502) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 83571339804696) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 1116992771468492854) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1044923083607834632) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 13086605347) (lf 10403029131) (lf 10403029131)) (node (lf 4362477609) (lf 86865311285278) (lf 4362477609) (lf 4362477609)) (node (lf 679955) (lf 1117005965339246656) (lf 679955) (lf 679955)) (node (lf 132507191877809) (lf 7010555458514021908492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 13087260718) (lf 1220755) (lf 1220755)) (node (lf 12416639129) (lf 1116979577328959518) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 113258154393678) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 747687708834709540) (lf 2056315) (lf 2056315))) (node (node (lf 990879889287708812) (lf 927853686511222860) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 117111478853765) (lf 954875276826345518) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 122608701145156) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 140750643003460) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 83571339903000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929432590) (lf 1080973869248479290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 1153014972222357512) (lf 8389501029) (lf 8389501029))) (node (node (lf 2080497675) (lf 1116982327987077144) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177395601554) (lf 900806791725006878) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9002984002601856041108) (lf 136347898544192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 738678309348737038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 107214598553654) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1008898681950650408) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1117024657439916144) (lf 1728715) (lf 1728715)) (node (lf 141303956250849) (lf 828753601639153702) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15100813465) (lf 116561319788628) (lf 15100813465) (lf 15100813465)) (node (lf 13893165191) (lf 136347764326446) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 950360687853895722) (lf 15906709733) (lf 15906709733)) (node (lf 3326259) (lf 7010555471708161441828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 7822338305145354944536) (lf 7315218445) (lf 7315218445)) (node (lf 5436465225) (lf 1008922871206674490) (lf 5436465225) (lf 5436465225)) (node (lf 69826438291535) (lf 9002947931467330224136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113260302033030) (lf 918841536971112478) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339772796967) (lf 86869740617758) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 9150666034429723279432) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 8707628892800135020558) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 13087244346) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 954855488301465640) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 1004403881369075724) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 140748898172970) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 131954482577520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 954863182198341686) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 140751649767472) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 1153018273038991402) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 8707800048277673082928) (lf 155659)) (node (lf 57727112241161) (lf 7822176175558769311768) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 927841587252805686) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 8781289765007005958152) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 1008889887871205400) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353743) (lf 109959484866624) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 6272631652368769122316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 13086752814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 8265096195010743402526) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 1117004866230616140) (lf 8120901705) (lf 8120901705)) (node (lf 13872496542763149099064) (lf 855771900063236116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269899) (lf 10939777088) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 112155286831150) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 116009483894820) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490073) (lf 1044936279357980728) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 8855256894083166552088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132676) (lf 112155286831162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 140748226887688) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 107212584632344) (lf 11476787339) (lf 11476787339)) (node (lf 1450152) (lf 1080950779504082974) (lf 1450152) (lf 1450152)) (node (lf 1728659) (lf 1080980466318344256) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 8707691942095406694412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295441557) (lf 900819991971561526) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 92362869424168) (lf 136901614297241) (lf 136901614297241)) (node (lf 778267) (lf 1080980467123880020) (lf 778267) (lf 778267)) (node (lf 8523833403) (lf 828752502127525924) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399822) (lf 112163273277516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 112158642372654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 134155385176180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1062977066146562152) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 954846689523925016) (lf 3154468875) (lf 3154468875)) (node (lf 8781650092566125297862) (lf 954875276826345530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 7674638242969750470664) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3154370575) (lf 107212585271320) (lf 3154370575) (lf 3154370575)) (node (lf 2007219) (lf 1008893184392511518) (lf 2007219) (lf 2007219)) (node (lf 974937) (lf 9150503904843137646664) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 801728704132038670) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 109955995090979) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 954855485616947240) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 116009215262728) (lf 1810525) (lf 1810525)) (node (lf 141303889133792) (lf 1098969579281874982) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 900819985864540214) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1044951123436044330) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 1153018272636338212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 918817895189413912) (lf 7315169293) (lf 7315169293)) (node (lf 53331750395977) (lf 1080987063388209210) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 8781289767206029213708) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435940877) (lf 1080971123556745246) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407757334) (lf 8855337962174994251806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 1117002667207360584) (lf 2023635) (lf 2023635)) (node (lf 8523817079) (lf 9002839848374808018958) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094446217) (lf 109964249595968) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216607263) (lf 1008898683964227624) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 1062972117002059788) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 882802294725836848) (lf 3326217) (lf 3326217))) (node (node (lf 100616656707719) (lf 13087260796) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906121) (lf 100063880151094) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 140752455139384) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 7674701312056231444522) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1153051258790969392) (lf 1597573)) (node (lf 57728185999397) (lf 83566776401944) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 954863185017077814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 747685508200841224) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 1116976278794076184) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1008918473160097856) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 1153011673955860492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1243006692703223812) (lf 116561319460910) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 954849990877544478) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 954876379156611150) (lf 14564368585) (lf 14564368585)) (node (lf 141303956185273) (lf 1062937482922655764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269909) (lf 1008916274136809507) (lf 1269909) (lf 1269909)) (node (lf 46734412161093) (lf 131948912050222) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 122606956314666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 1044939577892864062) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 900803493190123544) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854107422429315212) (lf 131948912050234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 83567380529176) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 819741997492781086) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1080987063388209216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 7674728317161321299980) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 136901614182553) (lf 819747495050919976) (lf 136901614182553) (lf 136901614182553)) (node (lf 614427) (lf 116556689277012) (lf 614427) (lf 614427)) (node (lf 1711436586065756252) (lf 1044925284241702948) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 105014031999119) (lf 1080977173353726030) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 116556554731566) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 950356289404665892) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 140753864228980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 15704875170) (lf 83571205734424) (lf 15704875170) (lf 15704875170)) (node (lf 8781650092016033906830) (lf 112158508154938) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307833233612) (lf 7674674271766769500168) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 43432789794823) (lf 107212585287704) (lf 43432789794823) (lf 43432789794823)) (node (lf 2007225) (lf 86869874786334) (lf 2007225) (lf 2007225)) (node (lf 679959) (lf 927851482723237960) (lf 679959) (lf 679959)) (node (lf 13724936103172250681444) (lf 1062937482520002574) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 116561319460922) (lf 12282159239) (lf 12282159239)) (node (lf 35738356146207) (lf 92367432974376) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 1004417075240370184) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 828755800662409258) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 123156242071648) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 1008906378532044854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 140751649718314) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 8560081975002093977638) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677795335) (lf 3252619) (lf 1677795335) (lf 1677795335)) (node (lf 26941189316623) (lf 8855364980474223640600) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 1117024657037197370) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268774) (lf 6493920523659648335884) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288440841) (lf 107212987924510) (lf 3288440841) (lf 3288440841)) (node (lf 135802102669479) (lf 7822338308443889827870) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 927853681880711244) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 8781587005880947834894) (lf 7986896951) (lf 7986896951))) (node (node (lf 7969822190145161576596) (lf 113262784528448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564830) (lf 100059853537326) (lf 1564830) (lf 1564830)) (node (lf 1843297) (lf 1004392886386851854) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 1071953479075741744) (lf 3457297) (lf 3457297))) (node (node (lf 1035920284480454790) (lf 711652307900809240) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262138234951729288) (lf 8855337975369133785142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 140753864745076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 8781532978078582079530) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1153051259327840312) (lf 1597575)) (node (lf 57728185999369) (lf 1008889885857529880) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 1008906380545622070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 828750301493657608) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 756691603112132638) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898653896) (lf 112158642372672) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 8560054939110678544396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243039678052057092) (lf 131954482479150) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11511308769138242404392) (lf 1008893186406088734) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711950553) (lf 1080977168588996686) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812229816) (lf 7674638249566820237332) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319053) (lf 1117002671837872200) (lf 1319053) (lf 1319053)) (node (lf 97926681115941660810297348) (lf 1008916274136809518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 122607493185586) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 936856485370658884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 1008889885857628184) (lf 101716705222793) (lf 101716705222793)) (node (lf 61028331806735) (lf 918844280247222330) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501035) (lf 6494019600652427411464) (lf 8389501035) (lf 8389501035))) (node (node (lf 13758472331) (lf 927848735823216664) (lf 13758472331) (lf 13758472331)) (node (lf 11289920813158002606098) (lf 9150404802561591132190) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 1117024657037197376) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 8781587004781436207116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691192343) (lf 1080963973643788342) (lf 3691192343) (lf 3691192343)) (node (lf 11584834533905444192282) (lf 819747499480105000) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810643) (lf 1117015861212676192) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 140748495519780) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 1008922875703066708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 123153758814254) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 950352991003951142) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 7010528450110397169700) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 3288686605) (lf 8855337958876459368472) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434573) (lf 1080977167783411770) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 7674728314962298044424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86871016292486) (lf 107212987383838) (lf 86871016292486) (lf 86871016292486)) (node (lf 2007189) (lf 954849988058808350) (lf 2007189) (lf 2007189)) (node (lf 974871) (lf 954873080487510088) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 7010510423617259749390) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301641) (lf 131954482479162) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638576148511) (lf 918826691282436136) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 1004392886252634124) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1044928582776586282) (lf 3326211) (lf 3326211))) (node (node (lf 11342749829) (lf 123156242088032) (lf 11342749829) (lf 11342749829)) (node (lf 110514274869385) (lf 100064014319670) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1004417077924724784) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 7674638261661448142890) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 136347898544186) (lf 7583965257) (lf 7583965257)) (node (lf 131407344877774) (lf 765699906978791436) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1225005487863463944) (lf 107213658472488) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9076653869361651925158) (lf 918821193724297246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 954875279510765644) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1153052356020912142) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 123151745310784) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 100064014286894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 1062972117136277518) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178773) (lf 882803394237464626) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663461) (lf 7600770210677578252312) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 6493884492663606050824) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424585) (lf 1153051258388316202) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 8707718983484380266544) (lf 548869)) (node (lf 57727649128487) (lf 711652312329994264) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 8265069186607118663734) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 6493893499862860808200) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 91276186993368266130636814) (lf 8855446045267516456984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178595533) (lf 1008916274136809536) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 1044923083876270092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 107213659029544) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9150512888952648220702) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 1080976069077368908) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164280) (lf 792721505279934484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 8322023459) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 8321974318) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 950373880517230612) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375385) (lf 855785095008075832) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1153052359242137662) (lf 872488965)) (node (lf 101716705222823) (lf 819738698957897752) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912724033677) (lf 1116992771602710582) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 1062937482117349384) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 107214597963811) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446953) (lf 86865713938462) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 113258019799104) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 8707655913298387664908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408787) (lf 100066497347638) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1116979577463177246) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 8855446078252865290324) (lf 761931) (lf 761931)) (node (lf 8523849851) (lf 765702107344224292) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1008918473160097838) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 129756533358700) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1044949473497514064) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 900803493190172696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644899552838074382) (lf 1117002666804314170) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 6789194527430081380360) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154239499) (lf 1116976278525206552) (lf 3154239499) (lf 3154239499)) (node (lf 1515699) (lf 918821190502924318) (lf 1515699) (lf 1515699)) (node (lf 9003002017000365523092) (lf 8456732736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 747685508603494414) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 4295442467) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 92367298707496) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 131949852065904) (lf 2056395) (lf 2056395)) (node (lf 17249009904) (lf 882796797167697958) (lf 17249009904) (lf 17249009904))) (node (node (lf 123156108132504) (lf 116561319805012) (lf 123156108132504) (lf 123156108132504)) (node (lf 8486430125394151096454) (lf 136347898544174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 8560081973902582349860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 3288637453) (lf 8265060162915189489688) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192783) (lf 1080980466318344250) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291503) (lf 1153035862943596552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927828394254614662) (lf 927848736225869854) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930791) (lf 86869874835486) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 1080973870054113352) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 1153014972625010702) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330573028832560988180) (lf 8456192035) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307647519) (lf 954855488435683368) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 1004407179904008204) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 801737501433020464) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952419553314) (lf 131954482593904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595131529) (lf 1008906378532094006) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 140752455073840) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7010591503803715354666) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8264898033328603856920) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 720657313366704136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 401455) (lf 9150666008041444212760) (lf 401455) (lf 401455)) (node (lf 123709085556937) (lf 109959619084352) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 6493992581253686394892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 109964249595950) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 8855392005370522796062) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973286937) (lf 112158642765900) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 882793497827508244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579275) (lf 13087260736) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 113254932676654) (lf 1630403) (lf 1630403)) (node (lf 9445746397715736690848) (lf 90170691674148) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522841) (lf 1062950677867495480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 819738703387082776) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 113254932676666) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 16107577512) (lf 1116979577059917854) (lf 16107577512) (lf 16107577512)) (node (lf 1744981) (lf 1117009263874179136) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 1153022669072302092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876933) (lf 900827140072210486) (lf 10268876933) (lf 10268876933)) (node (lf 12416524441) (lf 1008898681950552104) (lf 12416524441) (lf 12416524441)) (node (lf 680011) (lf 1080980467258097748) (lf 680011) (lf 680011)) (node (lf 16846307562) (lf 855774099891798052) (lf 16846307562) (lf 16846307562))) (node (node (lf 10551960982613777367054) (lf 112163273293900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 1008919572671741998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 17181597856) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 1099005863165591656) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3260777) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181131819) (lf 1008889885857677336) (lf 7181131819) (lf 7181131819)) (node (lf 8191291231262545068174) (lf 1008918473160097850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 8560081958509419560968) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301854223) (lf 83571339714584) (lf 5301854223) (lf 5301854223)) (node (lf 16443138213) (lf 1080950779504181278) (lf 16443138213) (lf 16443138213)) (node (lf 729111) (lf 918844283468480584) (lf 729111) (lf 729111)) (node (lf 68727597867093) (lf 828750301896310798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 109964249595962) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 1008898681950699560) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 950352988990685192) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 140748629737510) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1117015863829921888) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 918834384642457654) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1062965521945559082) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 8707718976887310499876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 1351139265060618252) (lf 918817895323631640) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843418185) (lf 1117015860944044090) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 1152999579327774732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288457225) (lf 1116982328389730334) (lf 3288457225) (lf 3288457225)) (node (lf 101717107957927) (lf 9150485867354883948574) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 109959619510344) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 8781505941087655018510) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349897) (lf 112155286855744) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819284126) (lf 9150666016837537234984) (lf 12819284126) (lf 12819284126)) (node (lf 1843423) (lf 1071979316256817164) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 936845490254381104) (lf 3375377) (lf 3375377))) (node (node (lf 127005875314855) (lf 6198817661073102192664) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769540) (lf 100064014368822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1004417078864248894) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 8560145027595900534826) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 7674701319752812838968) (lf 1138823)) (node (lf 57727112224777) (lf 83567179055128) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 8855446061760190873654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063176) (lf 765699906710355976) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703087) (lf 1116976278928293912) (lf 7583703087) (lf 7583703087)) (node (lf 1008921229322191048) (lf 1080976068271767616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312604388730732592) (lf 6494019602851450667020) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182981044251920580612) (lf 123151745138723) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 8855446048566051340318) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 9150593980134220103758) (lf 16711885013) (lf 16711885013)) (node (lf 136904835801273) (lf 1098966279941685268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269901) (lf 1008916274136809539) (lf 1269901) (lf 1269901)) (node (lf 46734143692805) (lf 136347495432238) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 116010289201200) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 1062953976402378814) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 918817891968040984) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898083468) (lf 136347495432250) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 6494001586253917896712) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167489035) (lf 107212584779800) (lf 5167489035) (lf 5167489035)) (node (lf 63225878470707) (lf 819741997895434270) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762089264516544363790356) (lf 1117015860944044096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 8707745985290935238668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1745045) (lf 1008913531129298998) (lf 1745045) (lf 1745045)) (node (lf 1116994424628641944) (lf 8264961092519480180776) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1007643) (lf 9150666047623862812768) (lf 1007643) (lf 1007643)) (node (lf 1711436586065690716) (lf 1062939682751217700) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191075032088930599054) (lf 1117005970372755534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 1080987063388209198) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1004399484933111844) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 6494001601647080685604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 128654337392778) (lf 83571339952152) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 112158642372666) (lf 1712209) (lf 1712209)) (node (lf 131957302001868) (lf 1153022668803866632) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 43433863667727) (lf 107212987285534) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187365) (lf 900806791725056030) (lf 16443187365) (lf 16443187365)) (node (lf 778263) (lf 927851482857455688) (lf 778263) (lf 778263)) (node (lf 13724918087124272316500) (lf 1071944681774759950) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6715326495144419672198) (lf 123158389325882) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956079) (lf 900812292772921384) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369941) (lf 140752454746120) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 855777398426681386) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 123153624596547) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 1080963973643714614) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 950360688256548912) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 6789194546121779052586) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899020807) (lf 3375481) (lf 4899020807) (lf 4899020807)) (node (lf 61026184060943) (lf 9150512885654113337368) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583965261) (lf 131949717749818) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796814) (lf 8707529812508821061644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435924489) (lf 86869874597918) (lf 5435924489) (lf 5435924489)) (node (lf 105015642841255) (lf 8265060166213724373022) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 8265096220299510841420) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 9002947934765865107470) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822186296669536392) (lf 116561319460928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819284126) (lf 1008906378532012078) (lf 12819284126) (lf 12819284126)) (node (lf 12986944728738600517712) (lf 950352989393338382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490065) (lf 1098975076840013872) (lf 3490065) (lf 3490065))) (node (node (lf 8486322021408760414342) (lf 711652308303462424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443769480) (lf 900819989354315830) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 5239505895649074839560) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 1153029268155433002) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 8707746012778725933118) (lf 1204363)) (node (lf 97318121824421) (lf 1080947480969199640) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082885) (lf 9150666024534118629430) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 855771899257929736) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 532529) (lf 7379454321087469649950) (lf 532529) (lf 532529)) (node (lf 1728595) (lf 954876376337989696) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 8707628891700623392780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678253408260) (lf 136352529055790) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11511308765289750265880) (lf 9150666011339979096094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272217) (lf 1080977168723214414) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 8707655917696434176020) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1810593) (lf 109962102538312) (lf 1810593) (lf 1810593)) (node (lf 97926681115943859833552900) (lf 1117002666804314158) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 116010826072120) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1044942876427747396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 1080947480969297944) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929465414) (lf 927851479636181050) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 6789167505832317108232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 1008913529116033048) (lf 13758472325) (lf 13758472325)) (node (lf 11289920815357025861650) (lf 819742001921966110) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 131949717749824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 1153035863212032012) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 1080971125167358006) (lf 2080563219) (lf 2080563219)) (node (lf 11585104751532957909034) (lf 819747499614322728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810635) (lf 1117015861346893920) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 765703206855852070) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805829785) (lf 1008922877850550356) (lf 10805829785) (lf 10805829785)) (node (lf 15503794375) (lf 1117024657037197358) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 140752454991910) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 8707628904894762926116) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 7315267627) (lf 9150485864056349065240) (lf 7315267627) (lf 7315267627)) (node (lf 5436465229) (lf 1117005965339246650) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 1153029265873731592) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394254614662) (lf 107212987432990) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476094877844) (lf 1008893184392560670) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103367511432038938879508502) (lf 954873080621727816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 6494019603950962294798) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 136352529055802) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705591) (lf 8265069178910537269288) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 950352989259120652) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 1062942981286101034) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 123153758814275) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035271) (lf 900819985864589366) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1044951123838697520) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 8560081977201117233194) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899151881) (lf 3473785) (lf 4899151881) (lf 4899151881)) (node (lf 34637770743823) (lf 8855392002071987912728) (lf 34637770743823) (lf 34637770743823)) (node (lf 7584096337) (lf 8456732730) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 792721504743063564) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457404407816) (lf 918841537642201128) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 9076653869361651925142) (lf 918821193858514974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 954875279644983372) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 1153055654555844622) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595987) (lf 123158389325888) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 4295442478) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 140752454795278) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 936846589766008882) (lf 3195157) (lf 3195157))) (node (node (lf 31338833174565) (lf 7822131139562495524888) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214411) (lf 8855355989767643299894) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820840) (lf 7674476113383164837896) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457353) (lf 7674674293757002055728) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 1153025970023153712) (lf 90119)) (node (lf 31338833174537) (lf 711652312464211992) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 8855364996966898057270) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 7674485120582419595272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 9150593950447406153752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573321) (lf 1080973869248479296) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 1062937482385784844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422724115) (lf 107214597963822) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 927828392979054622) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967257) (lf 1080976069211586636) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466033208) (lf 801728704534691860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302683) (lf 8322048064) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 8456192046) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 140752454844436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408153) (lf 882806692772347960) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 819738699360550936) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 100064014860342) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1071944681372106760) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 113262784528419) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 918821190502826014) (lf 7583703081) (lf 7583703081)) (node (lf 1728707) (lf 113258154016832) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1153018271025725452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876933) (lf 107214597996598) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 86869875327006) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 1008922873085821012) (lf 1007709) (lf 1007709)) (node (lf 8389615723) (lf 792723705108496420) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 1080976068271767598) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 129757338665068) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1062963872007028816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 918817891968090136) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 109959484866618) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 7010555456314998652936) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080497671) (lf 1116999920173121560) (lf 2080497671) (lf 2080497671)) (node (lf 1466533) (lf 927828389891883038) (lf 1466533) (lf 1466533)) (node (lf 729171) (lf 7822338331533634011208) (lf 729171) (lf 729171)) (node (lf 68727597867123) (lf 765699907113009166) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893319) (lf 4496818234) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244527) (lf 92367432925224) (lf 35738356244527) (lf 35738356244527)) (node (lf 1663131) (lf 136347898577016) (lf 1663131) (lf 1663131)) (node (lf 17249009888) (lf 936839992696242214) (lf 17249009888) (lf 17249009888))) (node (node (lf 303139) (lf 1080987063388209187) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 8456732718) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 950367284923760682) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 8707655926492527198244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 7315267621) (lf 8855355973274968883224) (lf 7315267621) (lf 7315267621)) (node (lf 6510223439) (lf 116556554731578) (lf 6510223439) (lf 6510223439)) (node (lf 69826438094895) (lf 6272532573176966791180) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1006739465) (lf 954870333990141982) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 7527172388865490616350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 1080973870188331080) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 7674638246268285353998) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 10939777082) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216672815) (lf 9150593959243499175976) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1004417075508805644) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 828759099197292592) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 136352529088632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 1080963973643763766) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 140752455090226) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 8707691958588081111082) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1153049059767681072) (lf 1106053)) (node (lf 57727649128485) (lf 756688308603781144) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 8855392018564662329398) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 7674512142180183867400) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 756688309476966532) (lf 3473789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583703087) (lf 1080947481775046680) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 927853678659469376) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 7010501415318493364236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46730922074131) (lf 112163272884270) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 9150539910550412492830) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 9150539936938691559502) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283625) (lf 936836693356052500) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805797005) (lf 918844288233209928) (lf 10805797005) (lf 10805797005)) (node (lf 1663171) (lf 116553870213166) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 122606553661476) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098979474886524984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 819738703521300504) (lf 101716705222821) (lf 101716705222821)) (node (lf 8707800064226900869260) (lf 116553870213178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 6493992579054663139336) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 107212584730648) (lf 11476885643) (lf 11476885643)) (node (lf 1966257) (lf 86869740470302) (lf 1966257) (lf 1966257)) (node (lf 48933972254741) (lf 116556554731584) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 8707718963693170966540) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295441557) (lf 918841538581725238) (lf 14295441557) (lf 14295441557)) (node (lf 16711622825) (lf 92367298609192) (lf 16711622825) (lf 16711622825)) (node (lf 1007699) (lf 1117009264142909524) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 882795697656070180) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572064459407374) (lf 954876383787122766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 113258019799086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 17181696160) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1099008062188847212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1080947480969347096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297806) (lf 1080976068271767610) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302051044) (lf 1153018270757289992) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301985295) (lf 89620399243288) (lf 5301985295) (lf 5301985295)) (node (lf 1515685) (lf 1116979577060016158) (lf 1515685) (lf 1515685)) (node (lf 680007) (lf 918844283602698312) (lf 680007) (lf 680007)) (node (lf 66528306045013) (lf 936836692953399310) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546503) (lf 112163272884282) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 1080956277062369320) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 950356287525617672) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 792727003643379754) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 927841584031416374) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1071972721200316458) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 9003074047650059616292) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 7822347312344609701912) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448841) (lf 123153624596538) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058063) (lf 720657313635139596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435940873) (lf 1116999920575774750) (lf 5435940873) (lf 5435940873)) (node (lf 105015777091751) (lf 900806795214782494) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 7822347340931912024140) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 1153025967741452302) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 112163272884288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564854) (lf 92367433465896) (lf 1564854) (lf 1564854)) (node (lf 1827023) (lf 140752454778892) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 1044931881311469616) (lf 3408145) (lf 3408145))) (node (node (lf 819747502366670982) (lf 711652307095502872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7969930299079227113608) (lf 7822320307239519846454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1062972120357503038) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 8707718980185845383210) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 8560145035292481929272) (lf 1204359)) (node (lf 31339370061833) (lf 927825091356901400) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947084) (lf 9150593966940080570422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 792721504474628104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 83571340443672) (lf 4362477609) (lf 4362477609)) (node (lf 1080978823360118984) (lf 1117004865827602496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419363565) (lf 6789167508031340363788) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039678253408274) (lf 123151745310766) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 66524279021593) (lf 9150593953745941037086) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 1008919574550937678) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360920) (lf 6494019607249497178132) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805747853) (lf 1008916280780783688) (lf 10805747853) (lf 10805747853)) (node (lf 46734412128261) (lf 8322023470) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 122607358967856) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1071961175657136190) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 927825091356999704) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 8322023482) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7674593206973476683784) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167489029) (lf 900827138058944536) (lf 5167489029) (lf 5167489029)) (node (lf 63225610002451) (lf 8264961087021922041886) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762974726248130400632852) (lf 123153624596544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419117745) (lf 1153029266142167052) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 1080963973643681827) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 8855256902879259574312) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 1080987064193646688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436585663037532) (lf 1071946882005975076) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140627843104918) (lf 113262784905294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912794631) (lf 1117015860944044078) (lf 6912794631) (lf 6912794631)) (node (lf 7852630117) (lf 1004407181514620964) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 8560036937906308562980) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 128654337392778) (lf 7822320290746845429784) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523156041) (lf 954876376337989690) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 819744752982736926) (lf 113810124955787) (lf 113810124955787)) (node (lf 1351829) (lf 918821190502973470) (lf 1351829) (lf 1351829)) (node (lf 974919) (lf 8265096218100487585864) (lf 974919) (lf 974919)) (node (lf 13724936101522781798484) (lf 1098966279539032078) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 131948912001059) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 7822338313941447966760) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 1004380791624548364) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 882798996190953514) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 123158389555296) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 1116992771199549494) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1004403883784994864) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677795333) (lf 3408249) (lf 1677795333) (lf 1677795333)) (node (lf 34637770743847) (lf 927825094444171288) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192777) (lf 131949851967546) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268750) (lf 738678309214519308) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 5436219405) (lf 107212987940894) (lf 5436219405) (lf 5436219405)) (node (lf 105015642841239) (lf 8855355976573503766558) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 8855392030659290234956) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 1153035863346249742) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576584) (lf 123151745286179) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 1080963973643681838) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 1004396184921784334) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522833) (lf 140749300826160) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981061849222) (lf 7379409281792660979736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 900819989488533558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 720652915320127496) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375433) (lf 1153035865225297962) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 8781587032269226901566) (lf 1597579)) (node (lf 101716168335525) (lf 1116976278525034520) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 1080963974449463350) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 882793497022201864) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 7583834161) (lf 756691607138664478) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 1008919572671742016) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 1153014972490792972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876947) (lf 10939760686) (lf 10268876947) (lf 10268876947)) (node (lf 11511308769138242289688) (lf 1080950780309930014) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711885001) (lf 1117005965608026190) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 1153018271562596372) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1220749) (lf 109964250021960) (lf 1220749) (lf 1220749)) (node (lf 117111747322053) (lf 109959484866606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 122608298491966) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1062957274937262148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 1116976278525132824) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 954873077803057210) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 7010528434717234380808) (lf 8389533805) (lf 8389533805))) (node (node (lf 112159649513604) (lf 1080947480969371672) (lf 112159649513604) (lf 112159649513604)) (node (lf 12282388627) (lf 819742002056183838) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 131949851967552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 1153051256375050252) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563207) (lf 1116999922186387510) (lf 2080563207) (lf 2080563207)) (node (lf 11585104751532957909018) (lf 92363272175656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 123153759043680) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 792724804620124198) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15100813471) (lf 1080980471888609364) (lf 15100813471) (lf 15100813471)) (node (lf 13490512007) (lf 131949717749806) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 950356289807319082) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 9002776810074652622884) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 2885984269) (lf 900803496679899160) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412361) (lf 113258019799098) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 8560226073697495678984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113259295359110) (lf 900806791724818462) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 1080950779504230430) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 1008916276016054344) (lf 1777875) (lf 1777875)) (node (lf 16712114405) (lf 7010528438015769264142) (lf 16712114405) (lf 16712114405))) (node (node (lf 48932092846101) (lf 8321974307) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638576082975) (lf 8265096200508301541416) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 950356287794053132) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 1071950180540858410) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 123158389571680) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 918834384642506806) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1062946276331118640) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 8707655929791062081578) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 61027123585063) (lf 9150539907251877609496) (lf 61027123585063) (lf 61027123585063)) (node (lf 101553901350691461298487368) (lf 918844280247222336) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 801728703997820940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023082331226124) (lf 927848736896958504) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076626847213796245654) (lf 7822347315643144585246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 9150593979034708475980) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 738678309751390228) (lf 2039929) (lf 2039929))) (node (node (lf 2080595979) (lf 131952334995520) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028272) (lf 109955995090990) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 116009215361044) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 1044932980823097394) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 918834387863830582) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 1152998479547695112) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375437) (lf 8707691961886615994416) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 1153029268558086192) (lf 155655)) (node (lf 57728185999399) (lf 7379454317788934766616) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 927841587118587958) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 8707502788712033533960) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 1008889887736987672) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1117002666804314176) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 1098966279404814348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 13086703662) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 927828393113272350) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288921) (lf 1117004866096398412) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543862660726840) (lf 828750302298963988) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269907) (lf 13087244352) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 109955995140142) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 90170691575844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424537) (lf 936849888300892216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 8264961083723387158552) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 109955995140154) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 1098966279136378888) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 878288798956634136) (lf 10403045515) (lf 10403045515)) (node (lf 7583834161) (lf 1008893184392413214) (lf 7583834161) (lf 7583834161)) (node (lf 1990867) (lf 1008922871206674496) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 7674674273965792755724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253525) (lf 107214598045750) (lf 1253525) (lf 1253525)) (node (lf 136901614297257) (lf 819747494782418984) (lf 136901614297257) (lf 136901614297257)) (node (lf 761883) (lf 1008922873220038740) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 801730904363253796) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399830) (lf 1117004870861127756) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 112158508154926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 134154579869812) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1098992669026058320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 3959808043) (lf 927825091357048856) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 109959619084346) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630988) (lf 7231916385199915925512) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154239495) (lf 83571205759000) (lf 3154239495) (lf 3154239495)) (node (lf 1466517) (lf 954849988058759198) (lf 1466517) (lf 1466517)) (node (lf 729159) (lf 8855355999663247949896) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 792721504877281294) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282175639) (lf 13086752826) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 900812289283194920) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 116009886015530) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248944352) (lf 1044926383753330726) (lf 17248944352) (lf 17248944352))) (node (node (lf 319523) (lf 1080987063388209219) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 100059853570102) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 950373881993625642) (lf 15638241445) (lf 15638241445)) (node (lf 3506487) (lf 9002803831672416895012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 7315267597) (lf 9150503878454858579992) (lf 7315267597) (lf 7315267597)) (node (lf 7583965263) (lf 116556688949306) (lf 7583965263) (lf 7583965263)) (node (lf 110621361578709332567834702) (lf 6493893502061884063756) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3288457229) (lf 1008913529518686238) (lf 3288457229) (lf 3288457229)) (node (lf 93696104703966975552176150) (lf 7822320294045380313118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 1117002667073142856) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 9002803819577788989454) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832560971784) (lf 13087260730) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216672799) (lf 1008898683830009896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 1044957718492545036) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 855780696961564720) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 136352529105016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 1116992771199598646) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1062972119954849848) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 1153022671085568042) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 9003074054247129382960) (lf 1138821)) (node (lf 31338833158153) (lf 819738698689396760) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 954863184882860086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 738678308946083848) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900803497552822404) (lf 3506557) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 1080947481909264408) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353741) (lf 954875276826345536) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 8707601870102859120652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46730922074117) (lf 113262784528430) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 954849990743326750) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 954876379022393422) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283577) (lf 1044923084413141012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319067) (lf 927851487487967304) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 123151745286190) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 116009886548010) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 140749837697080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 83567179153432) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132620) (lf 123151745286202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 7674584199774221926408) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 83567178965016) (lf 13624500363) (lf 13624500363)) (node (lf 16107577512) (lf 86869874688030) (lf 16107577512) (lf 16107577512)) (node (lf 64327135043605) (lf 116556688949312) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 1153025967607234572) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 16711622809) (lf 92367432826920) (lf 16711622809) (lf 16711622809)) (node (lf 1007691) (lf 1117009264277127252) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756268) (lf 936838893184614436) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 1008919579315667022) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172895966150788) (lf 1008922871206674478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 950352990869733412) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 140753327358060) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 11476942986) (lf 1116976278525181976) (lf 11476942986) (lf 11476942986)) (node (lf 8781650092566125265038) (lf 1117004865827602490) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302051020) (lf 7674647250169005228040) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 43432789794827) (lf 83571339976728) (lf 43432789794827) (lf 43432789794827)) (node (lf 1515669) (lf 86869740568606) (lf 1515669) (lf 1515669)) (node (lf 974931) (lf 9150512912042392404040) (lf 974931) (lf 974931)) (node (lf 68727329300565) (lf 1044923084010487822) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282224791) (lf 113262784528442) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 92367298756648) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389402717) (lf 950373879711924232) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 801734202898137130) (lf 3252619) (lf 3252619))) (node (node (lf 1368227) (lf 123153624596515) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 954863182198292534) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1098994318964588586) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 1153051257985663012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 34637904994343) (lf 8265069170114444247064) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 123153758814266) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 6272559594774731063308) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436219407) (lf 89620801880094) (lf 5436219407) (lf 5436219407)) (node (lf 101717107859607) (lf 900806795349000222) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 8855365009061525962828) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 1153029266276384782) (lf 8523800691) (lf 8523800691))) (node (node (lf 7969714099905612644488) (lf 113254932701248) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819284126) (lf 100059450884142) (lf 12819284126) (lf 12819284126)) (node (lf 1826975) (lf 122606285078542) (lf 1826975) (lf 1826975)) (node (lf 3440913) (lf 1062946279820984368) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981128999074) (lf 6715326495137909162008) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560226109437932765320) (lf 8265042165009354391606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 140752455188542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342661) (lf 1153025969620500522) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 8707800052675719594040) (lf 1335431)) (node (lf 57727649128457) (lf 954846689523777560) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 1008906380411404342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 801728703729385480) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 401449) (lf 756691602709479454) (lf 401449) (lf 401449)) (node (lf 1080987069898670280) (lf 112158508154944) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 7010528436916257636364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981044251920580612) (lf 123158389325870) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 1008893186271871006) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101272265) (lf 1008919574685155406) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360888) (lf 7010528441314304147476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319061) (lf 1080973874818842696) (lf 1319061) (lf 1319061)) (node (lf 97926681079912863791333380) (lf 8456241198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 116010423418930) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 140750240350270) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 954846689523875864) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806795) (lf 8456241210) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613))) (node (node (lf 630797) (lf 918841536568459288) (lf 630797) (lf 630797)) (node (lf 11289668611578869858322) (lf 8855256897381701435422) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704738771141) (lf 123153758814272) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107210014896) (lf 8707800028486463782924) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 2080579607) (lf 2080579607)) (node (lf 67623924949035) (lf 9150404808059149271080) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827037) (lf 1080987064327864416) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 1098968479770247204) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104910) (lf 113262784921678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 123153624596526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 140752454975524) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 6494019616045590200356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 3288686629) (lf 8265042148516679974936) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412365) (lf 1008919572671742010) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1153025967338799112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 2007205) (lf 927828389891932190) (lf 2007205) (lf 2007205)) (node (lf 581655) (lf 8855392028460266979400) (lf 581655) (lf 581655)) (node (lf 13724936103172250566740) (lf 6272631653468280750094) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759301653) (lf 131948912074810) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638576148527) (lf 8265060171711282511912) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 122606285062156) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 936842191719497770) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 123153758814243) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147973) (lf 100063880101942) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1004407182319927344) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 7231916403891613597738) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (node (lf 25841409253391) (lf 927825094578389016) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223433) (lf 136347764326458) (lf 6510223433) (lf 6510223433)) (node (lf 131957436235982) (lf 747685508469276684) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5436219401) (lf 107213658374184) (lf 5436219401) (lf 5436219401)) (node (lf 7010591510958326464662) (lf 9150503881753393463326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 9150539935839179931724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 8781695092272004923406) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161560200) (lf 123156241842240) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047669808) (lf 100063880069166) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 1004407180038225934) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3358995) (lf 828760198708920370) (lf 3358995) (lf 3358995))) (node (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 6272523563778688778248) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408201) (lf 9003074050948594499626) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1153035866567475262) (lf 1597587)) (node (lf 92919941079177) (lf 83571205586968) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 1080963974583681078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 936836692550746120) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 925745) (lf 756691607272882206) (lf 925745) (lf 925745)) (node (lf 942163) (lf 1080977167783411776) (lf 942163) (lf 942163)) (node (lf 141303419363505) (lf 6789194529629104635916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 13087244334) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 1080950780444147742) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1117005965742243918) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 8707800032884510294036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1810573) (lf 109964250038344) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 109959619084334) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 116011631378500) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1098986071956291652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123428) (lf 83571205685272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465358) (lf 1008916274136809530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 7674611221371986198536) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 86865714036766) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 136347764326464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 720657313769357326) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 107214598537270) (lf 3691241495) (lf 3691241495)) (node (lf 11585104751532957843482) (lf 954855485616898088) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826971) (lf 1117024657305698416) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 801732003874881574) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 1117009268907638868) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 131949851967534) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 950357389318963242) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 1153014974101405732) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 7315218469) (lf 900803496814116888) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434569) (lf 113258154016826) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324271) (lf 8707800026287440527368) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113260302033034) (lf 900827138461597726) (lf 113260302033034) (lf 113260302033034)) (node (lf 34638441930803) (lf 1116979577060065310) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 1008916276150272072) (lf 1827033) (lf 1827033)) (node (lf 16712114389) (lf 7674611224670521081870) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428896601853558792) (lf 8322048058) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705583) (lf 9150539916047970631720) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 1004399483322499084) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 1098971778305130538) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1117024662070427760) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 927841584031465526) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 1062972119417978928) (lf 7986798631) (lf 7986798631)) (node (lf 3506497) (lf 9002803834970951778346) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 954846692208443416) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858317001) (lf 927851479636181056) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 828750301762093068) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331226120) (lf 1008913530189774888) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653869361651826838) (lf 8265069173412979130398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1008918475039309900) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 747685509006147604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959676955) (lf 131954482479168) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 123151745237038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441441) (lf 122606285127700) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 1062947379332612146) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 918834387998048310) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 720654014831771656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391821) (lf 1153022671488221232) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p29883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6436e85a8a1df0a441bf50ed8e4e1cc2875c52102e143a632c873aa1cb159c87250e7912a20b2857c567215d43962bb882d112a42be3c68893215d438e29090a8824b159c09250b18a02127485847c98fc61f22870d03121bf0dec86ec83521b720dc3ef50d98a3a182c38e50d78e4640c486690d5905a434e44a8892a1a3159c37a834f0e71433e4169030a19b159c37a83670e71432e2838576a1931ce4863c893112a43163eb837a824b153c84b90b7110e1324444882f0aed0476092811d0041430e1dc83f2a183414439850bf9112221a85ec569068e05fc0d34815902a42ee44487f6902f21e440b50b985920bea85bc5670e46425c39c90b5910e42ce4448896a16312d40b1881511121e12857c1a709b21ce2856c14302e142ae398857720a3414444350a9828e05c2853c0cb01fd42963618730a14720dc3ca50a180de03fa84fc37b213b1e3484dc8950fad42661a683071f05425e39187308ca715ac32950958a22157c25e50938aba0e7425e45eb862614340b245e98bd617a427b475b839e17ac3ad509190fa1e2641b878887af17141eb86188f6f07443db427d85c6177413e508b801a02f2843c6b1055541fe3158250a0fb1a9c2e085e7044e1852730c2dd0dfe0c6a17ac14305ea0daa433c5e7044e219a72cc1af06d5394637b8e4f8a3a184438d427d838a07ec13e81e29c1b0e14206839a9aa3067c81247ed90561fb26a7c7a30f31107e20f8546877b0ef4010486f870a12bc1cc475b80da07ca38fc75b10dd1c5e38b84e30e3d1dfe312864c8e971d2c00544278efe39240e6907d0efe39240e68d4f1aa20b547068e4f005600cc6fd8e59084e397c12d8e50884f109c8454e4f8efe39240e68d4f1aa2393c72f826704b637ec728ce3f04ab028c0cf8193015e095431985469c9f0b54706907f1bf6010416b82c5059a39847278e51210e422c20284271cb216ec847c74d2109422e6a78d512115423643488831091422e0cf8193211318a43285087895612bc72c83af8712109c1d75085870a16ec257839aa0ff1dfc72482591c7e18ac0e68250a0fb16542e68e5f04ce096c6fd8e3f0f6f028c12a478b91021eda3afc75f0f1521c62a1842e90db1b5408c87bb8eae21b23d5c7bb10e21eaa72ec06909ed39561c483ae90d71fac3a9c85910d51d3608286bb03961f943f5874d0ea61edc3be886b05721b4c186811690cf019c0f847a391021e8a422c5910eb62112314c6270c52151a3bfc2d51c1a0b3472881cd0efe086c31a8e59211e41f472a886703b600340f881ed0bce0b741798e5d1c9e16c408282d71cc212bc37f86bb210e0ae283ec77f211e422c842486785aa38342e88e610efe086c31a85c707de41fc1668e511cba1bfc2d58593211a38fc8478e5900660e140e681ef03e201340338e050136422483e8e5505e6393c08286bb00161b4c433874aa1130b7416a8e0d0ba239843bf821b0c6a171c1f7907f059a394472e86ff0b56423c8428e5505e64222846c21b039a4232847c21b039a072471f908da11a076c2ca8250a11b003400781f10b36094a845c21b039a41f471f8251049e165400781daa0fb0cd483e50899c9e1aec15b90878da61edc433c88110cd42161668e51210a0b7c83e508585aa1dfc10d86351cb20b5c1628e0d1cc212bc0198e4f020a0adc3db874d0ef204623bfc77f05ae398215bc105056d1ef63a987bca1071edc44087caa1030e2402485d3075541fe25584af1cb241ee1c480490ba60eb271ac6ab05591dfe83d8e348eaf1d5c3bf507ba0f641f61628e4e8f5322043d4507b838e0b5470682cd1ca2041435d82e105721edc3a687e510ce41ec31a8e59070a16ec01984af0da60e6437e86ff078a397473186b10c3541ee1668e5105c2071c35d82d51c1a041415c87b70e9a211c0fb82311cba16bc37f85db0bf641e633d82ac8f731e94219c8830f710fd60e5820705c20fd400382b8885b10cc29d842ca0ef144441fc55f097d1fa643887e88c6b073402485d303b502be31a80af04a91d3e3a7883f0b21194e2ab850f0b09193e32785950ca541d60e4805704ee0792839c76b01c322543c640df81be004c070507180a6176c0f2506f89be13740c480af0a8d41b6374906b8e0e41a61bf87fb90ee21e43ed461d90c61fea30dc61d0b26186a833c2a720cb0a3c50d4e318ad6128c28784f683f3080c0fc8e30a0c715ac28c87410b0d418616781a0a0bf15ac24083fb089541260c281b287c315b482443d787c20f5c27b43f58bb6079a1f7c3f509c20fba82ec0c920b118be317862d0a8d416e28f8172a0b327b406689f8a0af061c0c48020a0ab147c0ba5053905e180e44488148c03180c2c68600a0a32224417504f87f21042406c40308a11d763ae880ca08f145c24283b9208e412c1f984010bc6183c33844d389b2134c39c504d8ada0ee41fd847f0895412e2b5848520930ee42275047877215ac242844aa08b15ac24585590b0519de1fd84288ceb19dc2cd8674a0870594820c78d112a1e0a81fc3290a4205d281ec56902fe1ca40d4903b8e7205de3ca8837113905b60bb84e502d940e60568254a06f022c1f850358a1a0c343825033869a40aa818c56309f6152c2bb502f830a06d2816c54d08e215e2815c13f034d40a62b1847b0a0e15ea813c5070ae5409605080a50a8d) (ReplayFast.packedGroup 6 0x72c15d41e5838e07920f1c1c703c509360e4824c872f0e141cb4399870a0e621cdc385073510f62b2843c896b127425a44b1893a12c22bcc5630af11ce62b38738835b15a40d641a58ad206920d5c56903551cee2b3873a8e6f159c39b473f8ace1cfa221c565088511062b284408877159421d443f8aca10fa0ebc1c503ad14d641b85348ee720dc3b948219106208241ec88310d11f9e44187e68ef7220c3bd479b91061e6a41dc88310a5200643188008f5f218c3d7477190c61dc23f8c8790fe120ae43c88768fe722243f947ff91121ffa3d6c8890f59207e44a881e820f225408347cf912a1f3a3d8c8950f611f563ea885a90531f5442747ef8faa1fba1dbc82b076d1d9e41587668f9b21643e6477d90b21df2412c88110491d2e440874a904f220442a459190821642412c83b0b21208e4218590904320f42c84535905214d240fc8250a691fce413853489b7208c26d47f19042136a3bbc81f09b50ede3f983b68eb31fc41db41078eee041a005c75900151d463a8800aa3671ba48abc72902fe455a8d8c5db03cf071c0f345738ac615ca8d7c13f034f15a40d351ad8a0e15d62b18574897714442ae84baa29b06140dd814303691cf62b3873ca06b1bb481a50338ad240ca871c1c12299425619490e2a10b128c84a504980664212728c3271ca140e62b79048901b15b440643a787120e9a1d6c38907591b0625386c09c5f074481c4109895204220edc1cd03b507ce0e781f283eb073c0fa424f83a2093a2c4c56b0b11161e2b585868b0b15ac2c245838ad6160a0f8c1cf03e107be0e781ee83db073c0f644c38946130a25ec4a30979130625184c087530e241d443ab87120eaa225c56d0895162e2b5858a87870e2c1e1425183a20942129c1d104a511362b6844c889315b4224444f8ada113a228c56d08a1109e2138e2e8583074c160503f828e40fa817c56f205d06ce2b781b2836b15bc0da41b78ade06da8cac5172329219e0e78866815f074405750458a2e41128d5c51d0c161c6a8d4c10b034106e62b781b8897f144c2af84a3026612fa8d3c3bb09ed443e0d28531087912fe36f84bea04f141c2b18165221e409a8d2c3fb085d468e01b808ca34315b41dc84f6a33f1c8c3a387310c161b0c38d519d8e46429438d519ba2721e3a8ccc6370859465e2f683eaa32b15ac2ac848b0b09464e4478803906e200a8c8c7e3111d445e2b59116a1770ecc82783d121761ffa2bbc5630aed4636282918c85f30be4398515d826e45728c7c559090210a28c6c8870e61462e43a8700a2a70c848a951898ad204dc0d3518788ba45c28c2c78702c9460e08581708f1b132c3c65181a1360de28bfc7d706f91fe643c87f8a2fb1324864514b8ace1ca48a54893912a159c4498738a1671ca42b3835b0dea1ce23e8d0b30fa14396872917b8996132481d50fb8c6e43ea8b4c07d22d145e6282872906c243928bbc30b22eb1bb438347f582ce1fd2259c49d096545262b491488f1b15a41bf87d70fb6225443c878d10ee069c26c8706a2e70c441bf5169a2d203fc3fc88790edd45c61d983d2a2df059c3b5516d86060a8c1bf50cb87220f3a3aac00b10561d52815c5692195206e03c8164900b15a41b3902a8fc720dc40d47758fc61dd20b3c8951009057e0b384cb02bd077e1b281dea2d71e1c3ed44bb894612ea849c4a3212545a62fb850900fa0ecc23083d2a2cf20e48b2c7e1070121864318860a2c7139427a8718a2c31f5c1bf41df83be0ba28afc89b0f6b218c3da515d8e4e1ba48ab51098ad24422443c70505f30be4443515b868e04dc1bd909d217943fe2b4828f019243fc1be5159a17e1f628abc3612077159c81d513fa27e1c12864c567219145561fd8546906b1f7c41b8835205144be251855f225d44962b1854f0e46449217cc88910e90bde17b84f505f1447e88f8700a07740ec0d351538252051c8a8c51502e1453e24e86cb0969453628d911b828e0c8488d514b8dd20d248645149834e451e84e837ea28b111406f5143a1360df28a0d057034144fe3018874a27b1ba485b50ab8ac614142a790aaa0ef128c83b513b8a3e05c289cc8890fa11f0e44a87c2a26f21d43825135a1a621ca40ec895103a136a84fc34d213e440241fc4a3107d44ce29990cca263128c897c1290a2a12fa896c56b0922145c2c147e18fc61f82895c89b1017218c405512980f60592893c07b1c85442e2b483672215449639c90d50aed448e28485f10e0d43a62b3836921d115ce28184750ae5185e2f38616a24301ec70a511f89aa0f4a88ec5210e3213d488dc12702e1446639190cca22f15642478582a22b135c0b0511380f60582885c723221640aa888c50308ee15d287ac7d70fbe225441b878d106a43d40d350cba19604dc41c81a70f2f1f8c3cb47c590f21f12887c8310f0f21e43c3510d8ab6440a857c895215d442e0bb90cca213427c0d351079112221c39950e78fae1f7c44a88370f1a20d40d385270aed431e1a790c721a1426e84d8892a1b7439c3c647958f2a436c1be51058946157425f5103894612fa25dc39d0975440609f90bc8d17153c2b187d7105a22141be85790d161cca87fc7df214606a287ec5c10c9943ee1fb8430a1f3128c25d50f7906e20d204bc1372179025604a800d012d43d62658576a1e717b4180871ca1e3)) (q (ReplayFast.packedGroup 6 0x4b7a976c5030af549fe394927ea48714242f892428877226c44e880b21ee10ec26385748c13182438d52eb8dee051c38d81731c6700f42e283e3075538b609484bc9c57032c43142098412083410182171c550826104821303fe38ca104c2091c593f363ba88389f8f12042c14fbd9f7a3f3412d8fc6a5d33f2474882671f9d18c631882509f67097c788420984123eca973c5570a1e161a972c5050aed4b8e21f85230ae94a9e30792a6a5c315342ba52af909a17f2339c59f0b4619ca949c13f0dda14141b392af252615da173c1c703960b9a96fc54f0ae914ae3c9880b0f2215a406583b30fe214ac21e41638a1a058a849c52f087505362889092807f00fc02184bc8293157c8178149030a13940a681b7034212f404f804300414b7604f80dca5b70a7c7b7502788ee409a96cc72d016e491296bc5070aed46be41487a0a1b7436c8d752d584ca3ee2969c6f522494b468cd833c8293052481752cf8ece2132966c3f9087d46de0a691b6a59713fc2848a54a27f1b2c89f52ad8ab24ab2964c63b0e4e1cca963c06f07d94b161c8913fa27e12c294ad295035914d629a888ea4330ecc90c52c38c8a1cca960c6ed0dd23092813c07b204d486603d9218a57f14942bb52bda1aa15d21f2c55109690f6e1f283db09ed4aee37a929fa53e15d295cc13902c512ce1c884b2a56f464484b501b8c8a0e4480d52b5a1ee15d2959c6e90dda3062958c00f04a54abe293852520751f263e4889ea43b13fc365855324394ab62478588a557145c2c352a9a06a44d485952a78772121c1f952a588f615e2951c34d027e421642d837a8743022c192814720a904c61d0813121094a8604a8dfca51f4a3c1f5529f912620b294ec6cb0e094a6e28e860b07d54a66007808ea52f2114038800aa52b4804220481b8e520d7c39c4315862a206a949d13310594a46241844ca34701848d1528f807a3952946c38d0a8d4a2e03e80fea513032c220527b86d249ea943c54b0ae94a162708448a1b7436c818528382ee1cf2940c293019203fa93fc35f23fd49f61b1927b819206aa93cd03124ef0d640bf882d01c246ba93ac17f24e70d740d452718f8e1f14851880591322012937c17f06c21ca4872526d90461fb41cb526b8f120592910c0cb244210fa934c6110e39499e06581a4a43705fc90d526583b600340f852638c1a1c5a06ac18b01aa06ca887c13f221d484e01b9212a4c3032c8e851bf8aa2413c8df84b08eef42fc3bb525f8e4e207a407c80f0f2e06a292ec6f50fe22262914d2290349496e07081a8a4b3173c1d352578172068292ad0f70aed494e195816ca4a30514048524f9b5a13da926c82b0e09492e1dc8448a493020c0a2816ea48f157488284bd0d860e3c83852458a5e1052921c82b0ff241c2920d0f70af148fe02183a8a47b13d40b8523b8b9e0eb291cc0cb035146ee2a584fb08d20e448dd5237875a172c2174877876621da33bc4830ced48d642385faa46711040758690a46313842798172a45f1bd48c6511f8ff220ac88f522d8ba63952915c14302e948a626b843ca43f049c90f522786b205fc8d752258cae488e220843f09ae488629881a4a43f0cbc0b6423f80c208fa903c3b1240d487689f84b4a4370d848c451a9816246a290cc1370196058490bc78723d5485606b9038a427027c05e51df890e477a908c4910ab6145c2c2520f8766032c8f5920d8ff20f4a905c7f907a144561ea83d3095e44528f4c50b0d86130c1c783d523d20f42904c03d011d481e03783f0a21f05fc887520580ba023a43bc0cb10ed480e3618718a403202c3c951ff8cb21cea8fec7230e6d47ee26c87048df30ff42d446c18df20afc36051f98a5e1cda8cbc38f232d47de2998738a3eb409405e513381c2434c402d133100921e62878878880310043358448a3e71c8c8f8c6e90e6d47be0648369035605dc39c51ed89620ec48f640398072023a8f6c38f07d50af61ea88150961052e0a582bca3af02e48eb51eb8f22202443b51d5a3aa424481a51e989ae1bfc0b251e7806e02f4009808ea3cb18dc34751e38e5247863748738a2eb0c348ba51df8772112a8eec65b019a3bc28edc0b9004147661c891c2a3af0ffc21551d582720c340b251d38dd244928e8c3b30879473e2fd88211091473601e83a8a23f1b2c2f8911ea397172438d51c98b9219322c5c5190e82162a8e3d0a30355471628c87410b05470e2a586cb2062414e82984b0a38343542bb51bf900220628dec44122561cea8ddc4b30c0620bc2ba475d8eba21928dcc1330dc545062ad9140a36f052401051b58dd246363918738a2f3139481c42bd857a04228b4c5cf075545761fd8448a26f196c22050b18a021b2c2a984b52162180c26c9136a223156c2c2510f8e520d6481d50f58a6210f2874c7551045439e2e283aaa0e341c4380507f8e961de2838c4d5079d40f61fc843aa05b19641b2873c9c1b0fdc31b842e912b1d2c3e548898c220fba441c72321d1220601c803d097921e62ab858290ef159488745638ac640b2434c54f2319218e230916890b7158c87348598ac643d242ac17f22b9214e0bf917883bf1bd40ef484f86c240f2421c563222121060e8907e840316dc70641f9840207e215bc1cb056d20de1049070835315a40d441e1838e07822bdc5630af50ae60e582b88577) (ReplayFast.packedGroup 6 0x7464018864814707448a080a300414ce637686e917d5494e0939252903f207c42e500f81962b62806c38b094a13da805c63f0d1d1a96805900d0d4a4042805c6af0d52402a7fbcdb30a2a45a49924fdf89ba13ac0b74fbd9f7a3f7c13282571fed3f7e807825f1fbd4cde2ca859b0c3104260a08108a47b138c91e41cf83a6073c17e52c9868e4b22995c55f0a2a4caa99ac05d006e0242999c1271b66157c28a93250b9e0eac440933185a205b2997c2a11665497e2c3858509221d0a366c49d0aa21fca363c6cd0d8e0aec3de85908e071c0c264870891af05fc92f48d591aa235c01048ef91de23c4010532d828a02140b7532b9b6604a499285cf034200fc1d552538116494a992c129107d4c86093832b02e14c461a49310a16f1ba41aa90b6a6231ba42a886cb216d4c3628b84850b094c2e36193038ab64c0a984c5550d960e44876919109614c162708584a607143c0999102a5fb0a6c1bc452d8ace434c40e852d23c14b2e2a884b2a5930d0c1a48abca5370e3c6f3527d8aaa4b2218ac50d0629475628691d4a3b3140c8ec50ff86a243fa12ac1d104a949961a79310a3870da4990502d8dea40b28bac13f24f91d6627d91c2894314348ba41078942041a1c3c3870eb10ede1c383b68677173c19d52398e4643428d1c22523453f1e2ac8fc6a3af143496551af8152093a8c7c56123ad080601782008973143c25c4d69838235a285cc72906924782856c65721261cea81bc72306aa43927e8c79503513f0e2b9847510663ed643086929def03842b48727217a05fc268881e910f1ba444390969d5306ec8564e958712157c725c133097938de71b890906ae249a71bc34506862412716c9dd221e24ca6f8c5070a0226ea6f7d2b5111d37b609390949bd7225c85f872c9b67157c6d94de987120e348c74de78a1e155c87c4de5871236ca6f1c72b0a8d377e33884509b2308bc0ed420b8cae032c77b42098a964a7a0fcc2091b2207e47da820b1c6d375e1b08dd58e7236ee26c81a69b6f147c1c4838b0c1e40da6dac361247126364c6845708d2263a4c6c9a108ba26326d9c5151c59367674f8ea904b63a526c8c2091c963f0c0fe8fd09b0b0e241c5929a9af708c42774d798abe12f26bbc513097935d629084a507161bdc0a384f69ae325b41c889729adb26ac4cf83911385112e18981628807100c22544b98aae12f219dc4b907590ce619d85330671178e2f1862d0b511cd614f8d6c8e5f1cbc29287349adb18f43474d698ab64bda6b1c0cb03553586292853320550ebe02185cb075d247648e891f0b5120de2f3821b0b8e49920e3c1c7106d21b635d886c9abf46bc2fd4d5586fe426c39e4d5383a2094c2d180208a7f14fc6c64281a6120a0254fc0a3049d14fe6ca82571b2113be2e384ed8082076a140d30b050206646ce4281953e0a0429f84ed09de4c2c6aa8de32666354c6af83751bbe09a46d982c52661357e6ea82671bcd354e276856b09be354a6aac4ed0ad6137c6eb826304ce36d46f68def05ae354e3a287470d461c6a54fc2810a7e35846af83752616358a140c56d0ade037c29f828109da13bc9858d771af64c3485c932e8a7f0b34140856d0ade35c414092fd1aaa09a412e8d79108235d229bc5e703dd0bb635d82ba850315ac2b7853705020bb4981874485db35b414085371ad2354c011853f059a0b3c16182d11b6e36146f28df10d7604142de8a9f05ba0bb415c8dbb0f1607f43cc81d69ad7179c17681ee9ad315ac2b793049acf05fc8c44d658b8e08dc01d81da9ab308ac9924281a6160a026abc1f705512a5e2fd91af03ad0a0654b8d631ac20dd46af8d6d1ac215ac3a28747265a4cac99786fd0cf61a7c3588d651ad20b5c6b58d671ab20a042eb8621087216cc10885fb0cd2209c4234a979aae2a5c6f78de39bc60dd46f44dd986aa0d245614a979aae37ac99984ed0ad6137c3a287470e361abc3068a97054203a46ec533389da13bc164933185f64c326f5cd5701ce375a6abc4ed09de14fc996932f05920bec98680e91bd514fe9848dee8a6f355c29f853703420b5416782d91b1a36b499782631b294cbe276856b09be1d143a386b10e354cb62b586b50e8d4cae2b586ab0e8d4ca635382aea62b15bc4a3898b06c2236a6b7c0cb1add4c362b7931526524c449868ae2a6534c542b78ab317d64c9e1b08bc685e70bcc17682daa64b179c03081f2a63f195c5d641ed80ce07b2984d309263d4c8e0658b8aa6430d541b38b70a63f15bc98f8b8506aa2a8298fc56f068e0d24557531d80c207c298dc0610bce07c2887c6f5221d353e6a79300a63316f435d86d0a62b15bc98a931786aa0d3c1a48ab0a62b15bc9848aaf069a2de2989c12703852a7e2b783729533152c9374a978ade2a5c2b78a9f15320d845a84a9f8ade0d1c1a48a9ea6230d9c1ad8abea61f0dc417d530d86b230da985c56f06e14c262b7835306a20d14568530780a6079a982c16b03854c0e19781c2a603015c13f9300952f2cf454b835516894c062ee81e49ae3037c6b852eb86461b7c975528789f64a1a97fc4d50e714bf62b6856f01bd4bee2fe88290f4d4be602e80daa5ef146c2c3466d8cca1cea1dfc66d077e112297ac65508a14bce1f185c5007a0eb2975c521025a441497584c0a5e3070490852ef8a0611742ba52df8a06))) (q (q (ReplayFast.packedGroup 6 0x1e3c26887f2a5370a3c9ac520786a228826f5c3551bd546fe39383470aaa465e39990a19122217e3f0841785360df207dc16314a2105c52692d92826292436584ff0a2e11cc05b829f2536465c403876d10be17b439a86552822428452380cb237e10f407d838f240d504e0b18a51082e293431d9413148e032c9668a12a827105c96c86fd090a1d0c43c50a1a096430c05f90a0a8230fdc1fc8a47090a492a8cbc63b08e60a7c94d885f0d25105e0b18a1302c6294496c8a530e461ba424885170aaa03241b491ef236a132c26b88971132226c44e86031056202c85181a90a624da452383b9082e292436584b1232e1c0220bca53082e29429b4c45b0879105e8da88970ffe155405b86451bd64fcc20b52d982c64b64528526188da0fe493052d982c6284c5298163148611b4374872306d21ce444b929b8ffe02dc32292d926d2104c361929b1491503e374884ea81b143c886540b89aa40f21dec38b0779502631b872ea80f1dac07f54039de2160476952cd88e60a4c966403f8a1e00fc89a53b5855a40229ccc0b71d794d263749348a51f12141dc8517251e430a9a5c313026e500a827c39118c9058e9a59399062604dc28691b318f61ba41aa889326864ed443987830ffa1b0c38385eb02c64c0c2f6806f18ca154425780f100f603dc8278c45218631728d9c313026e46cca02d3d317894d2e9a59398a8071bb41a684a128031f6c1bf53ff80f6032c1d992170bd54ff63b880fea1231c2484885eaa76b0c4c28686e906aa4ed29fdc35506a22e129a5c31322b604dc9a553f9826e4fe29a5d34b27f34f4c5c25399826e4e6461a91b319854fde23980b70c7e10529fac0bf0caa412a9ccd39902fa04dc9fb8137236632bc9b5878f27ea359a9a7c569269d4e669818e4b071e1b0c287855b0c8a155409b86fd02fa1cb405b8885111e4e64070880308a611b422d84170b0614c41fb87432312069405f93f906c2309c8ef8c2aa7f3322c8ef8ca4a69f0fe4065845b269e069426687f30f1d4fde61b86e923de2dea9fac35d172d4fce1c786c31bcd4fc630786b882fb1c8c3938c3680b301640bd817d0ea31d443be8110a7df1bb41838704a7db289c183909f14714f3615185f30f194e2e9e6938aa7d30fe436644a1862620ac3c387c5094240d422585eb05ca0ba435d810527d14fae14e828917654fa615d87b9038d4f9e09993d8a7cb0a541c053e386264f8609b93d2a7bf1b2c39853cda79a0c4c09b915b27bb4f4c5bf53db8fb214cc88353d78aaa0dec9eb9108a7934f248da8cb6a79b4f3461753d98dc220fa9ebc7d90a66191488353d586a20d345b953d3851e451a9a1c0e121a64d0a9e8c16708854f3e3f68398a79b04dc8d98cb6a797202c40c53c9868e0d745c753c78626456a6f1c5a70b460e346f146138b32167c3094ddf8b3e0e2c2d1838d1bbd4f1604f93bea78714bc20853c1845e13b29b5c56902fe1c9c9b553bf80ba03629dec04924594eee1c88a36a77301e471453b780f638a21e0c3c1004149c6938836705c94ed6382887301c2434c8fb9188a76702bc2a353b1813e03622cbc5950b2e1caa9d7c0c916fd4eb609b91eea26b143c8869169097110661ef88810755104e20985230831439e89a91229f6b3ed444643dd87ba439a8a7c4ff229d4eae27184e505f54ea635e872aa74f032c21e53a58f9e0cf26f5c7231bd54e8e540839114bd4e869cf8f8a8b4316542d086e2a6ef1bb49bb539f9e22056c71144ed8ba213b29cec5cf008639529cdc13724cd4e662aa841923261cb29cbc7270e4631d29cac64f1f5d37ae6f591b491af15a446b539389fe142466a5391a1ee115c97043b7876e0d841b48b7e876f0edc637538f8abe4d9e83b9366900b1e44402538d8abe151a9c5ca3915121ba442780c914314e26374935ca70330649599156a55f15549c043b786ba2ee21c3c3b7255d016e24e83e509622074082839500b61784088877b070d08fe11f8242a70f33ac90d8c44a70b0d746b3538386be4a7a9c0c727258508fe11f808ea6ff061c0a5537d86c2478a9bdc36917054de632280b708294dde3748c1ea6eb24dc49d8020a6e70da45c853718a3e446a9b5d0bf0c06155427f86cb09624dac366505388d20e448298574a6df01ec8f4536d8c8a1cba9b5c4070e594da636592d9a17e1ffc2aa864525b14d9e84084c2a6cb1b0c8975363848e0cfa9b0c53326bf03240d4535d826e455a9adc34d068e2f6298bd31725922b4287fc17f21fd4d661a9918123694d5e05b80fca59b196c966875d0d1d4d5632c83531aa94b3632d92cca6a745641be5351801a003c06c50c38a2e1214861514781920d448a381aaa0273e0c2c09012a0db0d5444984cb20d91e360bf83470f1a4d129a7c3f901960694900843ca0134024808534d9ff63d929a3c34d026e0c4c8ea903510e621fc07087e1268d4d2e09b831306aa224c8da8899113a1e1c85185eb01d606aa9a4c355221214cc8645347835603ac1bf534582fe0d1c8a450099ede16048045017a02e3e2a922c5252489224e374835506fe45243eb853311254d0e8f0853323113ffe1a4918121713fee7fd85811ffd41061a381371ace41042f55017a032160480b534181fa1dac99fc0e121a606a429991e09c97156c2878e4aa67b14341898706a67705fc432c3471fa1) (ReplayFast.packedGroup 6 0x2d46d9910d26660f7c99840b581f603040e0855b21c6016c28d85851ad212cc05a8307181e2f3c31d91be816b03ec06081c11ad2146c2ad858500b6438c06284b3016a04fc1a680fb0182438c02d82a727ae0f9205acbed016a2f3a259c69d060e303424484b28d3b1a74606909f18c51a760d184890d6a0dbc259834d21323d9c19582a116c6443c59f40c581f603040e0855b21c6016c98684b3060e016c06080fb21c607042ad930d09664844929813f069a016c9eb80c48967303c60092d9179d0f9666c8c0f0a1217c437684b2818b2d8463293cd1a5102ce180910880b703ec060851b0ab607042c28d6902aa1bf402d90e307ca1d0c99c8489018a1a743638945184e30ac4a180b28d8f15a40bf87290e72225c9b586cd07f2328a062ccc30d96031234ec367264d03162488489191632941c892612796031202dc7f1018203ec87181a30382156c1b781270a3616146b486fd00b60c040b881350e861544357830706aa1ba47c891570dfe42dc5eb405b8fe2030407d90e3034607042ad836f024e146c2c28d690dfa1d0c22981550d5e1ad434e86a9100a04fc1aa86e900b6443c7848f911f2a3e4c93886cb12be25742eb8621020a1b1a402c35520263d9c19582a128222ce23f8c0c101f6438c0e0855b03460dbc28d85851ad21bf43a1935b09121ad43f8815500b642647b386cb10030cac1508b6c8fe330245ec92d918490f9607d80c10382156c28d86fd24bd0f661c880c486172f941858b4c879f15441c885f1142d016e1a683070dda13fc2a892c500b5031627f85510961016e09f86ed0ad213fc2a8870510e621d407087c30c06016c0d540c187b2030463780c518320e56183909e818b201407d8405028e03141908800818b20140608cdf0fe231ba060c80507b203ec1ca80c10d8644bc9c980c508da2d7418386ff17a2302c1c883ce818b30fc8878bee81830e5437483b7100a0f6407d8155080a03045ae8301060e20045e8813522ad03069c983e5221e03040628c0a87cb4e4c61f80c518c10e56374880501f610140a38b5d060220041ca881308da2d7420280fb100a051c180880107ca1bfc9c983d9076e0e441e780b705364ebc9a043cf8dd242e48ab889909ae0f3a409c40501f620140a38b5d060220041ec8c3f19aa4c4466e480182523fda1f2c3d90dd20edc40280fb02aa4e4c06080c5072b318442780c9175d031623686e90aa20e4425888131032200407090d3267e1874072873907a214cc26b81a681834e4c3748991187e264c66a90b9109e455c2a88897018a030409d860309620f941ca875096bb0f64838829b1ffe2dfa400c8131032434c40093c30e7120161ec80fb100a358c8d383d905363ffc449813f17a1201607d851f100a1b0c9928b5d1a4e1b2c69e4b5d81f6147c40286c3264a0f648ba831116b945d607d851f100a1b0c99283d916ba0a847ff8c610d9631b2402c3b707b203ec8ba8d63100a469e637909f1831358e1808311060e2ccc5e8808b2702049c09a905a900b147c402924d1ac6132c26382a7054237ac6348b4118ae022c953517587b203ec8ba8c6f1a7a1554a0b81270622457c5b4517587b203ec8ba8311024e457c9ac8b66a2eb41c49268b7e9ac71ba444984cb283120169ea92b30a3e45d4402870501164a9c6b14b5d87b203ec093915f16ba50445b346fb8df6469a6f5c0cb07f237aa402d3d525661c14a0c882b054e304c4028d369ac721cc070932f1832345c09f8d62a65f20ac4398805267e032c6015175a2ea0c441838b32a2eb4f549598705283220ac150932f100a2da288cc28f05422caa02dc2e905ca032c02d440381920da499f43d9996a0f645f18cb722322274851917487b303ec9c58cb5080a32dc37483d9194e30bc9e4936b112d0f6609381470642416c044937f12f625dc04280210a3e36cc2af93d908320f64201884f185d100e05f80cb080632729c5ccb50aaa03ec641850927162f8ca0e8ca707221b2c258881301c245d68ba8b8ea83b2f8c28a93250d8630bc39392270f1e42fc398538b81f6049c641846d196a1554202814706424e2c5a585f71fee329c1c886cb142d3fde2af85151fee22040b9538b81f6320c2848cb50aaa10149c58ca707221b2c2588817111630bc9578cb4a717157c28a81291fee22041924a178a12285a192c147064a05ca984c247175d4b0e037816ca2bf051c045832520b541ae2aa92c29013155487647f18a1234f49848d268f1b051c190817281f703ec9c54285a2be0a12259c34d20d502d615385f10f1902ce2a884ff093a116c1fc856907660e44930880710121ffc30187f1082212cc09d813d016a02cc3a853f58dd2434c99f93f50e79504e28b84850b0503ee07d8163152a1ba451f884f0192287a926c6e92172455c44c84cb24994da650f907186aa0a3c064837f267e1f5a6f5c1ab24024da250bc4b11032180c30e887520e103ee07d81632826285c6f5541b8be61c0aa0cd0690e09481e1aa9206a82f0d1c876915906f550561538380a8274c2c6f5509da13a06aa6f5c0fb0aaa058ca0994150c8a37aaa0ac1631481504e87f90b71441504636593598aaa42da8a3c28f060e04fc8a3534f86aa46d250bc6cb15020d548da889f0fc20df41478a16879f1fe41e752d981960fe42aa856902fe0d1c39381a9269e)) (q (ReplayFast.packedGroup 6 0x5b23e3c707062612cc02c90e315291f0e1a6813f22911c1e25987070f72146c2b8805917ae156c02d858518a2114c2458481188a251462e47b980b22f5c51f813f27a60a6c9a54707896601648718a95026e50121b9c3731f2d1b160648b768967016437e81a30e8a31ec1a383711f2d0e5618983948943216497e4395868e141409b8d6720824d14070882d01ee15ea02cc13d00b104267cb81a306e103ee2a9809d8d9643b202cc0fb024e128436280fb013a4f5402c830106220c1c0b6893112662f4459980870106016c0bf872720ae2fe42b081a101720a6c010837d02121f5c15893a480b3055425983950aa61b2c02c941717a10e56605839518c112ce9ea870702fe12cc88487db225e20ac36188188e0f2f4405a8db3225e312c1ce86c3187e14243fd44a18d8a03ec04e86fd06421d147c7831116d227744ec8321024e016c9bf816d1a02021c041802120ae1282362c8150e122f64101c7090a0a264441c87e1106220ac41687c301c21bb4183834d027e1f1c5a4903305d21c1c1bf81ab0d8a05ec02b85db040609c415d87b903c9205638480fb0642454c2a78505013a1bf43a2896512ce319c7c7812722364dfc365831102da147c5a280870106311c82b802120a6314c250c56124ad061e14780fe81f7061c04e80fb27da02749ea8313026e456c5e8837b0fb64f4c25040fb902a03ec3848a22902b141409b899110620c4c8ad93d316de128609b86ed069a12820c3c09d0dfa061c18981370a1a456c40a899110621e1c0b2806f0e8a3e3c18f93b91689218e14d8380902b0c4c8ad8137013a4f720c3c09d030e14144c888390fc21c2450883510ea30a3c1be47098a0a264441c87e1105e42fc41687cf0a9e05fc1a388ca830f28e487f8a18818b17c42a7863d053a3f0a059c63d1a0902762b8809d02aa146c059934f112e180c06282e70ea2154c0c3914f00b2042c38489428ea3146c88890e30ae2124402d933317ee443c62440b3813a146c0aa80b300b2061c8718bd88167031404e851b2222123c05940c5813a146c0aa8571018a13fc02c90e3030e250c5e991950ab2049c5e485850be211e424082a7179a0ecc065881510c604d459891eb06564b0c88f41878d96154c8769417110a223c18080e10fc642f45f0914e818b027428d90e3016615642c28481018a05fc1ca818710ca30320c3c395013a146c2ac85850902114c8ca812d220a379425c86c3071e0e94211842103420b440c481870ea205c4924813520ae4dd485e892924861e42062c0b3013a146c2ac85850902114c8ca90e3018a30f462a8945179d0316059809d0a3615642c28481232a438c0968de509720e942118421018a0c1c1a6813f034205e488440c58a36248c8a092490ea102ce04e851b222202748718571018a05fc1a383950166016c5fb40b38a36155c09684b92206173c20c816f02da04d405940c58ae2233c04e851b0aae04b425c80c52205250e05a8bca919f02d462448cb8e4e0cfc1be887f84b61cca432cbcf10ca3002402c7e106f91e16153837c85cf1564247858480b31b2c2a984ff093a15a43768307069a04fc9f7913f243a21cc1c2803301c21f0c40e903303560b9c02c475f8ef204423a8c2af0ea20a7431e8f6e8ea32cd46028bf1054238aa384c32121510e4e0bf8db4813b027409ed34f113e1f841aa8416813b20148ca8943091e194c8eb809d062604dc8ad8c67188e154c3659091168a01ec9a385eb17b21e143af831f0c0621fc7c384b1078e1c2204ed1d7119e232c5408a5f1482154c365817f068e43b4442888f01c23bdc3f190bd035202748a784b1027604f41c98750a2cb0a6c8b25091862601fc2fb9090928720142ac91950dfa1d0c2c4845309024914189915b188e250c62f5245951e29dc8df8a40a41702fc0d4516ba2d60e028fdc0cb267546fe06582a72675219615380cb10c920164028a6b234f0c4c8c1d15b18a545d688387d8a21b019c06c440f881e4fcc39650b78f2a069a4c9c82d132640ea809c505132137762ac8ddca01f154c8a74f91873a36ca784d071174d377697b85851ac7123c3a148158d96154c1d985091ac61c0c180817102ea042c037914f102a0f4a6b1c5530a1221d443d86030c3a453c8b8810b00de05ba66ac4e70a8d303e2a990ec98131c9c9a9873097df1564240930522b92fb615380cb1fa12f8609a918296c712042c243a38746379a5aec47725d92cfe90588308f8f1bb409f82e50f8e43dc8518b3e8ff70d349f787fb06f52d269f7887310fa038487b8b3fa066264e29385769323153c2bb495fa4b61f5a4aec351069a2dda3aec6910eba11024a2c0cb0a121bb41a6813f0a5606aa4a1c13727fd207e8b2887e9033132c8fd48138c8a02dc922906a900b15c405a47f190c22232363c2a307010f3e23583ce8d3b0c1c1898a2a89670d1c1bd43e586220a841bf40fb8a0a030618392a280b703ec060805b0a3604a40e084051b66156c2c2910d018b173c20c933080b7016c05a80fb018207042ad8c2d02fe438c5f08359027e1bb428d85851ad21bf42b480c5190214243a184530346122464d900f0a5606b2062c1c10ab630b465687270aaa146c2c28453080a4844929930d19522d2464d863b0be60a941fc864f055e377440f8692816b03ec060851b0ab607042c28405024e) (ReplayFast.packedGroup 6 0x20ce28286e906aa44944198577206215ec293852519b2119439c8d0f113a0fec8d991de90670d5428286e9224a0f0641690d3267e42e439e80bf0caa42441d2c0cb18b90c960609155054a0c946d9838f225e1b0c7c881290a2a14141d283c1106626445a48d42906714540948f91225e1b0c6d9838f074a20c420084752485100663a87091a850f0628a81291f2244bc3618db3071e2d4c1d2c5050dd20d5489283a50af611dc23d8ce2874b14143748355224a051c416883101c2434c41587f923c21cf438285330602069c0b984d700de266c671865917390c968aa82a5018214144398325132238aa192c2a522aa3e4489780c110e62d4c2518561074a0c942fb856d07f6120c21786492752063c2a343259b660e3c89786c302520c921d2c8310ff20a948aa8f91225e36cc1c480c110e62d4c1d28505031a02e4211911f0bee15b48a08f830db61cac2d283c1080117de62f87091a410c9641887f9105a1454282845d076620cc1e885f700de0c945b6906d2155447e6d9838f025214540a3845d07660f44190911e96a733ac3848c4690e736cc1c7912f0d8604a428a81470a0a0d5443991030a0a1ba4416883101c2434c41587f923c21c142998301034e05cc26b806f133711dc1e848738a0a1ba41aa91251b660e941c4912f0b9e1b0c7c881290a2a051c2b0899b23ca21cc41687050af60c04188845308ca05cc5a98cd101063e0c36d83fb077e00842d480b90c9210ba8f2d0d3217231128d9d0a3241543ee656847720b736cc1ce8c88931311dc23d8c8491af119464d47598a9e425a152c505054a440c23fc75908fd20ce3fc882b0a2a491a3acc82d21a64df40708db5172d11fe61b882d08062dea152d155024e14141528991206232240a68cac854b03048aa882d21a60a949be8cc3105a434c9be80e10642049c7c18758854b235c419886110721dd48aa80c103320c840a381270ac2309c23d915f20b62cf403782a501fe11fc0658c2a91af20b407080c122aa0c840938f832366235c6da8b9491af20b4869937d01c21d662b0898923ca1d646da8b8c8eb31c9c2a7882f217e20b424e86cb0eb2235c396838f21f547960a68c8a9313051c05c80bb131146ce8aa8c35105e47940cc8c2d1862309c24691b29313322c4c4898b20b6021401051e5824e053461351d787f611328d9d0bf0d961d641c79409085945de23d857aa2ab15c40d181c294470c4c511514fa0a21cca8a4c77d0fd544de2a584b0a2131c9c376c63d0e651b161fd8483085d030606092c10dda1ba499c870917b103060d185710386049c2829137221203045eb86c5109e3092884cbe9186a4424913814d01c232244169102a2831584251841f1b6544de89b820384061c242828991105a434c9a78bd8a26f14144c8882d01c244dc9499227186d44de2828991105a03845e38db516e1447e0378172a2132fa465692791869440e23b857aa15340c453f50998c1e0faa848c3fb252141c62b69154a0db1194065905782ce0384299852f245138ae818857b1c5634c2829c0cb2449413e05b8100a06736d45e2502b8fce2122805c0cb24453ed614f900a9f0704849bf447f87f611fc784842f0caa47926dac17f1b693c261fd847f24953bde03d80fe9c5f11942a68575105a03840b383f9019648a2715c56108a6119423b8d2119d60fec1ce814d032a10aa0d2c1a52442149c0b3882d235937763c980e1101620b49714db5819249ca59fc45d167e4bba603c5f11f850cae603889682570cac0954c498cca2e422f9c5f322ed30fe0a0811f02dd301e89c833e980b32f49c48c3097e7009c2dc81d697c301bc1e9433b808e0cea5e4c2691edd2d8642c837c969311d42bd4b398ba60eb23eac7d50f4d2cd625e916922052cce92a87de965b0dc47c14a79a77628ca383c5050fae1f7c86990f70e0d28ae1aa935a928b0d1c1aa8c469287016c64b4931876611541e8475d8cb61d72494c5cb0c99248e1ac87fa8c5718ac71748cf911e43dc80948cb8b4a1932432c6371b3a09841338fd290a70ecc89b47fb8a9e40aa3dcc6b10e911a76355864e8967017401043cf89fe4a721d0c6cb079d0a568ed914082133ed439740b58aa629e202cc1090ae20e8414a80590dfa068c1b784b306561fec84c80b489670e8402c869d09661ee488791b31455200609b813f14550e861d090e302111fee28d8ddc8f87009c0eb410989660d5437e874502110e8602c83a1062628fc3e184b306aa1f1e8a190b88f870e8418980590ff50e86259805907420a6c449813726d10e8637e84b3052a0c7c7c787430e8a01648a9851b02560e8417383a91f0a41c47848b9d07222ec21b9cc45209e314214ac059052a219414a84b300b20dcc59c910f16850dce1b9829509660d54374805905420dfc449906d0fae04fc2fb90d317e61cf49fa8c070cca2dda05ac0b517f91c1e95f91e086e70a5425981a306aa1bf43a28372852b016414a8311062628348718059052a0c441898a0d22a62d842598b670a96214c5a14295852a12cc02c86fd1ffe224c09b8a3f06423e3c8718744852b01641448295165912ce02c81a30e0e05fc2598c2506de0c1c84c87c310021f1a432c311060e2ce240ad23708551fee1478a1e89671c1c259805921c61f1e8d98a948e0f016438383070f8e2f5a095c0870256)))) (q (q (q (ReplayFast.packedGroup 6 0x180c208524d830a06e2924c17124a205b2923c2d1225d49160bf90b6a48744bc6d985cf0252157c28a81c102da106432947bb820a12bc35d81170f761b52920c11722920e6a91bc1050221015602a8080a3f3195c8fc50a5a14a50328a0c7a30f164c1c2c782b888230e448a091a9082148ce0bf813f06b206b2918c5ad0bb60f3434385fca45316c40e383970fce1e920b5c23902d60232913c4652065489602e808f001e0372911c2a716e9488626584d707a5056628584d702b20f4a0d3c56f030a069a90ed20b21aa42e2905c5050af547e60b390d322bd47ae1aa87230e7605dc8c451e58a1a0c4c3824475a1a6059c33284750e6d477e28c855b0b0547662908718a38f015c13881e48127018410f8092a3673cdc77e84af1e590ba637a82e8a33f18cc1284113a0fe044a8b9d3a314d53bde23b8ef6a2bf110421f84d523f1110e39e912b088545560de92109aab19941a9828f1aa91cfe0d581a909ae13642988533088644ac39f50fb837a40ba011c0230b5a1034874c3cb072d433e1a79143247142161a1837aa0db0a9c8b392a4a0b7018411281f09f231b2c8554dbb8e864b9a686c17f068e06a262ac35520d930ee62a915516ba40c46868dbb24de153c81890fb187536ee6458f91195d34366138f91185933460a386f71a19315641680e118aa36d46eb8b9698ab30dc46bd085105904c682d903122aa04c4232847711ae31540bf8cd1206211942a790371b763e446884c5588ca43a47c8903118a9416e098915508ca11dc46b905b068e42ba82dc8390fc204c4232915e91af30ac63f8f9111ae467c8674d0d8652073a669c347231d30ee943857916ba153c82d8cac82634554686914722e64a1c61d917b1a223e44690813119a545ee0bf872922f615ea61dcc551f222d7461d51739a1a451c41688390fc245cc20b919f9bae32928b9c8390fc234348afd14722bd41b686980e120d9457e20b8c2aa28f451c1b083471949451e615835518bd343e61b8657186134366869147250e457c6878361068e12fc657515fa28e4a1c6868d0f097e319c1aa8c2ca28f20b40708661228e36d41c98347172d451e41691470cc1402e0b380e12015451e9fd8c37210b2f845bd4ddd85424a2a263c7931bba202c2638440a067153c2bc4d0d8182467c686846522bd34360609155233e451c0bf8ca11a3e1ca487290850a9620b46868b5d2065457e060914722be45ca8cfcc791866316c1aa8465231f19848b9c82d1a1d451e1b09146a2bf03841c98661228f0d1c6604a2b94564c5a8a0c4fd259544de28f932ca22b142c88a50bb88ce48ca81bc54f206d14ae230852a90ef118443b42bd89fa0af2494c45521750ef6494842a8263153c4214123873a04c40a68511231e042c09183bd258e058288fc4d50e7d440e41790bf21eb153c8844be186d22f8277ac0df1de943a623284771875375e0bf90d301c21ca46eb4be181c24d845f050339f22333a687c0cb08ca40cc2bd85270a46131c0d49201274d33466688f911a1d43762a584bf1a512016402883890bf217c44f50af90be20e2856d2f3007a0eb42e7871aa10b0d54857506d835206ac29984d299a32d74668503388ca15e4330882c9fef1c6c351c6af0d4610b2715c7d7082d36ee421846519a53586306871c99b30384869873b0e7a14cc6dd4cd5a1a61a2a42dc3550fae1f7c42d90d321ee4afc2694be1a1a603841b484d324f52dde391873296a71cf426a90ac933743dc4c843098cda227406991c683bf0c240ef470980f21c224c9d0f721464b5c293918892bb436428e919e90e7144c8824833a4822272411c6551e1101de03b810f02c11c2618481648cef1b2436788228cc3059c07080cb0c0f06ac0d484d721e9181609b81aa8bef141c4c8447f8ada0fec2418cd522b9100e23d840288eb115ca054403a1ba15ea200cd61026e141437493431325033e067866121d10c969c28908854b181c19240c1818215c40d1931284070d745e340c1818215c40d181c3054a080c200847501920a3c28284030a9a11c42bb88390eea4d5a201c28f06a214146858707080645cc4168b590af6457c23b8cca88eb2e9c2a68b8324de2f12200c5050802451c5fe854d0aee20b42018c24880325742828b77027e0c1c8424203854a080c282899110721f84190840106a20f940a38505132220b4869934f0e12314c5a2887322be47647fb8c66880314144c8882d21a64d3c3848b8487830d0420b43a586d246d2152c50508fe0a92192c6050b510a964c885770a9a325a0d3c4a52519031609b8313268903061929155054a03041e08505034e266c418882b105a038409384010cee1c245a983a5018a20ca1d2c3112835069e1aa85050dd2449466c882d01c2434c8f08533034e135c39e8655267e02fc85c88310ff2049c1908e2b0bee0e9463983fb08a211d45f092309c57434c85c85f70be231ca66cd0310af611ec69445f786aa434c99f90b9017e0e948268c4487830c9415283c10bee14144cd882d01c22d4c33b45f7864a0a941e08505133620b407085f70cef40cc63d45f78a0a266c41790bf0c0620b42b0870918ce44dc1c790ab0e5e41b431b86770bed2d4e38486cb18cd266e4c890311a6121ce5a9915f10661c245b64833988e457c5a243c18a0a1ba41aa91251066440c1aa86e90781) (ReplayFast.packedGroup 6 0x1dd43f0837f01fe0c040379054a3ff0cc40ba4fcd9f9a377286fd335034142be81c8019003a0372821d1930e65112e1898819089521ce36f88729b7718449514c1f88c247420acd1e90216057c0b086ff02b13076290832f02e5306e0648c1386d206a2606c39112612fee1a8935e97e306ec42d4be58692105a0a4c14918392f4e1a4885f2171224e09b831311252dd6189813726912ade099883e945320bc3ff8471217e204a1e4c3c90fb124ee361872e92731e1ca00414997a62f9449d814890b30c3c9f2414982922f9442c81bd0376304c514854f0a0e24de857857690b3216455b4935861e410a42cc17f02922f9449a8a290382304c2a78859082d24d60bf8be5026e0a6c85b414997ca307c1a48149156e375c715414997ca052460d89371826156c60f85190b0a114c25f8c0d0c9628a428083490aa61c9c49c8935082e1f5c3ec87db21a61ffc85f87f90f0e463439d88130e621ccc26c84d50dde1bcc3108bfb0d9e20948ca884717e201ec1e99129061e17ea49bc149183612fc606855317ca13ec2bb88390fc224dc49dc34516e924de5f291ff06f9052639386fd029228a49608c1321561b0c36592a682932f941898149181a1b2c60788910fc24afc5f2414997ca0c4c02c8ab70dfa24dc49d813302920d046dd8c1321be404a960c7431ad1490e897870f24854afe6d58b74a5731dcc3ef52b3a3363caa38ac5c50e293afe2a684571d7d4a9e8978c0ca54714741f950e9888a19d2004c5b121d10016004800505c20ae42c781e6a52b06ec81c529186aa04dc6f5526d8dd21cf289ec5530d9644f20a0c7232286478208fc141023e1d6a90ac1452429498e1a28750a49f0cb4931524b82165032911c17f1fa1186e30d823b047a05b23aec0cd0eb906b629581ac97770a3c5dd51ff851e488a14bc29b052e0a7c5a651f785c241f28e9c0ab01b9472673d80e51c29029e053818501b545ee8bd8f249f6f09847db517b9e9a097473d45a18b4247223e1c5bd0f8544de5bd8aa306b22dc2212c4250c9d444635a82aca18f1d046b447078e0e0df2821c0790a02410c6b342bd88da0e4415e50878cd6492a841c3b308c2032c94a507d8636420c92f502b804a16bc1e584af073240ac2ff503d82ce434c81e84d50e6d3ebe0a382fa96c715645b1499b9336223a3e8c35f1e561f4440d44698a0611a49578f4ba0a24b82795c72726c53b2639191fe9d7f19941fc843b0cd936b628291d296672ccc1be4dab868a0dea6d2c1c100b107c624091d680db01b40f84da38ab606f42c34d6b826e491259fc54f0a0e2ccc92b486b8a36444242dc1430f57049c3adc32f21d51d5e06080588e2714148e090b88daf1f5c42d885921a613248fb464b86da453230cc14f21f518561a487070f09179e18290c68bcb1ba418990c88b5345ec6eb882c8a6f0ab47f043db8626452a1ebc35519b245fa1e4d0bf16ed0cd632585a885e3140c1d98b3e85df155c440913485d71b742e0871685a70e1493642298b760f5a0f7c5c5075901fe20483c9072d01ae11482f105a601ac1ed85e703de179403f88670bce0bac1778d991d920cd47bd81f100c203b470b43db85863cfa1ebc4af10de21ac36b427b895e21bc43586d280ff179c6cb82eb03dd01ae11482f105a601fc77f88671d7e35f46bf85e700d607c4030806d1c1613dc389833501da3c3203fc22905e20b4c166853700fe09ec2f285e70b86185435883d71ec2097c79c43d78bce07c4009824e84f701fc2f288670bce04140e5827b1b4e3cdc76a8da900d60f5c01885b91f3e0e1419a8fa708124c6c713804f07920e5c3f2874b0132026c1278f5e866b1acc1ed861a84f701fc2f288670bce04142da81ef03e235ac16e82ef0026018492f87bf0fda1d5c13d83350062094c2ca93370c2a0f14358886f1b5a36ac1eb8fa0866b36346c48e0f07ae00948d9811884f71aec082861904be3b04795827b066918668438f6080d71394177806a866b3b047958f230c460cd22f2c7130e22179c0f781f105de01b46d5924e80ff01fc2f285e720fa18622f2d3290bc901fe2f385ab0b8a170c2e08f9d1f5a01fc799433581360cd412687ab057501fe2578033020a07bc0f882dd00c2497c71187bf0f161fb43ab8799073249c403f925a8c3318543588fae8bcb36946d185e70eb514de1148f4b05a70bc41148f031e7a179429b82eb1ec6171c2f391370c320f146ca8d9305ba0bbc1eb8f69006604141698f7324be16ec25793cf0f7d44de2f38d951b261d6e389832300d517962f287111ee901ae3ad81f300d613da2f2cf031e4a00c479e85e71b2a364c17882290bca07cc199806b02aa44dc1eb86190c3616ac2e185c125220b0c7b152919e063da47b984af1ede04147ba92410d5e10247b545e58bce36546c982dd05de0bac1eb8f631ed217941688f728bcb16fc0828031095e1aec92f87bf0f821fb438f904907321b541e286450c3217047b742f18452179494882f103dd4a763cf84af279d4a461148f3d1e970abc3588f4a845308ec1148f3c9a9f353c0eb528d9cda1eec73e528b8026003c04852738026003c0465271820a045a92fc6bb0571496e2de803103ad45062d981d6a0470b848a0501d83f6075a7cad01d1f2a16048115257860a421292ac305257144a62859128a4a3017496e44118ffe)) (q (ReplayFast.packedGroup 6 0xb3c161861f0b9a01ac7a7925b095e1aec3ce879f0ea61fb436a8645209107f612f82691cf2099431b833703fa06742e6815b1ea20ccc1688f5e8667099412f863704d239e419b81fd033a17340ad8f5106660b0c7a743338c6e099412f82691cf20cdc0ce85cd24b61e84414879d0ea61df43cc878b03fa056c7a880271e9a041492f811905ba12ac19993190c7a3d843fb8f5904761ac43888b6a8fef010c30083c5079a0ea42118f56866718dc132825f04d239e419b819d0b9a496c3d088291e9a07f40ad8f5102aa1bf4199823b044616ac79d92311ec244447ab42ed820a0bb219bc19d00d507f612f82691cf214fc12f82691cf216e431b8043004e0cdc0eb406b8426083c0fe8f5900d63d4219bc79d0f3e1df43b387c3078a046c25581ef075216ac21183368f87020400381108f5317bc79646519e52097c7a846278fce20a41cb863f0bf9187e7af825f1f5917be7ce825f1ea917367d98f008b830e4470e45ab9eb2097c7d445978b8a0eae02183ab20ee395229fc19d1e0108067808f4f1ea212bc017874d04010ed601d8d90866f0f347ab43038bfe4b3c040424d85aa4d9a106c6ff1eb101ce0398e7904ae39d2039c26304b23c8a015c07304963d3473d825d1e4a173432786510cf618947b882d71ee600ac8408635009248b41e2860f03ee12ac7b682c5059a16bc2eb8f631eca17f435d86ff109220f4369402b84ba3c9416a8f0300560b5c7b982c5059a3da47b18f65095e16ec04cc74d016e4122039c24b00e614fc04c824d033e064c1069088849b364c12b8d88841b067412685cb041a3cb412b8f68849b3c0c12b8efc841b17242e085ab006608347b98f251eda093470a82130f860f2c94e424d895e00cc01b80bd0026093492d81f7251649cc1e2815510de0aee8a4811a849b12bc019879d0f3e1df43f6811b10de05541e2808e841b193c12b820d1c1e00dc126420d81ee0832126c2570c9e02f404f8ec101de083679786a91e710266039853f0496363c7a68f23033a067c0c98f01006218a432885ab0b8217242e58f591ebe3d5410684af03ae1e743cf877d0fda046c4378155078a0f2c8f38e1280e7092c3278073008202f404f8ec51e9a092c0778f570d523d82039c19d05ae092c2e68041017a1944313861f271e48b40398d9f1b423542039c63700e6067c1628d991b2e4092039c0731b2a364c6a84073813209340398da91b4e3542126c0a5031235f46bf819f0a8d01ce35d85bb070a0724019810510da12bc08c87790f020a2c3d4874b104a1fbc38f824d076a412443786d3066e1554284807308da17bc1e991070fed092e66c8bff0606165c7ad81c904ae3ccc0ce80411e2202f416b809f1f5a4e3c1628ed1245a3dfc7ce81050d760e142dd84af0066046407587790f02388c3c587ef0e3e359415d886f0da63ea412585ef1049165e132825b1e4601040ce8f0105ae4e3c7af85b5058a3d3c2cb8645059a3d449168f55095e00cc84745979e024e3c7af886d245a3d52181ccd917fe3d347b78d951b26097c7928041033a067c78191f50b2e0c0c32182c505ae3d8c7b9938f19e221b62578033020a21b2181c19d00820b141668dab192e3d8c7b282e1060a0c0c79e8a6916b2087c0b64597833a3c0c02086450c820b1416b82cd1b563d8c7b9938f1eca0b840828f3d0b2e076c72a821f1ed23854257803302b649026d5cf03058a0b5c7b18f73271e041492f87bf0fda4124678d22d1ed1336666c826704c23d3266ccf5b04b23dba5ffce7b1d0a096c73c4ba980f6061a381c07b062611e42f8837f0fb61fe43c381b9a44244a2059cd0b037202cc67d41b98e0606e468086fd03824b0402c92f115f6061499541b98eae2bec0dc8a6b0253145409492471d511c0e0dc8a6a81671b2c0598d01206220bc85f8daa816706e453581c100b22bec28d812701663aa20dcc6fd062614340dc8cfb0d96154c8d38afb18a6303c842888f111634043c487e3105640ec25888190e0633341e585ea837306e45d48313037a460c57d4ba982aa1bf402c8afb037240ec32992e7199a1d0c24486b500f64c2c8ea8bff029e40e45d49225051e38520dccd01202606e40998cd919f506e641887870ff220ac64c831319b233ec0dc855f199a01ec23b912923d2206266cc6fd210906e60998831105620b40708c99062641dc361903523ca2ffc37284d503722bec04b8c528373144425188390fc220bc85f882d02ce06140a78cd9234206e467880bf08ca10f42918c5321da342a842d031105e42fc6848d0b0d9636ae6078c5299b30d0466c837e8167314c68583011b5634040598afb22b6427c535832117fd36ae18085530e4e40c4870882f068642fc5ff873106461b2c68440b3860202cc5ff83231a121b2c6d58c0e81671c9c2a990850fb242fc39887330d96156c0de8d0920c602ca6d5c8910fc236ac5d4503b8a2e45543a18da299b30a3c5d4486b86aa3362268c1c110d5133e26884cf2075457e3cb889f0f26202c065865722bd134e44b878f0e52134c85e4607900e1e3c30352698a3a1bdc1939268a52f157c0d0407580ea4a5a01cc039011e00dc0d052c386aa050295fc3551bae45fa940cbe10ed64a028ffc52123fd0d9e05b8645082506b609f86f506ce06b2953c3b308c211028dec66523794a8e1fc9378a0ab) (ReplayFast.packedGroup 6 0x17fc020809f109202f43f381d680a301ac0f28107044e07dc2db804504c2188c12d81c91cea3b0479080670446194496e8051072e1fb442690790bf9014621a8e751d82361c6c585b7070a102431f819d1e5e17f477e8445108e2124426815b1e6a209c41287e70ece01543338399010203f437784ad00a220743b541e583ee07942db8385008a098412d81c900d6026c83a824b108e212442687e70ece0e641cb840504ea089c02780810e96043415a821b058739d415dc19d1df90ad673b819d1dfd09d6022825b0055092e0fb85b70bfe17f4343824b1e4a3cf410e82d71eca1bfc7b9424b856a08d6116821b1e821bfc16b8f48844f089c708821b1c1d089e112822f1e4107962db87a50c4e1e9a083c1f7020e089c2db804504c2096c0358229049208bc11c82351cea19442028397033a1f943f587ed1dfa1e8c3be884d03ca078c2ff8007061a0442124cf251cf608cc16b8f65033a3dcc10b8f02820f07dc2db804504c2188c12d81c900d6092413b827904ea041c114824b0bfa21243f38397080a08d4015424b8cf61a1c125822f056b3cbc13dd1111e71092e7638f7121d23daa11ac22f1cea484c76042299c1e38546fa822d1c320b5c0ce8e271c16085e37f8216820f16dc1c280530452211c424884d0f4620943a587e70ece4c1c24f807f00120e640408139056a1bc431f84070a02043407e876b0ee2059c083843f0a520e1c26d422980a616dc1c285ff0bfa48c431f800905a61f943f786e70f461d2c3b49307010204e415a830d01fa0b943e2876e844f176c1e580290b6e48a40e3863f25f5085e01985b7041a08a413d87ed0c7a163c42685f88403081c5af40838dfe16dc014821901060e5c322863f0da2423430040838fd61fb43a9884d0da218f4300404581063d542db8045078a01ac1008f22841b00cc437420184020b540198f00810701141e2806b1e46174c31a81f7041a3d440418e131aca0ed410f8f591e9a3cec2d686890bb617f442382d7058a1e8c3c58f5f1e9e1aec1fa4083841a3d440358f2301060b5c7af420d80d60b34791408380d63c8c31a81f7008a0f140418f3b043608847a68f590d121bfc30082d510922134780877b0ece00940ad87c2810701ac791863503ee01141e2805301063c04012815b01021d8411381d5820a408a041c06b05aa3c8a022c06b1e46020c70981d5008a07dc118821b045a3d6479d8f51041a3d5416a82171ebe1bfc780815b058a3d3c08291f6842f01242e983ad09560cec1658f011e9e00940ad810524e2408c3bc420d83aa01ac791804504623d6404185ad1c260f2c014820185aa0b5c1068f00808b020c709806b1e4618d47aa85b70052085c7ac85c709de076c73c804505ae10347808f5f0402412210bc06b1e460b540418e1300d63c8c31a8f55079600a42db8f01042e39e401186351eaa080616b8f5f095e080210bc6351eaa16dc276820d9ebe12bc4378201858a0b347a7874d1ea107560418e1300d63c8c31b8cd91e9a2ffc0ea84ef0c6a3d647aa82d5059a0f2c10b8f011ea205b40ad8a0683ab18dc66c8bff033a07dc0358f230c6e33645ff804105ae3d7c2da80831c263c0401281d51eaa2ce425582c5059a3d3c7a881050d76056c08b87790f02408c38f8f3b0da6088410641d5804a01ac7918f4d05ae3d7c2da84af03aa1fb442682011ea21d34113c2c51e9d08060fb821d046a3cec7ac85db07961a242fe41d5804a01ac79182d71ebe16d44379049079619147ac82351ea20b140ad87bb1e9d020e0358f230c6e00ec6b28f590b5a020c66c8f4d17fe1a2416b8f5f03aa07dc10f82331e763d442ed86ff0bf6211c42487a30fce471c762805d0496023c897819d080a2ce478090491ea9075616b8f5f0c6a3d5416282d5059a3d3c7808f51006612bc0b8c74d20921014125408380d63c8c6b28f590b5a00ec1da822f0ba2174c7af8f55010639e416282d5059a0802041d28b012a02f40aa8127080a3c048248033095e0aea035c26504be3d340358e130106028611c82a88107097c1348e79010600c429f408384be09a473c853f03aa194412f806b1c2609a473c82651e9a16e431b810b02e21e643ce879f0f421e8c3be87ed10520b0c2d5821101060f1405082270bf902861e2825f00d6384c2dc86370c7e1a1c1cb8f5707be17ba041c0370552089479d8083011e013402e805f236240e416e82e306d63d4a041c2251e7600dc0aa80830666028404f8ec500ae46c416e82e105c63d3c7a982f503660daa199d23702223d3c081800703a600848d885a705ba0b02161c5b904be09947a682691cf201ac70981d50ca205c43cf87ed006e18dc11e82c30666024499a924900c23b142908f3b0c3607ec6a7869b1eb90cce12f806b1c2616e40ea8637078a0f8c1f387a91eae10241cb42c3806e025493983c507c602f43d481d7880a0e5a0b8c03703ae40740fb82111e763d646ac80612346051c04883e902e1089e2ea85db20b63cea0fed2f3047a0f8c897809480d707540358651041e18dc0fe87a9004e097c1348e7904ca3d342dc8bf30f321e743cf877d0fda1d9c03f8f5705860e5c00483c51eb21acc29f90491ebe170c1648f4f020a408c79d82270c2d0b0e1078027033a17340ad81110236001c1c8808080d718dc0ea81fd0f52097c2dc826505a2))) (q (q (ReplayFast.packedGroup 6 0x1a1c1648f370b6a0b1c77e80431b1a362431181c9033e064c02685430d7e355c0248003108e05540ad87a31c1e468c79085db20ea3b0404f805d017a023c8ca8f390e8e1cac84392dc80071a1c2da8efd00922124425883b0ef61f3418d82dd0582005400d8103017a044408a84050006009432386c9104217542ed822703e63c82024c6010bf60f342ea85db1c1e089c03f8f208083010c6c68d8908460f7405e8f31033e067400d80a5013e409477e80fd1d820f141ef8e0f02b6009410c804f01021d8c3b2877b0f9a046c91b84ab1e4e4e7435f8f371cc20b02015c05100660114130825b00563da47408f8505ae3e7c6bd8f9b0dfe01047cc819d1e160b147bc810500923e8435a82af03ee08bc83e815b1c3901261708f4304360aa2020c2611d02067412d8f6904c23a046bd8f9b0d0e010416b8f9f1f0a1bfc2da8f0b0092076c16285931ef21aec08280551c3a01fc7a185db040e05c202ac219022501261308e8105ae096c7b48d7b1f3607dc117821b1c3a3d0c162805480570144022826104b601ac024863505aa0b5c0fb82c5014239ec7b28f731e063d8c082802b1ed6071c7b682370442385479e815b004a075402987610ef2020408b83c509562ce20e3c1050d7616d40fb86870dfe044c70a821f1e7a176c0b8c2e10bf60ae4219884882271bfc089402b884600aa050c5d3058a18d40fb82d705aa09841da8231043602840eb81711bea39fc7418e871cda39f40e38e7683af3e8c7c38f7b1f4e109c7868f45038f0b8437f815b020a41f20b8c4230755028631a821b0462174c1da82c503ee0b5c16a862301423c3c7d58f7d1c423e247a3815b004a04142da81d500a60b8442887610ef241f4040811708f211b43658646814318d410d85d3076a0b140fb82d705aa1a1c0508227046a3bfc79f8f4102270f34300815b004a041e08288490ef60442050c6870b5a07dc2ed80551c32382c7138e170dfe020e041923480ab176c1e680532462211c42687a30f161d9c0e381e7048e01541708f0705da3e3202acf771e0a056c012808080a300cc022826104b601ac16680510b5a3c9473a8f2d008602847978423017a067c0ce80a5013e3b040b8805503ee088c79085db04ee071c3d3882901fa0f142fe85ff0cf61bf43a18f3881fb0ea48b4940d166a126424984e10d421142050c0a10d0e16b41e68d57020e3c840898f3501fa0ab2089c5d70bfa211c3d18279038d041e11182a881fb1a7c79c404d8086107c8fa4033808a096c0358033009a01461668f251e6208ec02882aa809b03f40378033008a01ac08986511e62041c0b68efd02b6096c7928029070a01341648f27020a1d7c04dc09b1d82219c7908205204501361c791b31dfa056c1308e75009a096c7928a7f0c7a014453d410780d6044c0228261020d026e0e4809b009e1d2a089c0fd0066011413081131d06067416b8fab1f1200a4787815b03ae0b147be41d7895e16dc0eb411381fa00a42db804504c2096c16a81e51cfe39b40ad82d7058a3a1c73e84af251a041408941e585aa00a42db84ef05ae08c41628f651e063dcc7b1815b095e075e08287bb0227191492040fd80660114130825b00d605c408980fd1c2a37d46bd8e2081fb35947c482d71f560b541628f0f01fa3df2089c06b1c1e01ac0198f31008a096c792823d055e00cc0358f31008a096c79280518d623ce2019c04504c2096c03580510796044c0198171859a3c94050c0a11c1d044e16a8107833a39d2019c05107960f14022826104b601ac0198efd1c163c1c7368f03045e00ec9e08095012249241628f13247a01840a285211e0a1bfc77f82fd040e0b8459b40838f161e8c0fb82270bb60b840f18247056d00ce0358045006601441e38f2f04b609ec792404d833e130a019c03300a20f2c1e28385008a098412d81c905ae0b140418f731c4e3e04743822f0076024499a8105012a013476a8155013641fc91b4083858a00cc02883cb078a0e14022826104b6072425780831c323d9473f8f77045e00ec0489335020a02540268ecb02aa026c0894083895e0b14019805107960f142db804504c2020c0838df51cfa08bc3a6809507360554322928c820f1bfc257804101fa385c1178091012a4924030814521d614541008f3e81fb12bc01985b70e9a0e6c322886c810712bc01985b7008a096c31b81711ec50146022825b00d6014479282d705aa0b347b98f03042e3d92028c051055101fe03091a303e602440a3913a80ab0abc35a8f3880a30114130806b00a200a401982c300aa098412d822f04510156130825b04923852028c04504b601ac028858f0bb601fc7928f3d043a087c16b8f6500aa385203fc0510bb6163c0358227010601ac022825b04c2014407e85db044e013c2eb81f70b6e39d47908f3504461944083807f1e5e1a8415641078fde1da4040815b057503f62eb85db03ee16dc07e8227020e39d47608f211e6a019c96e8435088a3cbc343840900fe1fb43f4884d1022180423e86fd0ae23ce434f8748820f176c2c78083845a086c7a082d701063d2207ec5db0b1e3c941248f3d0452087416b8f6500ab020c7b9405183ee0114130825b00d6079408380511e4a39ec1248f3d0452087416b8f651ee61bfc815819d1e0501460f2810703ee16dc022826100a2086c11a8e771d86) (ReplayFast.packedGroup 6 0x195c153817086670d2414d924484db23d409b834702fe456c92287fb060a0c3c4ee8941120607f415389e281d7169c2d180830e560cdc0d385490ab6157c2b080eb13ba270c4d58b3f12820cec28e8499133e35b487091bb02b60bc2075c3370b4e168c041872b034e157c2ad85610e4e03ac4dd89a30bce24cc19d851d132a0ecc1c88455122e0d2439383370712168c00e859f0cca46f433c825302e209b47f840eb8692169c2d1872b034e157c2ad8df10ac2152439386fd0706264459f9125105a20bc41888390dca136426a86f30dde059c86990bf0ff21e1c3f0873b0cda0eac1bd837d0cba0c0426088a3093e24b44ae845707f224ac21e80eb0665130641c87e106f620c43c387f90dfa0e0c19d851d1142242c486833302b646ec4884083866e168c2d3808313d21ca41a488f10e56069c2ad856113aa26a475f891e896f20b4869866d11a50cce1d9845d066605941e885b1061e473a256c13924ba42ca24fd0b30756052224cc34512410eae39486570e75020e04b80e1105a12fc04189d520622702041c33713d214642b584bf012e1e5c44f834703460554394910f0e760eac32b808313820d1c09b89e103fa24d448043ab8dca1bdc4a083490e71054e0aa8011003e007400c81530756126446a8b3f11cd12661a3817f22b61fec182893288fb05fc86d4427861e1b1a19bc9b7066e26d21ccc6f707550cde2138399117225c423e8499135a127c442888b11220384869882b0fc248e421f892f13661bdc28c83ab066e04d4471835510d606ac1bf8273121d127e24c89ad0aa6425c5bb86cb1366109c28c839911720e2400880190ab618f44d88741225a445c4c7808f134201ec1c88e5a89330e24725842688fb0e6445c8971084e0c4c4d98519060a24bc37b833711c60eac09a830f11fa07f44d8890f11062274851927a888b375c95f817f110a47ac219c68116ed109e1cc88b912e222941c185a30b4e26bc28389b7136a153c4c88723105a20bc418883921a642fc41587f90fc248e44978427135a10cc471843f13661bdc19b894f0e5614741a490ed131e449439d837b06fa2ddc36786c909aa1bcc18786210d0220840d388490ac217ec4d0898d219510fe18986e9079d10ce48789b7136a0e6445c89af0a0e26445f0882c884f26dc1cc88b912e226bc21388e306aa100425f89b2884f25c414089b7136a0e6445c89af0a0e264441690d3247224bc391814f083e26cc8f08353121d107e28986f720190e661cc892f083e238c4db910f129d0e661cc90e3135d107e1cc89af083b06fc203c143215d0fd61e786cb10ea0fa685f8c0e873326d41cc89b312e21d5c471914d068236b44db4399936e26d44b88399125e0f8e1408d7487330e246d989ad09f60e6210ec6df04390f762ab8de4843b145410e43ab8ad61464806439b81ba4a521ccc90f070f0d94969433b8dee0cde2b7814f20190cce2819186864f0c9c131825d1fa90c9e75082571d2d0bd65dc834518dd0bb6652865b172d0b961a38c74814304dc05042cb8c5243f2161c47b22064a1a15ec55322110aee85d9170856f027c84592dc808f48fc02381a0856b0ecc1c883f912621fd421e427b825a454213bc72923c243549724275932213248c6424b817e40e2124c291022d08de09c823684770d3c09c91290a5a1e0a11bc07b0a160c1449c8164846b0a9c1a781e522c108b61d9845f0cae424c8f841b980f617c423c912310f621f430e8789037108ae18982a71ffd08a62a3841d23e907f637b832703f9089e37b860d064e1c7210fc6e90626439c936421d825a130210bd32100a10806096887283fb14643a08d6083bf119c0ef41f38dbe50320f2d0d302ce195c2338b5283bf0d540d641db88b218ec3918b770cae40f444241d782864a520e3d2f1258106b632b915f01961cfa0cfc2ad1ee905c63918349022f450c39d41159bf64734758411380f2390a088c0cb0359041e28591128207142c90c40fd87664a42052c0cb08c20ecc09b921722510286285807b241d026e115931a805304e40ef400980520022041c019003e054c806407f80f60ecc066846101fe45bc220406b927244a202ac3911251011e02383a880a3050c0dd9039030a437c0b7404f8a0e013609c87088093154415e404592be0dda020c0cb2016501a019c10b24a900ae9d4872b0d7e0b6a00dc42307b900564148600800701ac0228261005639d40198f2d00a2194412d8f2500061bf40208d8d1b12067c0c9819d009a005479885c500361af437186530f723ce200dc6fd0086165c79c87b9232a50340f740158dfa1bfc79b8f390b9e1af437186530e89000e015806b008a096c79282611cea014432880331e5a01047978d8d1b12000c79380151e6216b4343819f032606740268efd05b61af40248f350bae006c1e6815b004a041c2fc40499b1a3624317872a8037175c15481f701050056035804500a200ac32880331e5a096c79282611cea000c7938043033a0b6c00a8e0f07c608f49798095096e492200acefd020a098473a804304b63c94037815b004a05b491b87790136231c461863d0dbe1c3438588bd21b207ba001c0411e5e010c1c48d8d1b12074c16382c91dfa000c79885c5033e064c0fe804d1c1e05b435f815b0bc63cd433f8f390d620abc5458611097e07ba001c0411e5e)) (q (ReplayFast.packedGroup 6 0x3ac248808c8477020c222823b139a0cdc0c68475137e40c441690d313ce1ca41a4866d123510760c28143229a06ec0d98341017e4152203c34308f908ee0418337088a063411d88c525e2277c4f3841d03be23b211dc4450106063419b8475137e27942a9823b110a224407087e1012e23b40de826d24ae24f211dc55b13ca1c9c1c4838d0e6618dc11d84cd091610a211dc1bd22aa46544ef927d134d087e39483490353195c08b418d88ba063422284c1047606a40de8083066e26644f383b308be127c32b889911361e1c4058441017e40e4136841d026a24f44628305225106a611d81bd066e09b420e8407069242e432b889911361fe44058861043e06a445a421f8cae0c4c10f82351255101e4cf894111a20a9c1a187028477020c4cb89df13c61ba42848337076606f41368149060e08ec20388be898306342228083066e130447489df13c642e444e90a3072513062228083066e13044cc89e711da0ecc22f849f0cae226c40592888983111419b84c111be23d485c86571132226c3fc880b10c206a2260c4450b4606342cf866f0106184c19b84cf0a1213042f88337003a006406d84ed04162342276c5f10382032c76744cf933e42e444d889d1016428c90d88b509a2114c82944c59f9e3af412e8ff88983025c3c98771026e05fc1a3846100f6032c8419041241e03fc34289de831b111422e855b066e020c2d185a707361cac0d3818d099a130426244cd934e279496c88ec898b156c2d385a30e56069c2b88011003e007400c84c51352016c47744c58ab6169c2d1872b034e131447088f526222392262c57100b601640e088b6831b156c2d385a30e56069c252856b1bc60e6c1c4838d091e10ac268818d098a231402c88a6898b13044f388ed09870a6c95f44c1a78e23c447a88e509330d2489e445d888a020c22e899917a6267a22ec499066e11742818445010615ec41c87e124c6246c25ed21d124112de1a293628933020c4e68337088a126425b87d721a642e44ee44b78106273400e8019122e03741a292fd060e24cc0a390ff252a239a24cc461139a22ec189807b122e0d1414780cd030e4ae41bf408d811a0fb2222c08313020cdc24c897b13161194905882d21a6111224cc4570106260419b88db0196503c4c544758a223a52222c9090e521ba433287368737143c74a42bb8e6242fc8c541a988ce14242f883b3057503ae1c4838b0a2e124484c4083835203ac041898b0b46169c4b689870e56153c937839b11b506a6075833708ca15340d48083116646b4416898b0e5211d448440eb810603ac4bd417181961ca4233817087c705fc9cd439b8ac2069a192c46506490c9e1938fc11f72096474642098286007400c839a835306a40758083066e0e244bd846513161ca437a835b1b6625cc27d8208864b20cc85941a98a4203ac0418337003a00644bd89271aea0cec4c5931511b6036c3948d6f035230ec4b641a98a9a0fe4232856502fe032c3038e2f098a1fca075c083066e0c941f189870ad635d449380cb24661e4c405878f02fe1c9c0d4896d07f2116c2aa80ea83531c9c2b58d75124e032c919833312fe119c0d4432581060c941f1c45711b50c96041833707c6261c2b2817f07f222cc222878f0649111639383890d9a392c4b943e382fe020c19b80cb12da0ccc459897f130e04dc233872724ce06a64c581718f2e227c3c9880b0cae0d8488f84408107020c1f188c903520f8c0b8856b1aea24fa0d4c3e3088a06a488789e887c705c422281a901060cdc1f1817f068e4b6445b833317da22fa1f1c171088a06a419b83e302fe0d1c2b58d751ad21d045f6814887c705c422281a902fe0cdc6b491bf22161d044f1417182e2020c45d844503520f8c716444582e2020c22288bb08af15bc252855b030a378a0d4c33702e2239c04188a7218e23a400c801d0022007c2b58d7511aa0d0c2d1859f09a2114c47a866f06de195c7ca4171866e12640d4845702e223c224fc349075505c619b84990352115c4f48347066e12640d484570b52118c0b889e088af1c9c2a7849f068e05fc8728457027e0f8c4a0449f8022007c00e8019244e23d441690d321660f8c46a44578a9e1c9c1a3817f217a49143c79139217e21fc19f41a98932020c19b88a708ae153c0d492ef093e15e20d4c17f068e20b407081a901a622a222bc0830932229c1a384570b52234224fc8b508a6118c6c288be8933020c19b85a30b4e1264393872b17e223441a481a70ac222dc75f88a8893315bc04185a30b4e27a4464872b1aea24fc859889d21ee12642a481a689330cdc232857888af0cdc2318171117d11162b78d750c950e0e33280cd1c1109b60a790ae82e30cdc22e84531b0a26720a9c4911b0903ae2b287f3099a4e9a041c337010603ac13683490e4e179c0a98171070604dc0bf83090ff6245a1c1c7270692239c28384b7132105c625280830ad60cdc2ad8de302f203ac13687270aca05c41fc855503b60e0c474818f20c50e0e1a484d3099e1fca0b8c4a5010615ac19b855b1bc605e428c80eb04da0e240b8838311ca064425e4383a2b647ac1878657070612fc4de438383fa0ccc47d41538022007c00e801902a62354372935c82e3154c1cc813502e223848ad8445061e26940fe88fa82e305c4199c5190e82445a0b8c33311d2) (ReplayFast.packedGroup 6 0x12044868453073602fc9ab423b920e245c48c847b0712110448d823b061240a494388a91b662442184c51d0876242448c83890716007400c88390fc21dd41cd80bf01b203fc19d806f120a38dc1f8916d0c2223da11dc4411236245c484843b123211ec4858309105e20e485f8775088a24442a5839b003a006405f80d901fe08ec77b806f11ee22a40a181bb23fd111648b83890a26247c2a7927d21da2434361855d21f1110648c891708f612f4484443b887625fc149890888770a9c1478918883b0d5436b4403945644da1f6c32f22390dae2a9836a8207155408142ef8a1e0bba1f2c1bb242908362dd820c812700ec049439b9bbe007a1cccde9003d033e32e80ce872b119c829436b89fe44fa03bc50100ed0d762398fb4866f033496643098a062d2201fc557007d09e639b912b254d09b60bf8db504a70d74959423b9f9a210a0fac2a7216e0df4265840283b305fc2a78b60836f43dc952408182b602020c6c26504ce39d20c5c595256103768d780dc827b076416d410388b64a8a06ec1b70316093a04ecae115b21b2c56f408d86a63b22041c3690611007e04181a3003e1bf419b85a7003a166400c8103013a261c4bd839b0dc625cc365805b01b625b40658efb0e86123c2688ef3011a11844b4409d8206020c00f809d13aa04f44ee409d8206020c00f805b1b4a0e6c04181a3003e0cdc00e801901b6037404e813d11a1027618980590b4e1bf42cc86e3071200441c58019019602945ba89ab013a267c14d8ee90a2e122c1f6816b1dcd03764f48b751191020e04180dd020608ea0a9c4a51bc5040e0418947066e007c28281530aee20b4869810312cd054e2a7896082071ba448380e38cca0d4c39e401f803e09b406ec08311b100ce3f88b76803f007c4c580330ab6007c019826d031a0cdc2d1801d0b3e006406e874112fe19bc32b80db0196119ca0140dd8066063428c858308a6038c19b801f01960064136801d01b600cc0c6838901ba0ccc0a989691ae23bba071c01f031a00cc13683370712007400c84b9021635a445980db019603740a9810312d1037619b85a30b3e25fc33786571df1007e04189670106258439183550066063400f8399026a0cdc065830903561e5c44f918d0e7613546f580dd0666243200fc18d00660cdc008801f003a006407181f526ea077c4a041ad88ce06b20fac941066624b40a9892b0e820ecc9488d691155038e04189070032167c0fa801d04da038c1a683370b46034c1b582531db23b7413c86791dd500ce019808312a50c46233915e84db00cc041823b88ae254a11ac0031edd069605b8eb6809f0c1411a4033809e0cdc01984650b46169c2cf8599047623c44f481a5123908ee11d88f5124211944c58351231d08ee232823b231e06941aa890884771c8c23288e104761994469423b8a9a0fe421d903d0e6e20b4264857480670634027803301062582019c337010615bc4a68947072a20b441890d30ff21e1c019895109f608ec492833b1aea1474456894b00f6303211dd23912cd00ce1c485131b66157c19d88ad1aee24942838032834b034c3328369098e1cfa027c04f0319037633286571231013e041833708ca09b44ac80dd12960c44418878707ca22b402788d904760692027c5070a3a0e241c5833b124a04e402788f90c220fc40378165060a251a1f2c337010609b44ac8465062220b44b3816701c2414c0f288d906824532188d03312c103762b8833708ca0f1424b808312b20cdc00e8019120e037433991dc84db020c19b89470ac209b44a5829b06210146754833100a10c461ca850308ca12fc4a8854b062222b429083e511b245340d3833b12ce0d0439092bb12490f961ca882d019631544b34395a44e2582188c8390eea3bdc066890684db12346c2423b8cb6241a104c0d31825069609b80cb08ca131c0d2418d8106256a075c6e90a0a1ca49c1409d93861b2c4f4408381d6027411d818d088a0cdc04180cb1a1a1e5c44f90b913ba032c6868797113e42e410481c113c6032c6868797113e42e415380c511a108268ca805b0165020e041809d0476063422282090a2e0c4413688e9054e23d47ff83132236229a188c209013a08ec22281bd038223a445382a706263ffc47a4209810603ac04e823b088a272447382a704da06ec45d83131ffe2772041c09d0476111419b8083019634343cb889f217246fc4f14083813a08ec2228011003e007400c80830292235410488ab054e0c4c7ff89408107027411d8445060e0d0c04190c521a642e44f14083810611140c6823b01d60c1c19b823511ea40ec4ee40eb813a08ec0c68445066e03ac28284650af6487441c89e3054e107466988f481d708ec222833708ca4874468823b088a0cdc232921d062602744f184450476141419b84630af620e43f08921068a43ba04ec23b031a111419b8311013a36dc28284650af6487441c890301d61f841f2841d068e23d204ec337088a08ec188809d08ca4874468409d872a0cdc222823b062206142b7850508ca15ec90e882f217e12944f48de30a9e02742af89c2872b111411d8311072a0c44222823b066e119490e88f4862308ec2228311031a023445d8313066e27743748d55122d0c4611d818d088a4bc46db88ff13ba0c441508ffe81d70a84481408d871200441c580190a2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x352c030816b1b1d015e2de8080806b3744888801a801300b46e580011b82006c6e880271b92041400385bd038a371401a81190d6a1d2437e8057001218fc040cd5f010104666e283851b9637242a084a309ce14e426e8dc707d610a41e3840919960e5c66286390fda19da016c0011b82006c6e880271b9200b435587490c9e1bf402b840502323714004c0011b82006c6e88105000e16f400487ed0f3e213492d85ff1b020f141e5811b1a9500268248009072e36046a583c5023708e40b480948233374400d86ab00ae193c01680011b82041400385bd0b9610843268dc70c4a37343418a96820b176c2eb8db91b9a088c34f82aa8103496c134826e80af006c0fb82aa804f1c443dc4007800e006c0138dcf0002370400384a31ba21c3c2d040079b9609a4003402d894600d40168dc5075e356a018c0f51ab500066c78199060213a427584dd1ab600b40188d4b041e00046e491410f3a1f3413e8d8102e6056c0728d731b1e069c6e180570592373c38d86ff063a0c6c1a58a1c80af370c18084e909d636fc17d82df145a283c1a98a24800300c46a58d5b003600046dc886701ca35ca018cd5b000236e400d8225006209a46e54031855e009e3558dd08037363c0cc8d5b04c636f2003cd5b000b06646c740018002128c00285bf0b7216cc6e28dcb1b920ebc97981951ab5001600282e11b7e129c16e8486800b00146ad80310f321e2c3d1800103f60c0400d80071a96014c98381e10bba37340138d7304e211f2013c47d004e02048a240279a9603dc6e34007804e36f408281e303c2163c0038057057235cc6df81d308e904161388d73278a02060d78d8e804f08f4154401b89d213ac6e485db23624c1c02b8d4b1ae611d40e7836c800b00c400d8dc5006a1e7c3ce877d0f321e2c3d1800103f607140138d8f00de0e143f68d47094e126c25481971b02001416482c11b9e0b7482484af0816046c08c815702ba001c0f391b10bc2177c26d861d07a60832002c1dd060213a427582fd1b7e0014082875500ae39646b94027832a000200dc01b1ab607bc3d0882903f6128c01380811a964bcc1ef91cd1b9248ec1d684210bb6373c2c985951b961bfc2fd867b0cfa19c46e640818102000213ec1971b1d07be000803d032b352c040c0e51ae6069c6c740278036356c0fd8dc7010200f401340819b8e356c3d088290a82128c29c80811b92176c0ca83c5102a0ea20cac5fd0bfe19ec34386830dfe372c6e68dcf0b921dfa040c4a325e6009e0798d4a80371e84414879f0ece07ec25180430036371c13e8dc925e607bc6a583c5004e014c04081948037010c251801b084637249ce83a90bb6373c1e286ff0bfd09f625183af1b96010c2ed86870bfa17ec1e286ff2476373a0cac1951b0100c601884a304f90006251800104fb16fc2dc85bd0b6637146e58dcf1b920ebc6ad82631b7a1a9c2d0870d1ba1000600087a50f3600c680e8031005a09be6c08d5b032b06546c740019b860b8c0fd84a304de1e2c3cc80012362079c6e4858d203a00d40138dc525e6352a000c1fb09460004029901d2282352c2df8dc925e63712137cdc305c607ec13e81e304de11746de427d9b8609f46e682e303f6163c2ed8dc9092e36fc15c800703c209bc23ec47d1b79125e274830109d6077417f84a7090f12a4160447d8d360ab222ecdc304fa373422e82ac88eb00dc25284a9013e12ca22ec69f1ba1116e2ee93010faa19a222bc8651b3a09647f2444b90ca3ff2223c44704c6099c12c8fba888f111474782571d35111612d82651d1111061ba8c98887740c458743dd97460f74648441f89464e321eecaf321fe312a1cdcaeb00f628021ccc56110290e262b684e7088e151a1bac0b31a110cee1bf909b0e75069e0d7837080e701cc8bd40d98ab64aaa00ec3a724b21c52008c33b122e004448d891f0a0a0e64229854f0aea20bc85f87ff034e007c241881312190046490891f12120cec48b81a7003e0e64243890b0a06114c241890d25c220c43fc882d21a61c8c2a6856d0712004400c9239120a35d4454808f00f60074469814f083e24441c883d11cb6135c26a86b5204e4a7c1ba8e46803b007c1c6838b003a00640d1886b01b24bd21ccc33b122e069c1cd83991236361423b890a8733168c2d3859f0b32247419d89170a0a248400f838b071a112432a83988737168c2d3859f0b3224740d389210676245c484801f07160e3422486550e460e6c48d8d8512164b7c41690d30e760d24483439b8a9e141495e91f28733264486a91f28677069c19d801f0912156c8e2433b803e069c490891b0dd20e2c1c68489089219542cc891f0e4647cc44b88990c0642fc415833b12221b2c2a9872d0c6e0e6427f8701121a17b4184928f12150cee00f81a71242246c1c5838d0912112432a891f23e622643c3882b0712379c25c83dd0d86042c454844b12110c2636583d884770e4475941a79212248400f823b07160e342d1859f0ce21124242890b0902243400c801d073603641c480110b4e1664184876b21a610ec454808f00f6156c0de81a71c3a38a439083910afa434448889051bce12e419d91b888770c243b590d30476248400c801d0736036400f856d0286146c80686e50ab645340d383410e421ce2184c23b12320a9c00f838b071a168c2cf86710892) (ReplayFast.packedGroup 6 0xc146104515854e4afa289c34f0e46335491c41e9868e42da0a8c15103d20bf2281c353155109ce1398c5488ab11548e8412d865e1b7c8b1812c843b43c492741a9854e06a2100c35308f904b636f812d043a0cbc1008c1d1c661c5a210c353084113be37b83230e3513b66378247177113a6314864c856b13f422a82b489b72c0c16f8af6899f0b7c53344cd8cea3dc2263c25b16ed13061a48355159912f61a88289166512d61a984b386922a82254c30f16cd129e5f08a1e894b0d4c1aa8aa689430d4c1a78b72892f1b0c856849689374bcc24bc6f70a423fdc1bf448786a61d42071d14301c5104e1a9841288fb0a3c0ca447585360f2a235cdd70fad09ce139886a88bf1bdc7d7406d80da0bf222ec2b1261d115e56083911585112e216842f073e1be20f1c4670cae07940f1442389024572036c4f70bd201b2210c349170510563948405176d104e1a48b7e881f0d0c181440ba56e12d2204ca03061e2a72124c65906a61c8c12444058cb20d4c1244403a7fa1f721f9c79922810fc644687af04d50fae05f8282879713ec599434b88be0d2a1e3c48123490d368608990827f0d3409f90b6878b44241ded1590f090ed6442873281af035406b802081ff01ec23080fe875f1ae42c086b687531ca408b43a7819a4a9a1d2cf031e3a160478c43978fb613648c241d186ba07449fb4393910a2dda149c3b305250e369e38d2e871713549064389a16a49fa077cea51cd603bc75d417182e20e4a0bbcc1b02ee0e921c2c0dd000509e632b827885270a4c3ae4329a4ee45da0b9cdd7105a45dc26584c922ad026e29083290e3605cc04d82fe86ff0ca437b91d886070c0c9524221848e08821b2c0f11ec90d8e7958025804a498a1a5c0d310a50cd6324833486570a24383431d891a4fc2082c105191d0c6e0798e56862f156c0de858886070a9c4024275906a0e02082ccf919f62e8413a8a61051e0d4c391816b032a045c1be8cf719e6196433287d719ea33b45f08105037e2bc213ac28f06a61c8c1818bf7062e0c4c1878cf716aa105c1a987d70fbe434c87b808d04ea33d40fe8cf2862f0a3c1a9872306760dfc94d93e10cb219943eb87df19ee2bc467a8ced21a643dc13a8cf3037a0412181d0d105f30c148c042a185420c3c03c837d21921f6c26c84c923090b8e87b85f685bf040c8c9906a8583467c9d942b98cb62882155c6570e46155431d83f9207a1ff4442840e84fb0d841d5427184e2348432d8bc484e3196498f426f8a3606fc0a1816e84cb01a427385470712474a0f0c1f903c1098e7388df902b63a7a12fc38b071a112400f425d94f228c212cc56527d1095e0018f8a8407091c1af8fd483f707ec101423d88d60e442094231a7564412110c0031eb50636110818d1e66098c74242219e4a2f2473d41c5888e0712056c24f235e02b40d942198e52091c1af832b1035085610a825904c23c6a10ace7104b639ca109c4570895083e12b82631d39081e1038fc8838b071410782691f6d083e745825f1d25080e1018fc0841b1ca40bf836125a2486a103cfe104ba3a92102d01104d23a92101d00304be3f520ffce911f9209647df41fb83f63f2c12b8fec83f7096c96a41ef850e4ba413282631d79079e03d8a9a83c7217434741e183c22c9c594835b165d07860f0835f06ae2cea0f0cb3106ca2d120eac0cd2379074e2c285890a321d0a0e2c4471f8a3f7412e8ea2834f154c39183130dd21b2c17c83ce832b0df43eb87df0317434c87b827482d70a3c1a9814082d328ac0aec40302ba0d5c1b18abe82bb080c559411b823605747dc82611d190576134825f1d2d046e7568fcb04ba3fb208cc17f068e1282028c52100a10416244858a813306fc0a1875a810345ac0b2406180063a147ad825d1e65015e298853320861052029c5430a7a4a142c2403588de3d2c93e403182fe248a017c50509f634b2016c1bf25ed009e1de864e804b1f3c3eb401b8752062c1d34009865a1822003c3df239900163e0925e800300046d7801b1aca00146ad8d8f032e36040038dc5005e37242d880011b5e0b5c16682c51b9e37046df84af0131001e0008daf003600246de81cd094641ec1ef8dc7004a11d40034025894600046d7907b00360f7c6e38009006236f200dc0011b5e006c0138dc91a9600046d7830105aa36040ad84dd09d605cc0048dbd0946139c27482d71b9e1c6c37f8a7d095e37149de907b004a0fcc6ad842104ce372a013cd4b004e356c00480f11b79009e0008daf1a9600246de821509de0b5411082c51b0236e46df815b03aa0b843e5829b062d009625184e709ba0fc41f98423277900260008daf05ae00046d78dcf05aa00046d7800900370b346e040098012352c6c08025000236bc25184eb09ba0c040ad8173003607dc10d82311b72372402985db0b5e1bfc8158dc520f60f14181401b8012352c0ad80011b5e128c31a8dc5095e282410282191b7220dc6e44009800236bc16a8d81001237040008daf045e128c27484dd076a359431a85930ba237246e28dcf0e3612bc37f8b5f040e4c746dc400980020b346d7400781de35ca000c01b055a00046e8801b0a72137435586b51b96161413481991ab500066e880011b82006c0138dc9005a00d46e387450dfa372c3438009020a001c1348d5b0086015c0ff82131b72)) (q (ReplayFast.packedGroup 6 0x1f5c3ec8167217e0e9c8358a7317de299a07cc4d1017e0a1c06f90c301f20d4459140f98ab60a1c26081870e460e6c253837d0fb21f7485f877120d603e42a38af6830f1734590415f8d6a010c35886ab0d3e1d040af81bd09a245540c3827f09a206f432980d306820a1c1be87d9217e0d4c189825785520db48d7831f04ad0d4e54080fb148109fe6758a9500f6387c230846d1a422fbc220418781a60d041438141050e45542ad81bd0b0a13740698341030a15ac1be87d721a642e48f087212766000c7d48fa51c460f34622415f8ab61ad42688043017e1ac435582870e8215c406f90c302be09fc5578a0515de0c4c03d83810fba1dc40c380f908da02c43628afa84ff016402d81990d8a1102104cbc5164a4f8c54a415f84fe057c0b584b30281057e13f86e9155a2bb45018353090e142403d831328321f6c8a586c310561e1c21f924b02bd038e1aa933e81a7156c0de90fb09ca1612021c6b50d561a7c3a082a901c6010a041c55327bd010e268822300862e4c65f8cc115be293c39181370192020c650904703e2321c2e1807b1c09010e1118043172e330c571826d186d010e1118541089a169c2ad8541089a484432986e9044613442b88ed301a63b446ff85bf0412000c322807b26ba010c61c4541844613442b8819701a6082439184390a672a8c26bcabf0e461ba41af87d123c6149c44b90bf212e429404e44398dd24eb49ae8b7a84131ba45ca8ae100b64eb464b85332122082465140d38dd2294450989f30e4605dc8f785a10a62135c84880d3148d088e2ad81bd22f21612072cbe10fae121a071c6b50d3e0a1c3a084d10ab6088c0729211089a1614272903901c60e6e253839a81c701640718a0500f62bba071c0e300f616a2072c2230d6a134415486b10d3e0a1c3a0857f033206f40cb843901ca129c5558a011646199403d8b03208e2baa253c5cd178635141368c788873134421c85cb140a2c9403d850d06262bbc1c0904b07de1f64583838f0ffe180c0818afb073a2c44227c6cb0aa612c221cc4d104fe0e0c18993c727f10e0e5108a9504da290213fc89306aa0df40a084a70fad088e2ad86b509a20aa4355869f050e1d0433d8383089a16142729039044637fc1a88540844707dc7128e1f1c4637fc21c862104fe38441118e190626417450a43838ab61ad426886ab0d3e0a1c3a085710afe06640de8197089e0d445558b211646121c1c187230fb22c0c85f81f120d62bda1a8c5cd17862a4c06483510f2a18122e6c4c1257e0df43eb8be11701113e22785cb140a2c9418983810fb620ac3c385eb09b220641e786c3107e2c422e5c5c913da05ac50145c98dd2143418982910702452c36187db105620fc21f40e3a0b227b407189f8889f0204903837d0fae434c2279091085e02bc2e48a2120ba381c6f982611c0102062868313026e02022e4c89306aa050450f838314e9171e674846d1a11171667484611a3d113e02d837508824d3c534443f958e10fc567444d889a113a2e1cc8708da325229dc0031c45113622684e10a7616122dfcad715c6199455145bd868244f22ddcc811916321c64480ed8aa61b2c27f888681cb039473480f31de1039607680e51d7102ae06f910d01561122186ca4b061a2f8a009c01325311146031845080cf019c0d793b08b730e9c64e453d8a7a21c22dbd14715ad16ce37b832321b116c68db90388b5f0e4452c40db884602a62708fc680cb02a406d80651cb90ad606582b480cb019406d45ad835e070a1bac13700b60c4c9a4837483cf079c4fa807d13d516ae5778aeb0b530f6c56041e780f2079a2d3c5a701924c8a2d3cad7019a2a8a2d1c07d14ad07a60bf81e888af115c563413f82fe04fa2d0ca4500b6293a2cfcafb16220e44577459998d6091c5da45038aaa2dda172c5030b320b9465e450395ba140c58f459986aa4dca2cbc36126f510a631e86451a09093616b824c808702bc214842f00860eb42ca87b684fb18cc39542598e52096444b827c8b27375c4424443985a30cc3658c3484130da410486652505034e1b480d3088516462c88a8d0c8a29922c8c63d0c7e29a22c7d191061116362c6863d0c7e325a2c6ccbb0c8a324a155ca450556291a1cac6451d790c46188865724ce0e5426c880b113647f22c5d0d310362e3a2c1c07b00f22d1a2bec57d0cb2195c5c5457d9892327a22cc7230e4e31e2155c4590555110e33284428af71fc439945758c7629122b6c7bd0cbe16422aec55d226108b62f8822c8acb0c1c51141bf851e2efa016c1bf0a3600b22a4c4ff0d96102a2a3c0b1078d1116183906927dd0ffe1ff88148527119c2f8829282131b2c2f88479142e0e3c21486370211104e3078b6c805b1564173874300590a4640f870484cf0a449aa422d8cae1a4442e816721a608b20ecc34703b1076e2aa81da80131b74004415984ce1112068c50902b1033e06880ce8823154420842f588260bd2269c36109a5028623080a084f744c4168827a897702fc06590911a410b660a682d90975150e52083471409116e2108bc5068a31ea13fc43904fe116a2a0caab019a2c0a1d1c6e1074514fe06680e28a5f0b3c168940c81c719941a9828f090e038c08b87d709aa14bc9e845398c6e1b121d3c665074d14b61478bc282eb0dec180817488ab0fe422a45299522) (ReplayFast.packedGroup 6 0x843a0839a873b299c16f8a7287374844121839b03ce2baa1cdc1e705364afc62141ab8096010c01087410b0206f40d58315851e2bdc56684c1054b4284957428f8e460d542618c4f041b428483541ab832e063c0de81990382156c2b582a5094650340a6820d03562bac03d828f08c22c0c83883c70c524ea2147ce49051e2aaa0d5c14d06aa06aa106d40d0d860534391855b1402296c1aa820d214a1cbc29385230c6e1b1453980cb101e307a152c1bd03320704391855b0486179c18a88ed11d62c3455c8553159a130414d84171812045c3ec86c30caa42fc5bb8637085e10b429e83af015e0ff436081c5054a41ea1c1d0011d4203cc722431586aa0c540d5c4c3026e310c14d841700f61f5c7248df901c203a40d54315826e130c12ec3550536105c1eb87d70caa038478481ab0196316a121ca01098628f2106c3552141052e89c90bf098e0cfa025c55b00861d046a2814b09a2071c28d81c108a6123c2448ce71a0e34741fc83b300962c840c281d7265602fc696817588aa1044403414b80861d046a280211522029c90881e719cd03f69088ce715223514590814b091e122468380fd1a39052e5488b211a8a156c2c284e309ca31dc8ad820d0602117429440a7837a2c842618c7680970d543308deb0fae04d40ba40438086012c07c804b030a010c908855b00421d042b580a70486054c0a58441007e0c54189825d06a203ec8b2889086d7079c5fa435192c6038a18aca4114be2a042c792ae8297484424782e70ca6088c06984e509f246bc1a0814b06260dec3ec90bf04ba1b2c001872e84bb079c66d414b844646bc32981850ab629044668a5f150203ec365888f11161f8c415900f27de042c51681a1029602ec14d8a2101ae091c53b84611fb1090e053804b030a010c90880210486123c244803f04ba0c4c0d3914b03ce30f201fc55b007d0976391825d062a0d4489e9311068218642b24315820a1264519425d8e461ba418a825d06a30b7c536425d8dd20c54988825d06d50c5608283f51465090e0698341236a227c3f083c101a5029e02192110042029c54a81e719d5029e0258185008648442ad8021014e114c24784890536090c01fc133007e0682121c04704860c4c8a583731ed1090e51f8a5d14fe29a453a90b907f2104444b40a78536029c189914b1c2a01ec62240a78536034c1a087c7147d012e02192110042029c268851b024e446c61f848f09121aa40b7816d1fbe0dbc5159333003e051416681fb003715ac12a801b0096028a104d0bf20d5029e021802100b248440538a0515de079e14d9120814f010c010820900b248442ad82f30ca6143c0998ab7091e12243579135007e0b5c168800d0342090c053829b03ce472470142f38e460bcc1a4913d0bca27ea179c9f1034e2b1a104c20905a70b4c50183db159d0b4e14d92bf112628fa13fc5550209010e2c084d10085048e27f86cb0aa6102a021c1bd0085038e18988630fb61e1c41587d9217e180c28686cb0aa642c41e7808310321cbc9b684b1021e1bac3738725225219041694043808602fc0cb857f0b021d040718313052209fc091829b10c61f6485f8ad101f62c446bc940d04831b0c1204123817e038c09182918536095c06240e381c605ac502829b26762902071ca9514060a6c1aa80e322fd090656883130a1a0e0414887d90fb6136485f8787101244a457d839d0b55010e0218581032e15fc010874104820c4c13f81230536218c3ec90bf15a203ec9578b1115f635e4a06839d05a2449c5774123862615c41ba8137278e143414d886301021f643ed807900f6180c3c38965168a311c30783ef02460e3c2278c6684ff065c2bf829b04ad09060b58383140905ae0b5829b258627b2062cb25278e31ea021c197033215fc2c080210e8215c406280430d2a090414d8257164a02041ba84bb1dca03cc733425791261722120ca9514060a6c02d835514d20df484887d714ea032c07140c58bda0314189829b07021f6c4158787267a13643749129062a104c67540c5952a014e501829b257e28fa021c197075e1954021829b00a62c940628c7a80a70c4c1c087d710d61722021ca9514060a6c1eb40218e821aac35a80430042014c12084d1149e484464391af00f614ea120c7410042014c0de8adf00c332fc619826d1725014e01080430d6a1ac4355805309a206f432980d3068201840c3ca5314a244f452440aba36a42d404140538ab61ad401080430d621aac34f87410ad615c406f9351030e097c12b858500a60aa426e84e123ea02ac224854520c2068416a824084af065c12b425f95c6016c64c42578ae213440d886e902421c8c29986e900b64eb45c441b18b4227ca0c3c55b17de06641e3415f90aa30b2090cae126ba30d207cc51b04de0b3c915402180861a7c35a86b10d561d040af80f9037a45542688021152633a403d8e1f0b8e2fbc2e2402181f245540de80d3004201862ad858509c606c4154825706020db48d781210006086c9cf819d00c100862688a910e4606f43298a7d14b6034c50e855b0b0a138c0d88341017e097c14382a9030e0de41808021033a2a4450e8341050e0db451e82470242077410d828305e61ecc36183e882430bf41628240804323040d88185034204bc163812106da054406b802114e60ffc26741878e46))) (q (q (ReplayFast.packedGroup 6 0xe041968296854b3414677853f1749079e32781e7093e339462083490549079e15681e6894f0b9424cc499082d127e32283d883cf079c6634499a72e1f5c3ec90bf20d6341457a8dd71899121e1568e4888ab053c0e780d70365113e1ec8a2c889b2a3c672829b027245ac89444498902074a1a7c2ad1edd0be691c834f05f1111632b84670e6910fe31d85028787070481f42658536433a034c06904ca0f0c2cd859d0e55076e5e581db179910462088a32835306a44fc4413a2b249f2208c7850c761f6485f85028817215c33444099456111455e40438086070400d921f25810ffe1bd87d71bae44cc5eb43e988ce47e2138cb23007e31e2125c4c103ca088e58192bf18b5010e111804307d2006c2ad81bd03a6114c3a18519054e092c09a8d21261a2d8c6758d0b00f6385434e863f1c4504d6153855b037a074c21a8135060a30940a7903921d209c41568f70826b0a9c0de83810fb61f743c3877107fe465467580ff026a44a21ffc2a70ab606f40e984531a1618fc327901720120ff619682ae84970a9c0c281bd0ab6013c1f7930d04960d243948785080a1f5c3ed87dd21a61e1c3b8873909b22e7403d810723520402125c1bd188a01ec1568e14826b04d412543ef98ba1ca42028bac809f013c1fe87d70f0a0d041a483ee87fb434c0f2849f06820fbe30c8bd687d3088c0de80430ab6006c6398d4303a61ca422983db837a156c2f38149029e40e45de80bf0a7e121c68c87dd261a1dc45d48ce287b301ec71143cd855a079a1e4c4e722b9088e021822307922c9419d8c7a8793006c02182230ab60f240e982a7079a0f5e1538acf026e0d540ef90b70f0a317429385310fb212043ff93f718a10f2600d87430086088c184c5810332063c18482a707920f3639492bf080a2ab21e4cc5101f311cc32780f88613156c2b58519053a0c24182830f079a0d2439492bf022e102455d86550cae1bdc582800907910f365678bd71686077c1eb86f70012317432a83c9a34a457427384e886130e043eb90d306120e043eb80e1159e04dc1aa81df07ae01ac62e86551e124e1a19dc2a7007d0c268ad83490e52127c864833b160a136432a8f0900d62bb2111c01b163a350c0f4cc7306aa1ca40bf84d322720cfc1238bbc834b4afc50040438086006c5488187952a2a342ad8a3f030e06f40e98a8d147e061c0de81e9112e1ffc22981a514d20d242ad82a7097e29fc2c880b703c608f453a930d14b907a693f8a1e834b14640c381bd0e520d248ca8b6314ba29d41d981d5143d061e28a8a0282ef11cc07cc63f034901861a487c68087006c37e8742807f04dc0f4402d93e228ec0ef8a348043061c645401b80861d0400d806115be06f401080f9149d0086021801b0e8200840308adf005a45546438185037a156c03d803f192a321c65580470b8100b68aa8c87091e00b41118a4f186646bc0bb8b9280c31d04021801b00c105d62c992ae828b05fc1b085670e4606648c48dd70f1e22143f98e0d16ed006e2ad804300421d042b8801b028a294c26881c70382114c24784891916097c64c8ca5030a075c1fc932b017e05d46574145998615c40a2825f193206f48aa81851916061c01f8cae830f0c2440b888b02fa020a0a2c48f028a2b8c8aa8223191630dc8d78b9702ef091c0b7c07b051638e20a2ccc301a730dc1368b968037010c010874101a613440e0848f09121aa407c81c1038e4ccc2b8810b003e070428d81c7024e30fc1e7816f02da3f7c365814505a20b3400d8fbc8217250c57040d3808605dc010818706d214340c29155037a156c1e480d308a6122401f8723030a159c02b83cf02460f34085814f03420adc81c43cf985a041464d92af2326040a1e6c6cb0106223c44587e310560f6481a8bdc80af309c63e8c8118fe155432280b7255e12741fc80570a69034e39181bd01a6194c1a091b5112e42fc0418c2d255e04121e4c0430042322464b807b08da02dc1e484891946015401f8cac80ab154402a43c99c920a2c5ca436994a229143228503110a223c8698803236a040c1a08a470912034a0c3c1bd091e034c3298341030e123c0698341037a194c1119155235e0f2439191b5112e42fc0418c2d190201ec1b48b8c8793322461a807b172a0da614582471c7105de021874102ee0da45708ad50c8a140c44290d3236a2afc1cec35f15450da62b881b103571ba402d935d185105de021802102ee27cc551828b035648448908ad28357010c5708741032e135a0bbc48f008600840bb92110ca606ac391843914260da40c341ab94a232245ca828b224105de0cb81ab0e4610e43918a1317c20da40bb8885030e149c85241ab8dd20484528404ba0d60a249a9404380861d042ad804b03560e7426881c70382114c247848919d2342468f83f907822c8c0c281d7265602fc0ba8d2e8783498440383af8ffe040a1cec741008606ac0108a93073a48446748a9300f614b470a439d8e8206f4591839b826e31e414d81e88357012c021874103560e6c268848f091203e4147c723051e136a1cdc39b035648440258723008600843a0839d075e123c24481e719920b7c66743af8356484402180210e82088c8d781e70536310c7a6824717350e7639183af091e12241ce43af8ca6034c1118a7d0aa60d048d7841700060f221cdc1ab0086) (ReplayFast.packedGroup 6 0x12b207fc29f055a0ba426640f794a629445178a4714921ca40f34065a43e12fc2ad81d308a614645b191950ad603dc65d8add149a30c41728cbd1952321464f855300f6032c330935d1a9237fc44286e500ca000c5bb40f7a43e14645b1919504aa082c25f829f01ee0d040d6817d0c7a064461b8c8b15c632946b380cb20e603fa0c8c1e315ae326c6158dd70aa60ed207bc29f0dee156c0e98453060208d4225863d055a4b6c07b85190ab615ac6c983a503220b2a105ca530792082a12ac15d06de082c11ac29f035a18f411a8ae303c62b5a11ace1b00f60b1c0bf8c26835b330c57081ad1945082e5298a2f0e5209e20fcc39d23c507b651790b31449078628d922a81ef056c70a40f3986209b45c840df990e309c63f872707c61e3c85f80830e5e4c2c64040b9855a4b6a039c043003601cc06f80f3033a09bc5268c31037a32f42ad874303a6109405c83fd0e220cb419182cd169a05240fc835b027242cc0ee820a817309bc52681bd27420ab40de897d12fe163405d80b9232a16c4642807b235e390c12d8e3a81e7037c0c281bd0ab6068400d82cf037a0ab41b240df803601cc02180f30ab606640e98425033a1d0c2b580df055e487c1968a4d2742366c12a800281bf01cc00d80f303321d0c07b82e5065a037c14b8f6681e7006c15680f281ef0b9459640f380e6010c00d874315ba32f461880f3221e0c8c0a440f386ca16040e080f31bae29343c1813726ba13240b280f101ed01ce00d807306620eec3888383055a06f42ad81d3084a15ac191832d059a08d454f836d03da07840fd4235852e40e4275825504690e0e1dd8073030a06f42ad90608663006c3a1425f84be33020d5cad503563252176c3c9089d0ba62be82ec84171f24174411182fe0442039c3bb00361d0c02180730332156c0e984250ab6074c14f921f065a11341578f6e80e7010c14f83bb00361d0c38880730b02037c191832d055e05741c140df86460dba039c55b01be0cb416682cf055e0684315807281bf156c0e9829f055a3dbc2c6863d089a46542408cc315c2328c644833101be19d410585f5169d11362c6863d15c2113452844b18aea2942227c9f3035a291a1c9cdd70aa60e4a13cc9f31486291c22780cb09b209e2227ca2f13e605fc4f98a43148e195c841444da32a120464480a519450d9670c83651cfd0eee00d83bb03320a7c15680f28897112c66140f39c863fec0798e9e87770eec00d82ac85970b2c8e584e8873b0d841ce444b8b2e2b821e6cad906c230b2187d1c3061d0eee2ad801b0776074a1e4ca2f06c227ca1ddc453053e4d3207bc0f71d4d0e7e52282d914850c4652382938526284a187d26515650b1e03d8c8b062231fa084c55302110ae616782c705f5071631e829d0f0a42dc29393da82270c3c08940f995d62b9c46e80e280d330f4621894901c5010e00d87430ab6010c00d856b097e03e40e280690b0207040cc81bd031e009c26382a7097612c411b82b9007e2c442a9836b878a0d1455742b982a6259462f8467090e01e45a2832d111236ec1cf84f109ce0eec72784e904931b64225423795de00fc62340278ad60fec1e380270c4a0f2431440698a3246545b183cd00d2156c0e98453243e12fc153823714822a0453b863d0aa64424446886105721a3a11bc23706920a9c31e81e314da154c884888521a6023450a42378e4628dc51a81e78c7a1132034c4bf00d209240f38185243e12fc28c855b0ad618f411b8341068643ec5fa836b09d613d422782af001213a211bc2a70f0a1f6485f91090aa6336c11b8c1083cf311c5ec830503cd092615387230492179c5b783490f0a045c3ec8657217e0af460043cda43e0f34263c2a7098e281452084cfa3f629da263c2a7005a06a61a48723257e06a21e6c4bf054e12ec263803f079a2bba263c4bf09760f3462344bb854e1c8c25d8349257e1e1408b87d90cae42fc15e8afc89771c8c31e81f1158e2b14226c5530af611120f8c723054e0d5409b90b70f0a149c8ba41c581f2010c00d844d038206f40e28a8f14760a6c25d41c5889a06f41729397038a06f40cc84bf0ab60a6c1be81170fae1f6432a80e1217e07c495f8b0b0aa61ccc31b83c7160214fc55441f19596181405f80cb03e23162226d397097e14642ad921f03a646545b18453089a2a3c51d8a5914e20d241d981d5143512ee95f89fe889b156c0e98453272e041c0348149060a179c2264069830a14642ad856b029e1bdc0d982ad00d213dc14d8d92820f0b9408381c598ea2c7c14d8d6a820f0a6c1be87d70fb21f6c86990bf0ff21e1c8c684d9099213540e292bf15d22c2c03d8107181e0ade25783d0838b31643308aca81f312fc021801b038a0adc2c081c1033206f40cb84bb01f20d3a25dc64f096618ec15384731cbe3c7c804815b055e0cb480b44b3820a154c15384b318a600fc57d44b38e4637643c287d9217e1bb2258c47900f6121a24fc80306cd0d3e53589f70a2a28ca15bc64f054e18f41a742a595ca333495f8c3883cf0a9c03d8e1507fa38620e2c043003607140de84a6838b4e5c25f855b243e074c22981c514f6299483582df111e29c4401930d0b5e0d9a0e2c64f0ab6129c0c281e7261a0a941828149029e06cc05682ad056e071416a81a0854b4e5c32782a50c8a41ac44887e11f16)) (q (ReplayFast.packedGroup 6 0x6c037802d0e82006400b80870b0206640cb80930146156c037857100b602cc0408a811482053414d8063099d020614d808081272c8c5028b1105364c0c1208e4a810f021c04980a387362a4a049c5530d96024c2a18a4105363022049c1e706a1021e5918ad103ce281200cc741005a351454a8c7b278e006459240398466024c17e40378e520cfa016c02d01fa00e4051802b8ad6006c2ad851b03821d0c986911b06de28ac5b187ab024e047c197864f09d613cc27a805f005606840c4809f0236354c04382af006d027e16b818c806f024414d803b1d42400c1348fc0805700dc05e91f5013e203431693a9005606366b2871a814700b4093802d09a2006c01c818d092a0f9c04280890116007c3a180fd03824254515836f00e7070428d87ab023e0cbc32782af09ea028c039871a831b00b409380fd005a00e41268371003e00263a181c1232a134428d855b003644443d584bf023e0cbc27584f500be42b40c6854503260624218824f039a492414a80091195073601d8326831b156c2b581a1006e08a414a81cd0b4a00aa01cc0fd005a134401c801b00de1d04978848f091209541478b2119ce341c68e82b51a5903f601680fd0e82005a07ecbf10e85013e201837c805b07c40c680fd0e86013c25f8279005a4afc28a9064805b013c07e818d03e21d0c25f827906aa14642ad802d147610445b18481056f06640c7802684f327c44ff89fb069209762a983c483e303f43a184bf031a1464027855b03e20d2412e8585056e12ec3c2848104f10ade229849916c6122c083425d803603f40c68743097e07c414b804f0ab616040cc818f04b90a5e14d803e84bb0d2428c825d004e12643c28279882612ca12ec06f0e460d240ba83010bce12ec5808b0b02920b7c2a986f70536105c57a8c090fb21b0c85f871b0e664bcc8cc41f181fa1d0c25f818d0a32013c2ad801b04ba161413c835504de12040f84279959612ec31e8481261a193c00384571f39097607e8743097e0634027855b0b0206640c7825d06aa09bc01381f1893207c431d84b284df04dc1aa84bb18b2105c065909c84bb2b2c25d80270c9e05dc561424398ba077c567418d81fa1d0c0c38519009e156c00d806f053605840c6858508a60f5c39483490a2a105c08b87dd0cae1dc45828101090202dc57c418d809e03f43a1818705360c240b0cb1d007e31ca07ec04f01fa1d0401c824300721d042ad801b031a0584244858509c20c540edc1db278a417a0b0d21102c1096606584611d99063601c87410ab6006c2c08199031a096418a806387f6076c2158063241109660c6819900721d042ad83b903b60c52111d0bf255d076e1e386950845063600d80390e8206340b0c723098201bc14d841704461f5c3ec87db01c2059c86990bf0ff21e1c39c86e509b2132426a816103b6392c10b920883b7076c04b8b0d0b56303c23082b683b701a443b8acc831b0a3c39184c10536105c11187d70a7e0384869873909b2063404b8aaa831b097456640fd8e8200e405380fc809f013c00d855b037a003428b858507ce4844986919503b61d0c0c68591247212fc44b90bf0171076e02787230036156c0de800d0a2e16141f39211261a46542f3818d8e86193c25f818d029218f40ed80b9069242820c6c14f09de40e4888925105ae0632027c1bd0ab6006c00685170b0a114c9088743261a061c12c804f07dd0966639872907b5082610487d884ab134428d855b003644bc6d9888107be358c8b4403984aa0704268851b00721bf400d806f21c61d0c0e38a2b05ce1224999825900b246d489e889715fa0ebc0824259945615c412c805b07fe0c1c5fe4259961e2bb457c8b0500ab13fc05b805484ab00e4169823d049b0d5425a423f846a08f614d8140846b0d54179421780be018c718420b86aa44f201cc6fd002d00660de86fd0ab6006c00692110e8500360c2800d003200e200bc185037a156c00d856b0e86054c908800d0a36050c0938216801b061401c8013001a005c02e85b083cf143418980fb07ea223c26c926a82eb45f40ba41ad8a1e194c1738557049a143c00d888109221ad435781ac83c329343a08a4e835b0bbc04a82cf047d05d61bd8397219103ce23390a681731c8c83580b881370cbc22f82c9013501ce16b81fa80cb05fc12c4043997a05d4618401b80e6010c00d8cbb00ca06f40798adc80e701cc00d874300ca065c0de81990b02010c327858d03e605dc0cecc9918522b5464b8393020901ce00d874300ca065c0c781bd033207042bf85810ab601cc02180270ab615ac0f9819d0dee03dc180829f0322112c31e85b708ce121c0ad8d8305963c7a0cec15d03230a7c0d6863d02fa06445718c37194a32bc23386610aa6221488440b996ee154c0824065808601cc18081e703c2019400d80b91926293405b83010b1a193c9d0819d1d0903fe5298a5101ee4c3407f41e7808601942ad801b0ae2163432780b91976324c56e805b197232f43918503110a223c8698803219a040c0a48c9f07864c3452683d9190907560858cbe8173006c02180650c9e163405c40ff9486291452480b7087e464c11e4065866201cc021801b0ab6074c229851916c6465425f921f00ca03fc65d8a4d186232f46548c85193e05f424e85010766078c0a48619068207545c841e38ace) (ReplayFast.packedGroup 6 0x15e003911709ca138c9568199091e411402b807b00c60a1c0378e57089601ac062827080df02540098239044a4efc17f8169203e3bb40748eae80c7001c9568199091e411400f806300264be4077806508b6112a035c2d3014d019680f80f52009018e7318dfd01ea393202bcc8919d60b4c6734055800e41140de805f062e123c6d1850f0a3213940c281b3000e46bc7148f6100f607246428ce119c6038c66b4043853e3932015c3490751007e0038fc709c2417c24088790ab216241fd904526a2066440a401b860a04e41a1806a803311e4a0a81b90be20e2c3ed40099986007c64b40078012010c003924304a9001e02184d10382146c00480190ab615ac0038741003600ac88d815d06de193c2c68f92805712540c283e502a600aa00fcc35197632b4651806515c1006e00d80190012010c26881c1000e1d0404580890ab64c341f3885b003e0214871812706de05740394051a36a48bc5f34017993232548f18c28800f010c26892c10d5212240e3801b0012001c22980190ae2005c87181d504be0dbc0ae817d079e159c02b84fd2036323456a8c2902222f72021c009008600642ad801b148a294c03186fd0e8214640f08a51087e223c446880310c201bc1558555110200240218019148a156c00d805527ee01441ae406f8012010c00c80630dfa07842588741148a156c02a80fe80c7002402180190ae2005c0d8400980de068c031801900861d0c37e8519097e035400f809921c6049c0ae836f0011026607b81e080df018c02180190036026409392c103e601ba04cc05f13e501be03180190086006c3a1851901aa01bc0198bf100bd01be5288ae1024e0262031c01900861d04247801709a2293c52889f314a628bc374817f0fa2284a02ac64f0269014698683f70caa023c90284508087014402184bf0e85010e02a80510032018c00d806f01fa068c0be858d02061ccc4478773033a02dc021829f08e6040207ec055003205f402880630b1a040c399815501fa006a081c55304fd03f644788030ee6040c07e411f993242cc5ee4103853e1634037810315aa11cc82741038c9e156c0de81d308a64ed207ec55b15ba324c0de800d02064c3464f40638036055402f805100aa006403780630a3212fc06a8033017b15a40be8041197a30c41728ca9193e486c0bf8dd7093a154c3c787970ed6221489c87f3113e1ccc01b873b04c2096c21b810080830a7c0c885b708ce02f4687804080672b745718ad915ae18f42a980330889035606a8b6280c71d0c028c01b02aa02043a08055003215c4028825f03561914281888521a6018c56f81f9157d018e02d8dd71865014600c801b02aa02043a080550ab6018c287813311020b64028920509e21b9482f80fd198230dc6458ae3194a14341f181370a5503f60be874101fa04dc8ab811e81fb1d042998ade80c7123c02a801902fa006c0aa80810e82156c069806324220b9c00984e103b6048c97c80fd190e096465040fd82fa10e2031c01900aa1d0400d81550102123c069817d0ab615fc0cc80fd00c60514091c56715be2b4c56c8ad70a1a1ba409180ed010612741d981570eed034e0698ae281fb05f407e81458242057c655412182fa12742a98145023f10e461940fd8ace2b7c04e8ad90a1a1ba424e812301da154c041815705762214447881d0bda1f8c8f6405581fa01540aa8121023d05365708cc31946195c14f8040827f4a045ca41218032330c64b8cbb0ab6006c25f864f195a163405b85510242328c09a81d3261a001c64491e7047504d62c0819902ed04861fc865703a1047e00c80fd00aa05542ad801b0ae207540de800d261a328c65d8c970b1a0cdc5ca411d9972301456e40fd8036055402f801915c2006402a8cbb0ab6006c0378c35053e02f465180f388920356240855b056d02f61f1907301e5017e2ad81bd232a003202ac01919861d0465f86e902aa006c040812080a322040a68217011d00b65928c7b237e3482015d14d005633441b6402b8286125402880d50239009e5478d4118ea4f1c58f40198032006c3a1802709a207045f890e3024e00ac3d58a2b06de007c02f802d092a022c04483e700e500b600c8743004e2fc4015801f21c60dbc51581270011009e00d802d00321d0c02a8027023e156c0e984bf00de03f42a980a30902121432791cd017a19147ce91730b3e0e4409b8945038a339208fc55b03a6114c00691950c9e10a414d93b4804f015400c8743097e00b40de80270237154c07ecd2b18ce2a0419d8b10804f063c0de81990b02015400c8743097e00b42ad801b00de028c013864f017a03f4322864f02361c9c1a39196823705dc63a40fd82ee2c7a05eca6b09663412051c059014605fc1a380bd078a346a05ec0cb05363f42051cc7518be0a9c31e80cb08ce03cc3b5876d20ae441a02ccb1f06d62b4202ac0190e8600b46a18c7b054e01545f890e3164a04fc6124055805a00646a182a718f61d0c2ad801b030e00fc59281bd001a04d49868d2080331d0401680190382146c17384410036095426880070d5212240e3806f002e438c02a836f014634bc02c8b10814728ac051901b19d1028e27f86cb00b20a6c20440559a8a33ac69880551a4102062ad81bd22aa003200cc0190e8200b400d806f002e021c04081ad18ce2a041c68b108103)))) (q (q (q (ReplayFast.packedGroup 6 0x4b9c0de81b080670064522857114a20e840d88369149900862ad8517225a504c6d182ed149900362ad81bd030a00340238e1c801300f40218019000e15c4004887925ce114c0de81970216503425c817d0aaa1b0c1c78731093e223a004c03d0086058c00c80070ae200cc004825f1986368c28b80208067156c56c8da3037a145c00693b71901002601e804302c600640038551001201046448ad3009e19140de93948013156c28b912d2826368c019800880830e4403d80b70082479c91f8e5a809f156c8968c890b762b4c2a4815b037a020471440438032001c2b88441185206ac3948da3037a0614272850f036a04141a091e3112e42fc0418c96808301ec1c88dfd239a3ad201ec019000e00f40208a3d15260a6c0d28a67147a156c6d181bd030a13942878517008e06cc53e8a5b235e0e447f982471439010601e8019000e01042208d4508b2156c14d82df04e2347ca098042808300f400c80070082010c18a8c77052e2c82021c55b1b4606f4272902f001a0d04714807b19ce332422c820c8083156c00c80070a2e0364a098da3051e029a01ec03d0ab600640038571008202cc02d8a051b4606f40c2850f0a2e011c8b98fa08083001c020816b1b46139414d90fb06820502020cbd3147d00f62ad8019000e00f4255887925ce143c72593e7026614bc0cc81bd08320c4c00c80070ae20dd41488eab1ca6024c0788256807b001c00c804106260064003857106ea010c01e804f00aa23cc0718b1080ab156c00381bd001a3e3c71482d100f63ec43658cda809f156c5928ceb037a00349db403d8626452c02787230079013e2ad82d306e606f40c280471f41010e2b8801906ea001c28b80d91b46065c148823f012623cc0714041862615c4220914b06ea314456181a71b46143c082403d8412218a00cc0071ad20062013cc33198205c456f401f868e097200cc0270032001c00f91df0902291c8228a43066614646d189f3019629345178a130696480493a401f8032009c01e8041003e291c003904514860a4c5274041800e411400c80271486293c01e831709020c4201ec0270032001c526848f062e007c52389f3208a01045214027807a006401380070a32368c8ef8481054e19ec0c38043009e29dc28a8a34809f0a9c0ef80cb0a86488c5204043940a06a44f8403d804e0a9c33d8019000e411401e8043009e015402c805714e501662ac80f280af29d49618a7680ab15645008a0313f212041fd8879021227ea027ca5f14ba27d49618a5a80870a9c33d8007208a10d42338043009e077c2638a94809f28141168a008087297c0ef89f4807b009c00c8007062e368c0de81850902139428781b5068200f45398a7514ee44f4536403d86820a9c1be83410fae1f640f290bf152a0d4c549402d85364afc26740278032001c016802723be0ccc2298481151e27fc53883550cc238aa013c007003200b400f8019007a001c0138879091e2a3c5458a710dd2032c4278a3a804f006401e802714e629d453b820b14d9009e00c803d000e00b40138041091e2a345478a8b05ca44f453d404188c2032c0038ef4807b001c0168a01140628144ff848f10f20bca016c3171b4606f40c2848f09ca143c28c81b5151a2a3c53d85bd1515009e003904514be2964199848f14b621e418b8a5513ea0d5489e8a5c8033001c8228027003200b401e91df0902010c03d845300820532021c00723be114c5698c8918fe322c065865707d2217439a403d804e0064016804300f611e40278559000e411424083fb0b1221e47318199085600f41cc404f804e00640168043009e01ec020c67b0c7a0154020803280ab1564003856b09464b9c1d1930300ae06640c784e90db60b5c13e84c4809f11e403d8ae1027e330a021c007208a2b4c644801f0c7a037a016c00700be009c016807b0cf60ab4021402d800e368c2728185037a06cc05f831709020064013904518fe322c1f4885d088a322200cc01900d2009c027807b000e477c2408055054e00fc33d84bf005a09bc051855318cd00b6121802c80ab001c8ef8481054e19ec25f80550976046c02c4055964a2c1410f8ace809f00640138069000e477c2409045000e477c15384bf046e12ec1eb851515d9006602a8069004e006423c807b054e001c13882a709820df402787d7017e092c054905e803301ec2858313003101560348055004d015e003856b10f24b9c287818f032e107c20d8d7880ab0a9c33d8559000e41142b58055007e018c02b806b1885015633d8559000e41142b58aeb15da0154035c31309464b9c1d1852f0c7a063c274901880d3009c00381bd054e19ec0cf4065814a43cc050406380ae0a6c01f806880af339c9e38c4480ab03e45764027800e009c8ef848108a60ccc02a9045097e015c6428cbb15ba01ec05e4057820e0a6c0b0402780aa015c03180271979018e02a805705ca047414d816102820df458d846b18e1015e1b88057000e445c27284e3255a066424788790ab24114032806f00c60214035807300f6034c731808708c23442042d01f06363aba032c057000e4ab40cc848f10f21564822801f00ca01ac03d807301a6021c588838d18cd01ce3918073079a04840914073846a1302032c0651d5d01ae039806b191501ce4a285aa80d72b4c09083cc80c7156406d8697078d) (ReplayFast.packedGroup 6 0xc8c28e9269195e1c745a884fb0bda0a6401a80550d1a32644118ca48063141418980da804f00c402880df004e09940a440278e46009c25f8513014e2f3a013c7230a9e144c0138bd481bf014463a80510062153c5ec829d01be29040778c79097e2fc46338a2b079503be2a7830720d9037e283830501b7459c4c840518062014406d81492166227c3f08be481b700c402883490a9e0c0a05cc54f0a0e2644599868b105e434c85f84330e75014605c805102922cfc25f8a8f1a562fc42038b1e80a312fc02882c3182102e639380b9029235049bb8b3f060e0fd4547886926ca34aa05cc7270a9e01440138c2280a3153c2074031806203ba01ec38716f500c602880070e8e036c1b7815d006212fc01e80b915b900f62a7803d21ea18f41978885111e408486990f70c9e0bac32690b3075615cc3128bdf1e122f6a018c15d17d62b8c0bf803114a604b486d8cae81b7014425f8bf101be00f40a48ca901b640c201ed0f5110a434c01e81ec81bf32f401e8a5280a3014406f8abf186e30cc9498bc680a3037c0ae80f100a2225c85f90f51b5a32e2078ccc1197a2fac57185050651037e06f80ef8a9e30dc5e38c310c7a2ddc44290d3205a2dea071c99b16ed037e06f80e3029228945f590f5229a22141a090d300a1038e07780e3197a293465c830b0dea06ec0a183f500c632a2071d0f5110a222c869882b216633040718b5081df036c393854f01de32f45268cb906b61bd40dd92530a0a262494f40ef8a9e43d42b9888521a642cc5298c8b0376494a071c5050be5037e06f803d0291037e283899101b720b441790d3217e42cc87a8cbc81b3149c29284b681ab0df4069c727000e1f5c3ec87cf217e1ccc29385531e562eba068c25d175d032e1448bbc8137051c04d40c589f6152c49b40bd853a1e1459987d70a4e14942a587cf096e2ec205dc54f023207640bf83470e4e1a2c15180e10f9e42f4880833d099604ec83e8098817330c465492790291027e29082d5013e05b2059c5210e3602a63618098814f152c31e914f206102962a7834c8147070c00140998a9e0262050c0bb034102762ec91ce8133266c876408ba4c6022c49b409385362ccc2a58c651762091c03940898a0a022450f834524c62ccc045c7d70a4e14943e784b68113141418983810fae1f7c3e790f7206215dc29385250a9a12dc5d38bb116ba0b645ce408783ba0faa042c7490a6d02060038749055a37847ba8fe103360b02039c2211e9a38d47b0406f9452158a035c29b03b101a65008b3f157101969c8888e8087153c023804315a5011e55f92af21da011c56a40638abe09ea02fcbaf21fe2c2202dd263154e0d1c20b405987020a1c22382cd0425015e2a7800300410076166801c80ab153c87a84631bdd014e32292af016e0fc2027ca4b005a2b6a024c6c30d9644bc65340478d86157404e400986b205fc06480091e55010e44784772569010603d847701a100f687a854f20a24b5a016c17f04a64e12013c63d0043453c809401d85ae0b5416282308033233c87a400d849e467c8374009a33648ca003c01d001a008400380090a32156c2c381991ad200640138a950c9e00b2013c021004e00f40204027800e002428c855b0b0e066400c8026807b001c004851923be114c6d18d690032010c1aa84bf0079010e4ff82a7087e18ec867888d112227bc43087e10dee1a4c87983808083001c00485191b4635a40298a508043001c00491df0a32156c2c381991ad2010452980211529010600391df0912156c896851908a6368c6b480410086290c4f983c1148d010e00391df0ab614642c38199004101065018a5114ba29d41aa80cb0cc20ecc3b58deb1bba20040fe8a0c807b191485080b880671bdc191871d0e3217b43618048803b007400640278c9e00f2010c0b7053600b43568ea4803b001c00485190ab6161c0cc8da323be006425f8021003a193c013802d198500760aa912d003a322c0208cae8043001c00c80210c9e00cc01ec58d273100ce00c864f000e009e013802d816e0e52013c0b705363af431f81608043001c0048519225a008405b8027044e0c3c1b78eae804f05542c192a08043002400c8007003b00741b78a2b016e3aba00ec5190dee0c8c00e871d053617b435986a51d4a1034803400d8032003408284bf00110036255800d0012146400c8007004200b46d18027006500b600485190032001c6b491df1b461224016803d1932314c14b8afa805b2914519802d13ed00f601e8c2915aa323463e935d0dca019201ecdd9007a040c391807b082e05d43eb87d90602434c85f8739212e1b94901403d85360a92010c0090a3200640038c971a16368c62884c315f1003600485190032001c010800d006735a46d18a45069e2992006c007001a008400c80090a32001c6d18027804e18f4259819c804f129c64940218ab644b2006c0090a3200640038c971a16156c6d18c51225a2be428a8d028013001c6b48019000e00f40048a4f198230cc39480210b86321c03d800d0a164b9c0de819715be12e490d8361071e1e443cb87f9113e4bfc1e8400d807a002400380211866330465f8019192a32ac6438391149e01ec2e1800d15be486c3c787ff06cd00862ad8517225a504c6d18cb9004e3282004c03d0032001c2b8800914a6008452180331492)) (q (ReplayFast.packedGroup 6 0x28200cc35b06be283a002c0070032001400f8c6c804f4afc58b401f800a001c00c8cb51a6a105469e40058032001c0028c6f000e00640028d37004e32dc00f808100aa2c62040c63d000e0d1c1e284170aa61f6469390bf127644ba02acd37196e0a740eb91af09da021200fc00717e212fc58c801f1a4d009e0038019000a34dc5448cb7004e34ec0038313053a0e043eb87d90f9e42fc88480d91771009e0038d37097e349c2a9910911221f840038cb71a6e0bd43c240058032001c0028027162632c400384c318d101260bf83550e46025c3c7814b257d009e0038747000a0064013805500920204030829d258631aa040c019009218f400280070e8e009c02a8723025a01841aa8c610aa60ef43994061800e30ba024c019000a001c3a3802700aa020428a8007196601249be863d216a1cba02ac00715b6015c14e805500c22c5202ac349025a0152013c019000a009c02b8007011a04dc61783b7038902360038a3880af001c5644027800e001400c802700ae0edc003808d026e4e2400381c5196502365428a4b053a4b0a02bc00715b62c5411589fc804f0064002800700ae12fc0468897113a42fc85180272212025c05a408d803200140038057097e0edc391873909b2375c0e28885004d015e0038adb069212fc02ac25d1611001600c8007000a050c02a8bf1037645340318d33068244f46914055803200145f881bb0286018c8a6834100ae075c8d7818500a9015e0038c61227a31aa02ac019000e015c9f580850b3244f498440058e4600640038055196231a45418349000a17946994005800e12fc691855318d232c41a489c5138e2ecc9f5824705f200ac1be80d506c6302432f86630fae16d40c086c90f9e2114002833880ab001c00c8055185e28e40468c6b0dd20c4c1338b7e811b18f40038c2f097e31842a98b77110a434c0468b7e80ab02040038723003201549f5840500c22ed202ac007030a15bc00c8055171d015e0038b8f00ae18f4123828d24fe04cc94b889701621eb41354081803212fc391800700ae0d2420280d080af2e3c1c48027857a329a00cc019004e015c6a18b25198631ec1a3817f03e9015e01380070e8e006402b80a7010207a458e4081853a02e45678597010102e614e8349257e1e1430a87df164243dc096843a814f32ec5708173186902061be80778fae107407090d30a4e14946ea4057804e006402b8b1d151a165c2008c731a7e43749374057804e006402b829d00ee2b3c51f859713261f7c1be4077853a0d2403092bf0f0a2c843ef84bf21ee10ea02bca5115c230d49c4926f197e152c25f8cac804f001c3a38019004e350c661829d00ae2a540dd819e80af00640138cc31a860a7402b8d45062609d202bc5070032009c6618d43053a12fc698854b0063116c59940278032009c65d8c730e520d2402b8a8d02862fc40dd8d3f00c6141401840578a0e179469f84bf006334a42a580cb1665009e00c802700622fc48a68c35053631dc1a087068063009c00c8c35147e0a74283803118ee116c3834031803230d425f8c650a96108459940278032009c0a18bf103764534031802f068202f46568b95197e11ec2a580ea804f006401381850ade00c402ac247051a0202018cb950c2a2f02013c0190e5212fc013927f113a43dc20290311959009e50f8b950842141c05e40218dd20d7c10c852704ed0066003854f004e006401087470062029c05c914d00ae0d0403b8dad18e100c60038747004e008400c8055006102e61728dad18e249bc58d403180ae01dc51d8c71053600c203bc54f0e260d245dd819480af30c465c8dad06be2e4202ac7230a9e1bdc25f832300aa0b9402b8195024a1b0c38c916309f214744c89125105a20bc41884d90dde1bcc3e790d3217e1e1c39d8b770c4216d405c8a3b159625544ab8c63188240dc62a82730e9e01dc0bd80cf081502e6172825b08ba0ce202bcadd24de30c202ac323097e1bdc0a7805500ae0d0417d902f249a0b148d782ad03320a6c10340578dee153c09286c30e3213e449b40558dee1c8c5268ca90a0e40c405288310d861fe43c387190e2e14742f68c85131201ec88a4051829e00d60568002804300643918027000e1d1c01a805500a2101405380570e46153c31e829d004213040ca40578376075c8d780571701029e190837f0d860b24092834108bd01562a790f5036e223a01ac7230a9e00d402a8507132220bc85f863d16ed01562a7863d014e008451b84bf147901462a7863d014e008461684bf186500d63918035069202e48338194806b153c87a80a7111e43dc2b989910af2141c237839f1491006600c8c75197a00d425f8d2b206220e43f09263177d00d600c8cbd0a9e35042828757163e06fc0188a8f229a0d0449b4019804e153c0038747003200d437b84bf06460144633863d053a13ec02a8a41028e0dfc1648b3306820bea02ac54f206220bc41c90bf0fc21cbc21386c3168a1c5c72885ed1f86311a028c4bf0dfa01440aa8bf101760b0c58840518e4e43d4053888f05c62a0201ac54f006a31e431e829d0eae301c0188ad1188e29040dd9370806b1c9c2a780350c7a0a741e2802103b20d048a68b22806b1c9c2a790f50c7a223c01090f70bee2a4a00cc54f186e43d431e888f111a43dc43085731916006466086f7097e) (ReplayFast.packedGroup 6 0xf601d8011003a0804550403b802200742a78abf145e235c96b401d803a00442a7803b148200f45f8914d18f20d0414d8505166500ee008801d000a141c01d899110721f843ba8863082e0a6c1808313060a0d0463c8bd9029e1bdc92682fb017e0b2477b91ab188d00f600e803b802230da00ec01d007645341a0808080770074008803d0076141c4c888390fc2218c1008313170100f601d854f0a0e264441790bf16ee20e43ba87e10e46029436185e710b2218c100830116de2ca437b80511ca206642838b7d126e0d04051403b8402284200ec01d025200ec0088c33003a1c8c5179013215620c436187f90f0e04cc2af90770082309a01dc4bf003b1c8c008801d185a3e44619401d8e4600442a78005185a13ec81880a5105a20bc3618167217e2ddc3228c29003a158431b805106461bdc0cc91ab16f61b1461383a71855007601e8bc6802f13ec290832f0a9e001c37b837f09de25742f6860d0d321abc6138b3d08ee01f41ea917107a60e4461583b122ba30a2008c727002e007400881bb0076011c03280c121564d94034406580d62c8a023cae30182330201dc54f24de02142a78adf008e41449724011800e00743a28017002200ec325836f00864b247cb403b8e4e454c88d84f900760194035806996463e445884065995e3304365809880770c840a38127247a073c88d851f09f2137c0b68f830a9e075c8a6818500ba0d0400c812b005a1104234893719150046003801d0e8a004401d836f00860d247cb404386de001c3a2815d1f2d00ee008864b002d004600e8017223613e428f8011010a153c93780428023005c1908147024e48f40e7911b0a3e13e426f816d1f06001c00e874503ae06148d7805d003204ac01680850a9e001c00880d709260194123828b00a63fd42328c8c80232604008896d08e203aa016c5610342054c8ed401980ba4cd415480910076006200ec017024e00145f884bf003a06640348097013e00b204bc005002e049c5f884bf003a06640348521065e1e3404b84bf013f01ac6579031187620bc1118c98812f1bdc588806f09f62bec04c80b30d86126a034c54f24de01a4050835b21664b4c44f84fb0fc2105c56c40698a9e49bc290832f0dee1e340428ad900d213ec054871880d3153c9378ad909f640c4059882f25e61a8c85f92af15a9007600b8521097e2fc488d801d005a05fc0358caf02ba436c5f5402d8a9e2b8c58892c908e9007600b832f024e48f404f8bf10a42446c1b7854f000a007493780a0803b049c197923d0a42153c1ad90b3112e44e485f875916ee1b0c31b83ed0e360b6c15883390d6209140fd4019803221040f7820525d10066103820f03fd005e00b801d0032141c4c8882d107203843f08069012e00b45cb406995c6498c557405981ba3d4a00ec01d06da005c393854f000a00642838991014a20b441788390d86434c85f87e1255e1ccc31b83850336066402c824724c60a2c5f5811f06ae02e43628fef1faa329488884651fd101665cb8b3f16f1007600b80190a0e1c9c2a78005000e2644052882f10721b0c85f87e10eea4abc399863700a2066c0cc80690e8a110405c86c500b22e5c652801d048e03340d78ee280b3498c02c83131785007695784410e4e2e5c66082470106029c00e8cae80d301440cc819b0c6e141c00286f7064646ac03480a3068224dc5cb8c9905161b1477b80cd1949028e0a7924d05f602fc8d782c502b23bda034cc8b24c62e7a00cc0170a9e294c5108289068a2ccc60484f909f61b0c55b8a80802f153c00b801924de01a42838991105a434c85980a1810a2aca034c54f24de02d44f789f31b5a4b4c03484fb097e27ea00cc0170e4e153c002836d0032141c4c8882d105e434c85f8b77255e18dc1c2819b033202148598b7117ba1b141af90b30cda2f7a00cc01706da153c002801901422ddc9578637070a066c0cc8085148a1b145128325148d0286442818b111d005e2a780a124de141c00b8727000a001c4c880a5105e1b0c85f8b77255e18dc05880a301731584057919f049e2a7c128800f0b2a10bc218906f091a2adc1d640b195aa02c455240b586920f22058c34908f9029e74e82691f7d005e05085070e4e153c00280a7032e066c0cc8991105a20bc41c90d3217e1f845bb92af0c6e02c405a835f004219b493180170d8a328205ac507132220bc85f92af0e4e153c05a854f0a0e264441790bf16ee18dc41887870ff202943618b8917261b147c88b8b171a119483b936f170d02c62a78507132220bc85f8b770c721c9c05285b5255e20e43f0882d21a61f3c0cc819b032e053c16e80070dee0c8c4ae80b106be091c795866d1036498c39d833903021bbc37986550562072c92f82fb0f8206bc422896f212225aa058c54f0a0e264441790bf16ee1c9c0528637255e20c43c387f9105a059c05880b5869224da058c323097e1b0c5c48b8d170e1b1423b807b222a2e2c2f683b305e21c5c277838f095e0034216843122220fdc10a843d1cde039c78a40a78142141c2a7805101c501965c48b8b00ca4aba050c0a1010a284c0108a4e81430b7439384bf010a22bc4588a1314920d7c12384fb20624494052882d0dde1bcc36787cf21a63cac19c873b030215b492f40858692020614d8194803f04bc00f40558cca0a14336401f8ac2))) (q (q (ReplayFast.packedGroup 6 0x3c5c035815b1fc5004e25f805101a9003e0018007002200242b08c6f177209b458c814f05ea13b414d84bf000a004c00b8199003216b400f80af108218c412784310172003c18e923a803f3a4c76d80e9019a3f642418d16803b3f4c6e982c0803349348d78fd4802f02b47a640138006001c0088009151231bc5dc826d1632053c191829b050200145b48043012a044a004c0030022001c65b4003800e004400180090026005c252823c802f31ac2618b14802700240038003002232cc0308adb0dd205fc3e88b8e8013001c0018723002215bc0c280090286049c0eb914d0376018c1a08013002e44f48da89b9112e227c85f87e120d6041400f92fd06020c1c0b68c0b00ba3e0c01640178022000c00380090376050c031914d0682004c3a2872305360db44e689cb229a0d040eb80bf0376049c0a183211f06446c0b6851f0b322ed400c80550256035c68940138e46001c65980ab194d002600280110006001c004801305ea08f2009c723000e31ac54283490bce0a8414d8417182a2d9401587d70fb2053c18f86550f9e434c85f873920d61b9467e85610b322ed419c80d90a7e0ac43998d1305fa0bec31b803509061b1403391d68013001c0018745002200146598061149600245f1830d255204e485980ed0d8622646538ab70f0e14448948c8280131ba400380610012329c2af8133029e001c5258061030a15bc3918b8f06be091c14587d11036014c2938897192244e485f82d906721ccc84b8c8300820ac431b86c300f60c7c88282db01723904271803880131ba439180070106162c44240038022001c001800900262fc40308bd124ca217c91c4013802200240018521065e1c8c00280070dee4bac5f88057024e37b40308c61076e1e340cc8553082e1f6485f906b212e257424b8c4a8013000c0088007002e0dc40098009003a48e444f87e100b500760038b7301ca2ad2004c00717c62e3c0048ada802f2fc40014013828e1bdc15c809a8007000c0088013007a0232009c0110006004c25f800506da005c00384a10e460a6c2f3802b01aa00fc5b986650c6e191455a824718062fe40348058802f001c1328a268027000c0088005000e01845258be300760db400384bf194e14042a9849d171e091c145897512f21bf4391867b2166014c0f188971132324489c90bf0f8a0ce484b873300520acc36186cf0c6e18e45a580b90c1a02747f5400386461bdc3918011000a001c25f800300c202345bf8c6105360bd40258553082e045c29f82a118961f6432a8c571682120c8ae90bf0c1a13848ce400380221c8c25f8005000e004c17a80230386017c02d80170aa61f5c0698049003a434c322800306c619b41ee919f0c6205e457f856108fd008e14d86f7064612fc02780470c1a07dc0a782dd000e01b4123841706c603543eb87d90a4e060401a87cf217e30240cb819b03320ce44ae86c30562497c277815105b60bf409e87bf001a023c83d821b0fda3f6c71c826300463f5a036c6fd0e4619ec0038baf122a244c08b841701aa154c31087d70fb21f6c31b86410c8a00d460490d3217e1fe43c38ba303360664364873912ba1b143798b991756473c03d84612229013e391800714320a6c123805314c6158402781990a7e035429c8a6e809f22ec0c2814f1f0640e400f80bf08aa01545374047829e0a0425f8723000e44641548047009e091c029853f054203545ab8b5b0c6e00d4034c56103321b12027c00705422caa023c185029e001c50c8a0b048e010c02980950b46298c71c8d4d0ac20b02009c007171e013c123828b008e053c2b7835f097e329c525897b12ee0c8c37b872300a632442b0801300d20664037800100da320c039c5b30a3a394424686fb0d560922036c07b00d901be2b080af1082003421786b5044d01b60a7835f06461bdc003806b035e01b411282fd05620b2419c924f0fa61a7c35a880b23ae16e2036ce411c0237dc35a80e91c7d01ae17f82251c7901a60c2814f12f63e0c81c801f017e115402a8c9c8027001c5c782470516014c648856103ee013c0c2814f0ade292c4ba897905ba1bf4034819700d606bc036919f108218c412793b3063a292c641807b00263532036cfd31db63c5418c80c3018e043c086889480d749348d7820280d3053c1238065815a01ca023c185029e15bc0038b8f14960aa45a5804319060254020816f033602b2021c3230dee182c28e91ab05920b5c0368ddb1b6208446e9404194962d2c03c82a9171e320c04a816f1a9a0b0201ec061000e2f445bf828905f100ee1ad82f517c500760038b8f00922a9a00bca3913fa09b450c40118022007400b8ad1007a00ec3ab8c78807700ec1978011003a005c568803d0a9e00144b38965097e319c27d806f126e314c1a08a2b0ac237b422f819902620afc24183fb077e0cd48d2403d8022005c61b403b802e00445208017003a004456885070a9e30dc25e8b84802f005c01d801d0022153c00280410e4600f456690ab0d861b2c8978ac6807b049c391832f0a4212fc56384fb20620294416882f0d86434c85f923920d62ac4561911b0f1a13bc0cc849a802f00ec391801d0022001455f801718660304855804322a6110a00bc723097e30b427d903121ae02944178831178e1b0c85f87f9002d00ee01d854f007a01061aa841d082d) (ReplayFast.packedGroup 5 0x31b45db8247196a0a2469e834900b20db40a7806480131ca490d817f0f1e44e425b40038002000c004800b05362c9463d834702fe2f141b8824717f603243c78793008a44e43da830106720a0c15881dd05c20bdc612400b8006000466140098012000c0008d4519860a6c63d8bc50112091c0a181bb00c900260018001198612fc698854b17e22a54283829b0061000e000800f0006004425f8009159e2c841a4800a80230044004c3550012105a008cacf161e0d240624003801e0004001814303ae06ec03191af17e200bc8a683410376024a007c001186a003c570817f002232fc3748219172900460008c35001e2b8425f8a991959003e0008c350e52000c5f88143229a06ec65f834100c61ba42828cad0a964a7c23b8c890a3e446c1b6400986aa01da001c00300120004283845b001e004463b832b1705004628387290bca022c5e0400f88b612fc14d837d16661f5c2a587cf1762036463240098006000451f8009143d002e14d8706801300849318a910fbe12fc87b90a88007000c0008c3514a22e545f4800b0002141c61a84bf195a152c8e090b28007000461a8a51172a0d7c123800915c2000c005c021197d00260bf9189233600da001c001097e32b45ca8c3514a2000c64b824706be1ca44c18985206220b441788390f9e434c3d68775006e206c39d828b016e11c40c181810dde1bcc32f826b0202190c03a4003829e000425f8cad06461bdc5ca8c35048e0014145835f0e5240c441687b10f9e434c19c866d0e760ac4651865505fa120c04391d6800300040018007002231bc5dc826d163245341b68003000e00440048f8300020c840a38bb9051213b40938c6f050227640c28bf103ae06ec056874502da3f84029805d05523404095802c8003000c0038011001231bc54480010dfa1d141898727000a2ee427682f505120de43eb87d90f9e42fc06c80fb20d61ccc8768d271a0218dc361813320ee02e466f8fe11fce01ec15482391c810006001800700222a240048d3b053612fc693850118de1c9c4ed89d7000a19ec5dc82f5000230641b683050272006c1bb8cdf0fae1f6c30587cf0f0e12dc026925502ca060c0c08b69021e01c4196800b002a4052000c0070006004400484ed053631bc00080531a0100060018007002200245448c6f177209b458c814f06461bdc17a84ed053612fc693828113b2276c4eb89dd000a158400782a90c1a004c0cb819900de000400b85ad0046345c014807319bd00a6066807b003e11847008edf045e1ab476b82691dc1008e24191d70d2e1b1200fc1f71cde3a647328df7021e043406180c7045e1d2c1f98e88802f)) (q (ReplayFast.packedGroup 3 0x2dc3068c6d176e091c25f8d2513a6273c66e807b08da0e4400f8115001a1ad40194015829e49348d780168023000400380031a7a32d46368a87176e002458b814f0016091c14487290692004c00c85ad0021004e0038cb51a7a179469c40118002001c0018d3d196a31b45db8009162e0a041448247030a002c0cd8199002202dc67f8323001e12a400e40119d263574160400f800e000c0008d3d196a2edc0078cdd209a14fc68a400f800a1bdc1918001000e000c69e8cb518da2edc0048b17029e002c0cc819b048e0a241a489d513a2009419c82b105fa07ac0078d150cca01fa007d0910d8a19ac34a821c8017) (ReplayFast.packedGroup 2 0x140008007000634f465a8c6d176e0a2401381bb00150016003800300022a1c65a8d3d18da1ca400285e7182d00160038003000232d40028d3d18da2a1c5db8009162e002c0cc819b032e091c394834900260c8c37b8011055200542d6800f001a16cc35a869f0a7e0f8468a400d99fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29883 : (runProg 6 (evenMask 217) (s29883,get4 s29883 0) p29883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h78 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7661,(R u1 Z3 1)⟩,⟨Z995,Z4934,Z995,Z995⟩,⟨(R u109 Z1930 109),Z5687,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,Z6735,Z2653,Z2653⟩⟩,⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1168,(R Z5046 u127 127),Z1168,Z1168⟩,⟨Z2077,(R Z5755 u96 96),Z2077,Z2077⟩,⟨Z2844,(R Z6925 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4308 u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1413,Z5294,Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R Z5831 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3073 u64 64),(R Z7175 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4580 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5539 u87 87) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2481,Z6182,Z2481,Z2481⟩,⟨Z3420,(R Z7351 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7814 u64 64),(R u65 Z34 65)⟩,⟨Z1019,(R (R Z4978 u87 87) u127 127),Z1019,Z1019⟩,⟨Z1981,(R Z5705 u126 126),Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R Z6774 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3918 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1218 8),(R (R Z5224 u87 87) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5771 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2876,Z6974,Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4420 u87 87) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1442 90),(R Z5310 u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2278 107),(R (R Z5852 u126 126) u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,(R Z7293 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z719 78),Z4624,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1772,(R Z5560 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z6268 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R (R Z7382 u16 16) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,(R (R Z5011 u93 93) u127 127),Z1039,Z1039⟩,⟨Z2021,(R Z5721 u93 93),Z2021,Z2021⟩,⟨(R u22 Z2752 22),(R Z6817 u64 64),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u8 Z302 8),Z4110,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1306 u93 93),(R Z5259 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2205,(R (R Z5787 u96 96) u127 127),Z2205,Z2205⟩,⟨Z2942,(R Z7053 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R Z4512 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,(R Z5368 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z5870 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3307,(R Z7310 u16 16),Z3307,Z3307⟩⟩,⟨⟨(R u78 Z816 78),(R Z4688 u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1828 107),(R (R Z5584 u87 87) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3561,Z7426,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1105 22),Z5030,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2056 8),(R Z5738 u93 93),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2804,Z6872,Z2804,Z2804⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4224,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1362,(R (R Z5275 u96 96) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z5811,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2992 90),Z7103,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4548 u93 93) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,(R Z5406 u126 126),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6064,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3351,(R (R Z7331 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z957,(R Z4716 u126 126),Z957,Z957⟩,⟨Z1877,(R Z5666 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6490 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3619,(R Z7577 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7674,(R u1 Z12 1)⟩,⟨Z999,Z4946,Z999,Z999⟩,⟨Z1955,(R Z5692 u127 127),Z1955,Z1955⟩,⟨Z2669,Z6745,Z2669,Z2669⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u22 Z1203 22),(R Z5050 u127 127),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2083,(R (R Z5759 u96 96) u126 126),Z2083,Z2083⟩,⟨Z2853,Z6933,Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R Z4384 u87 87) u96 96),Z455,Z455⟩,⟨Z1421,Z5298,Z1421,Z1421⟩,⟨(R u43 Z2250 43),(R Z5836 u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3078 u64 64),(R Z7180 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4586 u96 96) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5543 u87 87) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,(R Z6234 u16 16),Z2485,Z2485⟩,⟨Z3437,(R Z7357 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,Z4998,Z1024,Z1024⟩,⟨Z1990,(R (R Z5709 u93 93) u96 96),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4068 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R Z5231 u87 87),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5775 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,Z6997,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z498 78),Z4478,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,(R (R Z5329 u87 87) u93 93),Z1449,Z1449⟩,⟨(R u45 Z2305 45),(R Z5858 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 Z3121 45),(R Z7297 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4644 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R (R Z5565 u87 87) u127 127),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6288 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(R Z7388 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1045 22),(R Z5015 u96 96),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z2043,(R Z5726 u93 93),Z2043,Z2043⟩,⟨Z2763,Z6823,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z308 8),(R Z4116 u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5263 u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2213 43),Z5793,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,(R Z7057 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),(R Z4517 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,(R Z5376 u96 96),Z1576,Z1576⟩,⟨Z2329,(R Z5966 u16 16),Z2329,Z2329⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7318 u16 16),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z5654 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3579,(R Z7433 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1114 22),(R Z5034 u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2060,(R Z5743 u93 93),Z2060,Z2060⟩,⟨Z2810,Z6898,Z2810,Z2810⟩⟩,⟨⟨(R u8 Z357 8),Z4240,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1385,Z5281,Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R Z5815 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3005 43),Z7135,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z605,(R Z4556 u96 96),Z605,Z605⟩,⟨Z1592,(R Z5411 u127 127),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6088,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R Z7336 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z970,(R (R Z4732 u126 126) u127 127),Z970,Z970⟩,⟨Z1883,(R (R Z5670 u96 96) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z6568 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7606,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7684 u64 64),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z4968 u87 87) u93 93),Z1004,Z1004⟩,⟨Z1965,(R Z5697 u127 127),Z1965,Z1965⟩,⟨Z2674,(R Z6765 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1210,(R Z5054 u126 126),Z1210,Z1210⟩,⟨Z2092,(R Z5763 u96 96),Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R Z6945 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4400 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,(R Z5302 u127 127),Z1431,Z1431⟩,⟨(R u107 Z2270 107),(R Z5842 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3096,(R Z7184 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4601,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1742,(R (R Z5547 u87 87) u96 96),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6244 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,(R Z7372 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,(R Z5003 u93 93),Z1028,Z1028⟩,⟨Z1994,(R (R Z5713 u93 93) u96 96),Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z6788,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4083 u96 96),Z247,Z247⟩,⟨Z1254,(R Z5247 u93 93),Z1254,Z1254⟩,⟨Z2176,(R Z5779 u96 96),Z2176,Z2176⟩,⟨Z2884,Z7016,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),Z4494,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1459,(R Z5352 u93 93),Z1459,Z1459⟩,⟨(R u45 Z2310 45),(R (R Z5862 u126 126) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7302 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z767,Z4660,Z767,Z767⟩,⟨Z1784,(R (R Z5575 u87 87) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6302,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R (R Z7397 u16 16) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z5019 u96 96) u126 126),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2048,(R (R Z5730 u93 93) u126 126),Z2048,Z2048⟩,⟨(R (R Z2785 u86 86) u126 126),Z6842,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z318,(R Z4120 u127 127),Z318,Z318⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z5267 u93 93) u127 127),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u43 Z2218 43),(R Z5800 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2968 u26 26),(R Z7064 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4532 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1580,(R (R Z5381 u96 96) u127 127),Z1580,Z1580⟩,⟨(R u45 Z2334 45),Z6008,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,(R Z7322 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4702 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z5658 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R Z6446 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,Z7507,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3854,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1154,Z5038,Z1154,Z1154⟩,⟨(R u8 Z2064 8),(R Z5747 u93 93),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6905,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4248 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1395,Z5286,Z1395,Z1395⟩,⟨(R u107 Z2238 107),(R Z5822 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),Z7160,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z614,(R Z4564 u96 96),Z614,Z614⟩,⟨(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R (R Z5522 u87 87) u96 96),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2435,Z6112,Z2435,Z2435⟩,⟨Z3395,(R Z7340 u16 16),Z3395,Z3395⟩⟩,⟨⟨(R Z985 u87 87),(R Z4926 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1887,Z5676,Z1887,Z1887⟩,⟨Z2645,(R Z6712 u64 64),Z2645,Z2645⟩,⟨Z3644,Z7615,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7765 u64 64),(R u65 Z27 65)⟩,⟨Z1009,(R Z4974 u87 87),Z1009,Z1009⟩,⟨Z1969,(R Z5701 u127 127),Z1969,Z1969⟩,⟨Z2678,(R Z6769 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R u22 Z1214 22),(R Z5198 u96 96),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2101 u72 72),(R (R Z5767 u96 96) u127 127),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2871,Z6966,Z2871,Z2871⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4408 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(R Z5306 u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2274 107),(R Z5848 u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3101,Z7232,Z3101,Z3101⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4612,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1755,(R Z5554 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6252 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z7377 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5007 u93 93),Z1032,Z1032⟩,⟨Z2006,(R Z5717 u93 93),Z2006,Z2006⟩,⟨(R u22 Z2743 22),Z6806,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u78 Z282 78),Z4096,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1278 u26 26),Z5255,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R Z5783 u96 96),Z2201,Z2201⟩,⟨Z2889,Z7024,Z2889,Z2889⟩⟩,⟨⟨(R u43 Z522 43),Z4499,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1487 u30 30),(R Z5361 u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2314 109),(R Z5866 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z5580 u87 87) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3555,Z7415,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1098 22),Z5025,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2052,(R Z5734 u93 93),Z2052,Z2052⟩,⟨Z2796,Z6863,Z2796,Z2796⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4212 u93 93),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5271 u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 Z2224 43),(R Z5805 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2976 90),Z7087,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z573,(R Z4540 u93 93),Z573,Z573⟩,⟨Z1584,(R Z5395 u126 126),Z1584,Z1584⟩,⟨(R u109 Z2357 109),Z6044,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7327 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z923 90),(R Z4706 u127 127),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1867,(R (R Z5662 u93 93) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z6472,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,Z7572,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3861,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1161,Z5042,Z1161,Z1161⟩,⟨(R u8 Z2068 8),(R (R Z5751 u93 93) u127 127),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6919 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4272 u93 93),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1408,(R Z5290 u126 126),Z1408,Z1408⟩,⟨Z2242,(R Z5826 u126 126),Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z7171 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,(R Z4571 u96 96),Z618,Z618⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5531 u87 87) u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6156,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3412,(R Z7346 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z990,Z4930,Z990,Z990⟩,⟨(R u45 Z1892 45),Z5682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3654,(R Z7629 u64 64),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7663,(R u1 Z7 1)⟩,⟨Z996,(R Z4935 u126 126),Z996,Z996⟩,⟨(R u109 Z1931 109),Z5688,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,Z6736,Z2654,Z2654⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1169,Z5047,Z1169,Z1169⟩,⟨Z2078,(R Z5756 u96 96),Z2078,Z2078⟩,⟨Z2846,(R Z6927 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z406,(R Z4312 u127 127),Z406,Z406⟩,⟨Z1418,Z5295,Z1418,Z1418⟩,⟨(R u43 Z2247 43),(R Z5833 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3074 u64 64),(R Z7176 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4581 u96 96) u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1678,(R (R (R Z5540 u87 87) u93 93) u126 126),Z1678,Z1678⟩,⟨Z2482,Z6210,Z2482,Z2482⟩,⟨Z3432,(R Z7354 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7816 u64 64),(R u1 Z36 1)⟩,⟨Z1020,(R Z4991 u93 93),Z1020,Z1020⟩,⟨Z1982,(R Z5706 u127 127),Z1982,Z1982⟩,⟨(R u49 Z2688 49),(R Z6775 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3926,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1219,(R (R Z5225 u87 87) u96 96),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5772 u96 96) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,Z6978,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R Z4470 u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1443 90),(R Z5311 u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),Z5853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3108 45),(R Z7294 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨Z1774,(R Z5561 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z6278 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z7383 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R Z5012 u96 96),Z1041,Z1041⟩,⟨Z2022,(R Z5722 u93 93),Z2022,Z2022⟩,⟨(R u22 Z2753 22),Z6819,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u8 Z303 8),Z4111,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5260 u93 93),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2206,(R (R (R Z5788 u96 96) u126 126) u127 127),Z2206,Z2206⟩,⟨Z2946,(R Z7054 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4513 u93 93) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1573,(R (R Z5371 u93 93) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R (R Z5871 u126 126) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3312 u96 96) u126 126) u127 127),(R Z7313 u16 16),(R (R (R Z3312 u96 96) u126 126) u127 127),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4692 u127 127),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1833,(R (R Z5585 u87 87) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,Z7429,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1107 22),Z5031,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2057,(R Z5739 u93 93),Z2057,Z2057⟩,⟨Z2805,(R Z6873 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R Z352 u87 87),Z4228,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1365,(R (R Z5276 u96 96) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R Z5812 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2993 u126 126),(R Z7106 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4549 u93 93) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1589,(R Z5407 u127 127),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6072,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3352,(R Z7332 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z958,(R Z4720 u127 127),Z958,Z958⟩,⟨Z1879,(R Z5667 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6492 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7589,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7678,(R u1 Z18 1)⟩,⟨Z1001,Z4947,Z1001,Z1001⟩,⟨Z1956,Z5693,Z1956,Z1956⟩,⟨Z2671,(R Z6748 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5051,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2086,(R (R Z5760 u96 96) u127 127),Z2086,Z2086⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨Z459,(R Z4388 u87 87),Z459,Z459⟩,⟨Z1422,Z5299,Z1422,Z1422⟩,⟨(R u43 Z2251 43),(R (R Z5837 u126 126) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3080,(R Z7181 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4588 u96 96) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5544 u87 87) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2486,(R Z6235 u16 16),Z2486,Z2486⟩,⟨Z3439,(R Z7358 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5000 u126 126),Z1025,Z1025⟩,⟨Z1991,(R (R Z5710 u93 93) u96 96),Z1991,Z1991⟩,⟨(R u113 Z2714 113),Z6779,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5232 u87 87),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2155,(R Z5776 u96 96),Z2155,Z2155⟩,⟨Z2881,(R Z7000 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z499 90),Z4480,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1453 90),(R Z5335 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2306 45),(R Z5859 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3153 u93 93) u126 126) u127 127),(R Z7299 u16 16),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z3153 u93 93) u126 126) u127 127)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4648 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z5567 u87 87),Z1780,Z1780⟩,⟨Z2522,(R (R Z6290 u16 16) u64 64),Z2522,Z2522⟩,⟨Z3521,(R Z7390 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3797,Z87,Z87⟩,⟨(R u22 Z1051 22),(R Z5016 u96 96),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2044,(R Z5727 u93 93),Z2044,Z2044⟩,⟨Z2772,Z6824,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z309 8),(R Z4117 u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1342 90),(R Z5264 u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2214 43),(R Z5794 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2958,(R Z7058 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z554 107),(R Z4520 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1577,(R Z5377 u96 96),Z1577,Z1577⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R (R Z7319 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4698,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R Z5655 u93 93),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,Z7464,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z5035 u127 127),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2061,(R Z5744 u93 93),Z2061,Z2061⟩,⟨Z2816,(R Z6900 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z359 8),Z4242,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,Z5282,Z1388,Z1388⟩,⟨(R u107 Z2234 107),(R (R Z5816 u126 126) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),Z7149,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z608,(R Z4559 u96 96),Z608,Z608⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5412,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6092,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,(R Z7337 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z971,Z4921,Z971,Z971⟩,⟨Z1884,(R (R Z5671 u96 96) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z6608,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,Z7607,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7742,(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4969 u87 87) u96 96),Z1005,Z1005⟩,⟨Z1966,Z5698,Z1966,Z1966⟩,⟨Z2675,(R Z6766 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R u8 Z1211 8),(R Z5055 u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2097 u72 72),(R Z5764 u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2866 u64 64),Z6959,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4401 u87 87),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1432,Z5303,Z1432,Z1432⟩,⟨(R u107 Z2271 107),Z5844,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3098,(R Z7186 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4603,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1746,(R (R Z5548 u87 87) u96 96),Z1746,Z1746⟩,⟨(R u113 Z2506 113),(R Z6246 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,(R Z7373 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R Z5004 u93 93),Z1029,Z1029⟩,⟨Z1995,(R (R Z5714 u93 93) u96 96),Z1995,Z1995⟩,⟨(R u113 Z2725 113),Z6794,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4084 u96 96),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1267,(R Z5248 u96 96),Z1267,Z1267⟩,⟨Z2177,(R Z5780 u96 96),Z2177,Z2177⟩,⟨Z2885,Z7018,Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4496,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1464 u96 96),Z5358,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2311 45),Z5863,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7303 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z772,Z4664,Z772,Z772⟩,⟨(R u43 Z1789 43),(R Z5577 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6304,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,Z7399,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5020 u96 96) u127 127),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2049,(R (R Z5731 u93 93) u127 127),Z2049,Z2049⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z6847 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z320,(R Z4200 u87 87),Z320,Z320⟩,⟨(R u90 Z1348 90),(R Z5268 u96 96),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2221 43),(R Z5801 u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2970 u26 26),(R Z7065 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z559,(R Z4536 u93 93),Z559,Z559⟩,⟨Z1581,(R Z5388 u126 126),Z1581,Z1581⟩,⟨(R u45 Z2335 45),(R Z6028 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,(R Z7324 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4703 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R Z5659 u93 93),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6454,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3594,Z7568,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3858,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1158,Z5039,Z1158,Z1158⟩,⟨(R u8 Z2065 8),(R (R Z5748 u93 93) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2836 u87 87),Z6913,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4249 u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1397,Z5287,Z1397,Z1397⟩,⟨(R u107 Z2239 107),Z5823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),Z7161,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z615,(R Z4568 u96 96),Z615,Z615⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z5527 u87 87),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R Z2456 u64 64),Z6118,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3397,(R Z7341 u16 16),Z3397,Z3397⟩⟩,⟨⟨Z986,(R Z4927 u96 96),Z986,Z986⟩,⟨Z1888,(R Z5678 u126 126),Z1888,Z1888⟩,⟨Z2646,Z6713,Z2646,Z2646⟩,⟨Z3649,(R Z7617 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,Z7799,(R u65 Z28 65)⟩,⟨Z1016,(R Z4975 u87 87),Z1016,Z1016⟩,⟨Z1970,Z5702,Z1970,Z1970⟩,⟨Z2679,(R Z6771 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5199,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2102,(R Z5768 u96 96),Z2102,Z2102⟩,⟨Z2873,Z6967,Z2873,Z2873⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4412 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1437 u26 26),Z5307,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2275 107),(R Z5849 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3102,Z7234,Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4614 u126 126),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1756,(R Z5556 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6254 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7378 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1033,(R Z5008 u93 93),Z1033,Z1033⟩,⟨Z2017,(R Z5718 u93 93),Z2017,Z2017⟩,⟨Z2748,Z6808,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z291 78),Z4104,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1279 u26 26),(R Z5256 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R (R Z5784 u96 96) u126 126),Z2202,Z2202⟩,⟨(R u49 Z2902 49),(R Z7026 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4500,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1488 u30 30),(R Z5362 u127 127),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2315 109),(R Z5867 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z7307 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z804 78),Z4676,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1818 107),(R Z5581 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6400 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3557,Z7419,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1099 22),Z5026,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u8 Z2053 8),(R Z5735 u93 93),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2797,(R Z6868 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R Z348 u72 72),(R Z4216 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1357 90),(R Z5272 u96 96),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2225 43),(R Z5806 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2982 90),Z7095,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z579,(R Z4544 u93 93),Z579,Z579⟩,⟨Z1585,Z5398,Z1585,Z1585⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6050,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,(R Z7328 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z932 u86 86),(R Z4707 u127 127),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1869,(R Z5663 u96 96),Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,Z7573,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3862,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1162,Z5043,Z1162,Z1162⟩,⟨(R u8 Z2069 8),(R (R (R Z5752 u93 93) u126 126) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,(R Z6920 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z376 8),Z4284,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1409,(R Z5291 u127 127),Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R Z5827 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R Z7172 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4572 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5532 u87 87) u93 93) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6168 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3413,(R Z7347 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z991,Z4931,Z991,Z991⟩,⟨(R u109 Z1918 109),Z5683,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2650,Z6725,Z2650,Z2650⟩,⟨Z3656,Z7646,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7666 u64 64),(R u1 Z8 1)⟩,⟨Z997,(R Z4936 u127 127),Z997,Z997⟩,⟨Z1943,Z5689,Z1943,Z1943⟩,⟨Z2660,Z6742,Z2660,Z2660⟩⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1172,Z5048,Z1172,Z1172⟩,⟨Z2080,(R Z5757 u96 96),Z2080,Z2080⟩,⟨Z2847,(R Z6928 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z414 1),(R Z4376 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R Z5296 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2248 43),(R Z5834 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3075 u64 64),(R Z7177 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4583 u96 96) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5541 u87 87) u93 93) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R Z6232 u64 64),Z2483,Z2483⟩,⟨Z3433,(R Z7355 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,(R Z4992 u96 96),Z1021,Z1021⟩,⟨Z1985,(R (R Z5707 u126 126) u127 127),Z1985,Z1985⟩,⟨(R u113 Z2708 113),(R Z6776 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3946,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1220 8),(R Z5227 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5773 u96 96) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z6981 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z496 78),(R Z4472 u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1447,(R (R Z5312 u126 126) u127 127),Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R Z5855 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3113 45),(R Z7295 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4636,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R Z5562 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R Z6280 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z7384 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5013 u96 96),Z1042,Z1042⟩,⟨Z2032,(R (R Z5723 u93 93) u126 126),Z2032,Z2032⟩,⟨(R u22 Z2754 22),Z6821,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u8 Z305 8),Z4112,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5261 u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2210 43),Z5790,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2947,(R Z7055 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4515 u93 93) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1574,(R (R Z5372 u93 93) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2326 109),(R (R Z5872 u126 126) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3313 u96 96) u126 126) u127 127),(R Z7314 u16 16),(R (R (R Z3313 u96 96) u126 126) u127 127),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4693,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R (R Z5586 u87 87) u126 126) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7430,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1108 22),Z5032,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u8 Z2058 8),(R (R Z5741 u93 93) u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2807,Z6888,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z354 8),Z4232,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,Z5277,Z1383,Z1383⟩,⟨(R u107 Z2230 107),(R Z5813 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,Z7112,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4550 u93 93) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1590,Z5409,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6080,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3355,(R Z7333 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z959,(R Z4724 u126 126),Z959,Z959⟩,⟨Z1880,(R Z5668 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R Z6532 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7593,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7681 u64 64),(R u65 Z19 65)⟩,⟨Z1002,(R Z4950 u126 126),Z1002,Z1002⟩,⟨Z1962,Z5694,Z1962,Z1962⟩,⟨Z2672,Z6758,Z2672,Z2672⟩⟩,⟨⟨(R Z188 u72 72),Z3877,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 Z1205 22),(R Z5052 u126 126),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2087,(R Z5761 u96 96),Z2087,Z2087⟩,⟨(R Z2862 u64 64),Z6938,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z463,(R Z4392 u87 87),Z463,Z463⟩,⟨Z1423,Z5300,Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z5840,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3089,(R Z7182 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z699 78),Z4592,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5545 u87 87) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6236 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7360 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,(R Z5001 u127 127),Z1026,Z1026⟩,⟨Z1992,(R (R Z5711 u93 93) u96 96),Z1992,Z1992⟩,⟨(R u113 Z2718 113),Z6781,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4080 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R Z5233 u87 87) u126 126),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨Z2170,(R (R Z5777 u96 96) u126 126),Z2170,Z2170⟩,⟨Z2882,Z7012,Z2882,Z2882⟩⟩,⟨⟨(R u90 Z501 90),Z4484,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1454 90),(R (R Z5338 u87 87) u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2307 45),(R Z5860 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R Z7300 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z750,Z4652,Z750,Z750⟩,⟨Z1781,(R (R Z5570 u87 87) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R Z7393 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1068,(R Z5017 u96 96),Z1068,Z1068⟩,⟨Z2046,(R Z5728 u93 93),Z2046,Z2046⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6828 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4118 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5265 u93 93),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2216 43),(R Z5795 u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2960,(R Z7062 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z556 107),(R Z4524 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R Z5378 u96 96),Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z5982,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7320 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R Z5656 u93 93),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,Z7484,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z5036,Z1151,Z1151⟩,⟨(R u8 Z2062 8),(R (R Z5745 u93 93) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2819,(R Z6901 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z360 8),Z4244,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1391,(R Z5283 u126 126),Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z5817,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7151 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z612,(R Z4560 u96 96),Z612,Z612⟩,⟨(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R (R Z5417 u126 126) u127 127),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3393,(R Z7338 u16 16),Z3393,Z3393⟩⟩,⟨⟨(R Z983 u87 87),(R Z4923 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1885,Z5674,Z1885,Z1885⟩,⟨Z2628,Z6616,Z2628,Z2628⟩,⟨Z3639,Z7608,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7743,(R u65 Z25 65)⟩,⟨Z1006,(R Z4972 u87 87),Z1006,Z1006⟩,⟨Z1967,Z5699,Z1967,Z1967⟩,⟨Z2676,(R Z6767 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u22 Z1212 22),(R (R Z5056 u126 126) u127 127),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2098 u72 72),(R Z5765 u96 96),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2868,Z6961,Z2868,Z2868⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4403 u87 87),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1433,Z5304,Z1433,Z1433⟩,⟨(R u107 Z2272 107),(R Z5845 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3099,Z7215,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z708 78),Z4604,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1749,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z6248 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7374 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R Z5005 u93 93),Z1030,Z1030⟩,⟨Z1996,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z6800,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z260 8),Z4088,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1270,Z5253,Z1270,Z1270⟩,⟨Z2178,(R (R Z5781 u96 96) u126 126),Z2178,Z2178⟩,⟨Z2886,(R Z7021 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z512,Z4497,Z512,Z512⟩,⟨Z1477,Z5359,Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z5864 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7304 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z773,(R Z4668 u126 126),Z773,Z773⟩,⟨(R u43 Z1804 43),(R Z5578 u87 87),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2527 49),Z6320,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7406,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5023,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2050,(R Z5732 u93 93),Z2050,Z2050⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨Z341,Z4206,Z341,Z341⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5269 u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u43 Z2222 43),Z5802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2971 u26 26),(R Z7066 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,(R Z4537 u93 93),Z565,Z565⟩,⟨Z1582,Z5391,Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z6032,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z7325 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z883,(R Z4704 u126 126),Z883,Z883⟩,⟨Z1863,(R Z5660 u93 93),Z1863,Z1863⟩,⟨Z2575,Z6456,Z2575,Z2575⟩,⟨Z3613,Z7570,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3859,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1159,(R Z5040 u126 126),Z1159,Z1159⟩,⟨Z2066,(R (R Z5749 u93 93) u127 127),Z2066,Z2066⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6917 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4252 u127 127),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1398,Z5288,Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z5824,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R Z7162 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z616,(R Z4569 u96 96),Z616,Z616⟩,⟨Z1630,(R Z5528 u87 87),Z1630,Z1630⟩,⟨(R Z2457 u16 16),Z6120,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3399,(R (R Z7342 u16 16) u64 64),Z3399,Z3399⟩⟩,⟨⟨(R Z988 u87 87),Z4928,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1889,(R Z5679 u127 127),Z1889,Z1889⟩,⟨Z2647,(R Z6715 u16 16),Z2647,Z2647⟩,⟨Z3652,(R Z7622 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,Z7805,(R u65 Z30 65)⟩,⟨Z1017,(R Z4976 u87 87),Z1017,Z1017⟩,⟨Z1973,(R Z5703 u126 126),Z1973,Z1973⟩,⟨Z2680,(R Z6772 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1216 22),(R Z5206 u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5769 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,(R Z6970 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4414 u87 87) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1439 u26 26),(R Z5308 u126 126),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2276 107),(R Z5850 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3103,(R Z7237 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4616 u126 126),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1768,(R (R Z5557 u87 87) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z6264 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7379 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,(R Z5009 u93 93),Z1034,Z1034⟩,⟨Z2018,(R Z5719 u93 93),Z2018,Z2018⟩,⟨(R u22 Z2749 22),Z6810,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4107,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1283 90),(R Z5257 u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2203,(R (R Z5785 u96 96) u127 127),Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7033 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4504,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1489 u30 30),(R (R Z5363 u93 93) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z5868 u126 126) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R Z7308 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),Z4680,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1819 107),(R (R Z5582 u87 87) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z6402,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,Z7421,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),(R Z5027 u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2054,(R (R Z5736 u93 93) u126 126),Z2054,Z2054⟩,⟨Z2801,Z6869,Z2801,Z2801⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4217,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1360,(R Z5273 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z5809 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2987 90),Z7099,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z581,(R (R Z4545 u93 93) u126 126),Z581,Z581⟩,⟨Z1586,Z5403,Z1586,Z1586⟩,⟨(R u109 Z2360 109),Z6054,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R Z7329 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z936,(R Z4708 u127 127),Z936,Z936⟩,⟨Z1875,(R Z5664 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z6477,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,Z7574,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3863,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1166,Z5044,Z1166,Z1166⟩,⟨Z2070,(R Z5753 u96 96),Z2070,Z2070⟩,⟨Z2841,(R Z6921 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4288,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1410,Z5292,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z5829,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7173 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z633 45),(R Z4574 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5533 u87 87) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2478,(R Z6170 u16 16),Z2478,Z2478⟩,⟨Z3417,(R Z7348 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨(R u109 Z1924 109),(R Z5685 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R Z6730 u64 64),Z2651,Z2651⟩,⟨Z3671,Z7648,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R Z7672 u64 64),(R u1 Z9 1)⟩,⟨Z998,Z4943,Z998,Z998⟩,⟨Z1949,(R Z5691 u126 126),Z1949,Z1949⟩,⟨Z2666,Z6744,Z2666,Z2666⟩⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1201,(R Z5049 u126 126),Z1201,Z1201⟩,⟨Z2081,(R Z5758 u96 96),Z2081,Z2081⟩,⟨Z2852,(R Z6930 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z429,(R (R Z4380 u87 87) u93 93),Z429,Z429⟩,⟨Z1420,(R Z5297 u127 127),Z1420,Z1420⟩,⟨(R u43 Z2249 43),(R Z5835 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3077 u64 64),(R Z7178 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4584 u96 96) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5542 u87 87) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2484,(R Z6233 u16 16),Z2484,Z2484⟩,⟨Z3434,(R Z7356 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,Z4997,Z1022,Z1022⟩,⟨Z1988,(R (R Z5708 u93 93) u96 96),Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R Z6777 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u8 Z1221 8),(R Z5230 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5774 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,Z6995,Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4476 u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1448,(R Z5328 u87 87),Z1448,Z1448⟩,⟨(R u45 Z2301 45),(R Z5856 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),(R Z7296 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4640,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R (R Z5564 u87 87) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z6286 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7386 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1044 22),(R Z5014 u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2035,(R (R Z5724 u93 93) u127 127),Z2035,Z2035⟩,⟨Z2755,Z6822,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z306 8),(R Z4115 u126 126),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5262 u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2212 43),Z5792,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,(R Z7056 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4516 u93 93) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,(R Z5373 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z5903,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z7315 u16 16),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4695,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R (R Z5653 u93 93) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3578,Z7432,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1111 22),Z5033,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u8 Z2059 8),(R (R Z5742 u93 93) u127 127),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2808,Z6889,Z2808,Z2808⟩⟩,⟨⟨(R u8 Z356 8),Z4236,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨(R u107 Z2232 107),(R Z5814 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),Z7116,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4552 u93 93) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1591,(R Z5410 u126 126),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6084,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R Z7335 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4728 u127 127),Z960,Z960⟩,⟨Z1882,(R Z5669 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,(R Z7596 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7683,(R u65 Z20 65)⟩,⟨Z1003,(R Z4967 u87 87),Z1003,Z1003⟩,⟨Z1964,(R Z5696 u126 126),Z1964,Z1964⟩,⟨Z2673,(R Z6764 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R Z189 u72 72),Z3878,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1209 8),(R Z5053 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2089,(R Z5762 u96 96),Z2089,Z2089⟩,⟨(R Z2864 u64 64),Z6942,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z474,(R Z4396 u87 87),Z474,Z474⟩,⟨Z1430,(R Z5301 u126 126),Z1430,Z1430⟩,⟨(R u107 Z2269 107),(R Z5841 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3091,(R Z7183 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4596,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1731,(R (R Z5546 u87 87) u96 96),Z1731,Z1731⟩,⟨(R u49 Z2496 49),(R Z6242 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R (R Z7361 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R (R Z5002 u93 93) u96 96),Z1027,Z1027⟩,⟨Z1993,(R (R Z5712 u93 93) u96 96),Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z6787,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4081 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R Z5234 u87 87) u127 127),(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨Z2175,(R (R Z5778 u96 96) u127 127),Z2175,Z2175⟩,⟨Z2883,(R Z7015 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4488,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1455 90),(R (R Z5339 u87 87) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2309 45),(R Z5861 u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7301 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨Z1782,(R Z5572 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6298,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R (R Z7394 u16 16) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5018 u96 96),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2047,(R Z5729 u93 93),Z2047,Z2047⟩,⟨(R (R Z2784 u86 86) u126 126),Z6833,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z315,(R Z4119 u127 127),Z315,Z315⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z5266 u93 93) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u43 Z2217 43),Z5799,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2963,(R Z7063 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z557 107),(R Z4528 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5380 u96 96) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,(R Z7321 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4701 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5657 u93 93),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6442,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,(R Z7485 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨Z1153,Z5037,Z1153,Z1153⟩,⟨Z2063,(R (R Z5746 u93 93) u127 127),Z2063,Z2063⟩,⟨(R Z2834 u127 127),Z6904,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4246 u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1394,(R Z5284 u127 127),Z1394,Z1394⟩,⟨(R u107 Z2237 107),Z5819,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),(R Z7157 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z613,(R Z4563 u96 96),Z613,Z613⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R Z5521 u87 87) u93 93),(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3394,(R Z7339 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R Z984 u87 87),Z4925,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1886,Z5675,Z1886,Z1886⟩,⟨Z2636,(R Z6628 u64 64),Z2636,Z2636⟩,⟨Z3641,(R Z7611 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7755,(R u65 Z26 65)⟩,⟨Z1008,(R Z4973 u87 87),Z1008,Z1008⟩,⟨Z1968,(R Z5700 u126 126),Z1968,Z1968⟩,⟨Z2677,(R Z6768 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5197 u93 93),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R Z2100 u72 72),(R (R Z5766 u96 96) u126 126),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2870,Z6963,Z2870,Z2870⟩⟩,⟨⟨(R Z483 u26 26),(R Z4404 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1434 u26 26),(R Z5305 u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2273 107),(R Z5846 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3100,Z7219,Z3100,Z3100⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4608,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1754,(R (R (R Z5550 u87 87) u96 96) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6250 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R (R Z7376 u16 16) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,(R Z5006 u93 93),Z1031,Z1031⟩,⟨Z1999,(R (R (R Z5716 u93 93) u96 96) u127 127),Z1999,Z1999⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4092,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R Z1275 u26 26),Z5254,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2195,(R (R Z5782 u96 96) u127 127),Z2195,Z2195⟩,⟨Z2888,Z7023,Z2888,Z2888⟩⟩,⟨⟨(R u43 Z519 43),Z4498,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1484,Z5360,Z1484,Z1484⟩,⟨(R u109 Z2313 109),(R Z5865 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z7305 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z774,(R Z4672 u127 127),Z774,Z774⟩,⟨Z1807,(R (R Z5579 u87 87) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R Z6348 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3553,Z7411,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),Z5024,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2051,(R Z5733 u93 93),Z2051,Z2051⟩,⟨Z2795,(R Z6862 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z344,Z4208,Z344,Z344⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5270 u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 Z2223 43),Z5803,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2972 u26 26),Z7069,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z568,(R Z4539 u93 93),Z568,Z568⟩,⟨Z1583,Z5392,Z1583,Z1583⟩,⟨(R u109 Z2356 109),(R Z6040 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,(R Z7326 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R Z907 u26 26),(R Z4705 u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1866,(R (R Z5661 u93 93) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7571,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3860,Z156,Z156⟩,⟨Z1160,(R Z5041 u127 127),Z1160,Z1160⟩,⟨(R u8 Z2067 8),(R (R Z5750 u93 93) u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6918 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4260 u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1407,Z5289,Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z5825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),Z7164,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z617,(R Z4570 u96 96),Z617,Z617⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5530 u87 87) u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6140,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3401,(R Z7343 u16 16),Z3401,Z3401⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨Z1890,Z5681,Z1890,Z1890⟩,⟨Z2648,Z6718,Z2648,Z2648⟩,⟨Z3653,Z7628,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7807 u64 64),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4977 u87 87) u126 126),Z1018,Z1018⟩,⟨Z1976,(R Z5704 u127 127),Z1976,Z1976⟩,⟨Z2681,(R Z6773 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5207 u127 127),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5770 u96 96),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2875,Z6972,Z2875,Z2875⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4416 u87 87) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1441 90),(R Z5309 u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2277 107),(R Z5851 u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3104,Z7279,Z3104,Z3104⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4620 u127 127),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1769,(R (R Z5558 u87 87) u127 127),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6266 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7381 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,(R (R Z5010 u93 93) u126 126),Z1037,Z1037⟩,⟨Z2020,(R Z5720 u93 93),Z2020,Z2020⟩,⟨(R u22 Z2750 22),Z6812,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨(R u90 Z1284 90),(R (R Z5258 u93 93) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2204,(R (R Z5786 u96 96) u126 126),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R Z7037 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4508 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1490 u30 30),(R Z5367 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2321 109),(R Z5869 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R Z7309 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z810,Z4684,Z810,Z810⟩,⟨(R u107 Z1827 107),(R (R Z5583 u87 87) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3560,(R Z7422 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1102 22),(R Z5028 u127 127),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2055,(R (R Z5737 u93 93) u127 127),Z2055,Z2055⟩,⟨Z2802,Z6870,Z2802,Z2802⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4220,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1361,(R Z5274 u96 96),Z1361,Z1361⟩,⟨(R u107 Z2227 107),(R Z5810 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2988 90),Z7101,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4547 u93 93) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1587,Z5405,Z1587,Z1587⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6056,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3339,(R Z7330 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4712,Z941,Z941⟩,⟨Z1876,(R Z5665 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z6480,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3618,Z7576,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z1167,(R Z5045 u126 126),Z1167,Z1167⟩,⟨Z2076,(R Z5754 u96 96),Z2076,Z2076⟩,⟨Z2843,(R Z6922 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4296,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1411,Z5293,Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R Z5830 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R Z7174 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z634 45),(R Z4576 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5537 u87 87) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2480,(R Z6172 u16 16),Z2480,Z2480⟩,⟨Z3418,(R Z7349 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z993,Z4933,Z993,Z993⟩,⟨(R u109 Z1925 109),(R Z5686 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2652,(R Z6732 u16 16),Z2652,Z2652⟩,⟨Z3672,(R Z7651 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29883 ok29883)
