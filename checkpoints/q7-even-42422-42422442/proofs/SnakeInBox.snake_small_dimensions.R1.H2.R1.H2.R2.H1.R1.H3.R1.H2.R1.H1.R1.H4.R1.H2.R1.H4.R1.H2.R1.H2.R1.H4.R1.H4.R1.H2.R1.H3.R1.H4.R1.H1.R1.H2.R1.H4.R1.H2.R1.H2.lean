import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s31299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 11879686315) (lf 783720901484331052) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035209) (lf 1144046255204171888) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 6936804515414115024916) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 1080971124496269356) (lf 2885902347) (lf 2885902347)) (node (lf 132504104607917) (lf 9371783754641110941742) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 1062965522348212272) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 1153024869706203172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 466953) (lf 123156846329900) (lf 466953) (lf 466953)) (node (lf 466999) (lf 954863184882860086) (lf 466999) (lf 466999)) (node (lf 14564368585) (lf 9002749773083725561864) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280365750) (lf 1153029268155433002) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 26940786647049) (lf 116558836727892) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559225) (lf 116561118462036) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 1153011674090078222) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 8560136028093227171896) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8855274919476792344620) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 140752454746120) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 1153051256911921172) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 112163273834572) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 1008918478394589230) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 1044957721713770556) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 6936741474914936373286) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579279) (lf 918834390145531958) (lf 10671579279) (lf 10671579279)) (node (lf 33539064487979) (lf 105565599498298) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 6789194527430081380360) (lf 1827019) (lf 1827019)) (node (lf 17114816699) (lf 8560118009296671146032) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716168335497) (lf 774711503206318120) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 918844283468480584) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8781478919489890746382) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 7674728343549600366652) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 918828890037256236) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1004399484933111844) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574767) (lf 9002776810074652622884) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435940873) (lf 112161125761100) (lf 5435940873) (lf 5435940873)) (node (lf 3825508373) (lf 1080959576134516782) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406036) (lf 1062977069569114216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 1153029267886997542) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284316102818) (lf 102265185599546) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 68723570860077) (lf 123157785575482) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 8560117987306438590472) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 8560226095687728234544) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8560118005452542083208) (lf 1080969474960392232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 1080987069562355788) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1153051256509267982) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 9003074060844199149628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 6863008546213539004462) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 950362886877184042) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 8781451909986754379812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 696341) (lf 900812295054622760) (lf 696341) (lf 696341)) (node (lf 12416639155) (lf 1080969475899916342) (lf 12416639155) (lf 12416639155)) (node (lf 1728663) (lf 9002650693891923230728) (lf 1728663) (lf 1728663)) (node (lf 16443654372) (lf 8707664936990316838954) (lf 16443654372) (lf 16443654372))) (node (node (lf 8486322024707362447522) (lf 1144024267119116360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12550856879) (lf 927853686309896268) (lf 12550856879) (lf 12550856879)) (node (lf 843877) (lf 8707800026287440527368) (lf 843877) (lf 843877)) (node (lf 141304291786976) (lf 9002839868166017318962) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 8633913990596238000266) (lf 927833890268758056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 1144027563506499662) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 8707628896098669903892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 8781713142954398154832) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 12684992683) (lf 7527091331768779194412) (lf 12684992683) (lf 12684992683)) (node (lf 8560226109437932765320) (lf 950352988990685192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 1153022669609173012) (lf 16846250155) (lf 16846250155))) (node (node (lf 1400971) (lf 105565331415094) (lf 1400971) (lf 1400971)) (node (lf 1080969475564880044) (lf 123158188638254) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178595529) (lf 1099000916437008432) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 8560226089090658467876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 1144008873956327468) (lf 1269907) (lf 1269907)) (node (lf 8120639543) (lf 1144037462869262390) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 6936723444023752441864) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 8707908131370195288106) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112224777) (lf 15033679992) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559289) (lf 15033958524) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 6936741461720796839950) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 1153024871048380472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 900825490133680172) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 1004392886789505044) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307900154029) (lf 6789149506826970382372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198697611) (lf 15033983168) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825623077) (lf 7822347324439237607470) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 1062972120223285308) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 8560081975002093977638) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 319523) (lf 1080963976731164726) (lf 319523) (lf 319523)) (node (lf 16845873339) (lf 7822338323837052616762) (lf 16845873339) (lf 16845873339)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 1153022671488221232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121808009) (lf 7527055300772736909352) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 1080987069293920328) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 7674692289463813898254) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9002893916859104002108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 9371873825534146887724) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1044951123033391140) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 6936768495413189017636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 401417) (lf 113262784872526) (lf 401417) (lf 401417)) (node (lf 7852236837) (lf 1144009971320422446) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 1071986467847127148) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 6567833617236861780010) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 113262583857230) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 9372026955618059157562) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 7231970428395444469768) (lf 778319) (lf 778319)) (node (lf 141304358953199) (lf 1153035865627951152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 32438747504683) (lf 7527172394363048755240) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843527) (lf 1080976069077368908) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6567779561946705330196) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 1153055657642852412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335881) (lf 13087801502) (lf 335881) (lf 335881)) (node (lf 3288703017) (lf 1008906383766503470) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 1044951123436044330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017710) (lf 7674674287159932289060) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 450583) (lf 123156577894440) (lf 450583) (lf 450583)) (node (lf 12416639143) (lf 7822320307239519846454) (lf 12416639143) (lf 12416639143)) (node (lf 2023623) (lf 8707529810309797806088) (lf 2023623) (lf 2023623)) (node (lf 16443539668) (lf 9002839863767970807850) (lf 16443539668) (lf 16443539668))) (node (node (lf 1384489) (lf 1080976071359070284) (lf 1384489) (lf 1384489)) (node (lf 17114292399) (lf 112163071918156) (lf 17114292399) (lf 17114292399)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 1157564758318907584) (lf 8781496953679609561138) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 33538393350187) (lf 1144037461929738280) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 1080980467123880020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461608) (lf 6789194534027151147028) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490127) (lf 8781713156148537688168) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 819749698234925100) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 950362884595482632) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 8781496937186935144468) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 107215270133818) (lf 11476885643) (lf 11476885643)) (node (lf 7717969971) (lf 1144019870146347054) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 1098976173398679602) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 8707908128071660404772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579275) (lf 123156980547630) (lf 10671579275) (lf 10671579275)) (node (lf 8120639529) (lf 100063880609846) (lf 8120639529) (lf 8120639529)) (node (lf 1007691) (lf 6494019600652427411464) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 1153051258388316202) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57728185999369) (lf 131951999549552) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695665) (lf 1144046259633373296) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 6936768483318561112078) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 1153035866164822072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 61026049810471) (lf 123158188621868) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432139) (lf 1004403881905946644) (lf 14027432139) (lf 14027432139)) (node (lf 130307497500845) (lf 6494019616045590200356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113811198828687) (lf 13087801464) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094058517) (lf 8855392014166615818286) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632852) (lf 140750105600060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 8560118003799113007142) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1368227) (lf 105565599809594) (lf 1368227) (lf 1368227)) (node (lf 12550758555) (lf 9371864826031473524794) (lf 12550758555) (lf 12550758555)) (node (lf 2056347) (lf 6936777487219280986120) (lf 2056347) (lf 2056347)) (node (lf 14020088513050138345532) (lf 8707709976285125509168) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104447385737) (lf 1008906383363850280) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907571875973) (lf 109959485259848) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 9002857862773317533710) (lf 7449944167) (lf 7449944167)) (node (lf 3506485) (lf 8781587031169715273788) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 9371900847131911159852) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929465358) (lf 1099000915631702052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 8707655926492527198244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023082331226120) (lf 131956429316208) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11363716799950965997588) (lf 837769594302578742) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 103367511432038938879508502) (lf 140753864646772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 7674638261661448142890) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811084653856798556166) (lf 12886196344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953542815) (lf 918844288031883336) (lf 12953542815) (lf 12953542815)) (node (lf 2089183) (lf 8781496930589865377800) (lf 2089183) (lf 2089183)) (node (lf 17114816759) (lf 8781713125362212110384) (lf 17114816759) (lf 17114816759))) (node (node (lf 102816082665643) (lf 8855337967672552390696) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 1144026463994871884) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8707601874500905631764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408201) (lf 8707908145663846449220) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110512261111943) (lf 15033983134) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524526761) (lf 7379535394676855488558) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465229) (lf 140752455024682) (lf 5436465229) (lf 5436465229)) (node (lf 9372022478413690945710) (lf 9002839860469435924516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282224791) (lf 1144006674933071912) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 1008918478931460150) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8560136020396645777450) (lf 7986896951) (lf 7986896951))) (node (node (lf 57727112241189) (lf 954876381304094798) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114259615) (lf 123159128309838) (lf 17114259615) (lf 17114259615)) (node (lf 1925351) (lf 1153052355618258952) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 9002947954557074407474) (lf 3227907) (lf 3227907))) (node (node (lf 59927477723179) (lf 6715398563727063498796) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614601) (lf 1144030862041382996) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992018976014504) (lf 9002803822876323872788) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473749) (lf 1153052362060709992) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 7527109346167288709164) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1062965519663857672) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 9002947938064399990804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1417349) (lf 109964048269347) (lf 1417349) (lf 1417349)) (node (lf 133603213631667) (lf 8855337970971087274030) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670284) (lf 950367286131720252) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363561) (lf 1153051257985663012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1548437) (lf 1144009973467955246) (lf 1548437) (lf 1548437)) (node (lf 12416630952) (lf 918839889582719034) (lf 12416630952) (lf 12416630952)) (node (lf 1810635) (lf 8560054936911655288840) (lf 1810635) (lf 1810635)) (node (lf 8523833459) (lf 8707664940288851722288) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104447402149) (lf 139648580960380) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9002803819577788989454) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 8781713129760258621496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (node (lf 11879702699) (lf 1144019870012129324) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 140752454844436) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 7674611236765148987428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927837191354310794) (lf 139651064529022) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7852154901) (lf 1080987067549089838) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771093) (lf 140752455237700) (lf 134704738771093) (lf 134704738771093)) (node (lf 8892402629997261095088) (lf 8560136018197622521894) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 954865386187817018) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 954865383906115642) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 1153019370268934152) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 7674728336952530599984) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128105521160329) (lf 9371783751342576058408) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 8855365009061525962828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 8707800029585975410702) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 8781695117560772362300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 9372026947921477763116) (lf 16040452263) (lf 16040452263)) (node (lf 114912858267791) (lf 950356289807319082) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058031) (lf 6789203550022498926628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 139653010710654) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 918839889314283574) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023641) (lf 6936615357632695353352) (lf 2023641) (lf 2023641)) (node (lf 8389599349) (lf 9002803834970951778346) (lf 8389599349) (lf 8389599349))) (node (node (lf 100616656707719) (lf 954873082769211464) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114341559) (lf 1080973874617516104) (lf 17114341559) (lf 17114341559)) (node (lf 1013431976714764496) (lf 8707745983091911983112) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304358904033) (lf 1153055656837546032) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 129205167055019) (lf 1008918477991936040) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874309) (lf 1080977168320561230) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 6494019607249497178132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375437) (lf 1153055658179723332) (lf 3375437) (lf 3375437)))) (node (node (node (lf 900812293645844612) (lf 139651064250494) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 1008908582789791790) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843418185) (lf 950373882396278832) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 8560136017098110894116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 466967) (lf 900814494077878316) (lf 466967) (lf 466967)) (node (lf 12282290327) (lf 927841587118587958) (lf 12282290327) (lf 12282290327)) (node (lf 8120901705) (lf 7231862342004387381256) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 1153024870108856362) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174537) (lf 113260301877326) (lf 31338833174537) (lf 31338833174537)) (node (lf 1144019870952112286) (lf 1144027567935701070) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1990891) (lf 6493992582353198022670) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 9003074055346641010738) (lf 3482023) (lf 3482023))) (node (node (lf 59927477723173) (lf 7822203208151649861676) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 139653010145400) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 7674647256766074994708) (lf 7449960491) (lf 7449960491)) (node (lf 3408215) (lf 1153055660998295662) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 103915460059301) (lf 9371729710346070769708) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906121) (lf 139646433460344) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 7674674278363839266836) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033517067) (lf 105564794544174) (lf 5033517067) (lf 5033517067)) (node (lf 132504104607913) (lf 918839888777412654) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573325) (lf 1062972119417978928) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695729) (lf 7674728330355460833316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832359645192) (lf 1080958479173025836) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 8560226092389193351210) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727649128485) (lf 116558836760660) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559217) (lf 1144030866470584404) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 6936723447322287325198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 8707709980683172020280) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 837764096744439852) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 950373880114577422) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623227781164) (lf 1153055654958497812) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5301985295) (lf 113262785462350) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 918829989548884014) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 1062952873400885308) (lf 1728707) (lf 1728707)) (node (lf 141303419347177) (lf 8707628905994274553894) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546511) (lf 927841589400289334) (lf 10671546511) (lf 10671546511)) (node (lf 11585104750433446281242) (lf 105565599531066) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 2056415) (lf 6936768480020026228744) (lf 2056415) (lf 2056415)) (node (lf 16846315707) (lf 8707691961886615994416) (lf 16846315707) (lf 16846315707))) (node (node (lf 128105521160359) (lf 9371720700947792756776) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 9002839848374808018958) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 8560172059089269456956) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 9371864818334892130348) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 1004403882979688484) (lf 15906480325) (lf 15906480325)) (node (lf 62129856700463) (lf 1153014974101405732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 401423) (lf 112163273244748) (lf 401423) (lf 401423)) (node (lf 7852204069) (lf 1080959576402952238) (lf 7852204069) (lf 7852204069)) (node (lf 9003002017000365523092) (lf 1071984268823871592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1153049059096592422) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412490009117514285188) (lf 1144016570537721914) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107757) (lf 1144037463137697850) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 8707691939896383438856) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985975) (lf 8707800048277673082928) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8560118009301034123400) (lf 105564391538728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 123158993535052) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1153055654555844622) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 1153051259596275772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 3288719405) (lf 7527091332868290822190) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1004406082405629994) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 9002812838871671652388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 918826693564137512) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 105565331062838) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 1152999579059339272) (lf 1827015) (lf 1827015)) (node (lf 16443654356) (lf 9002812842170206535722) (lf 16443654356) (lf 16443654356))) (node (node (lf 8486285992611741450374) (lf 927853684028194892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12550856863) (lf 954875284074168396) (lf 12550856863) (lf 12550856863)) (node (lf 876647) (lf 8781587002582412951560) (lf 876647) (lf 876647)) (node (lf 141304291786944) (lf 1153022671622438962) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8633913991695749628042) (lf 8855392010868080934952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877828) (lf 123159530373204) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 9002776801278559600660) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359055) (lf 1153051260938453072) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 7600878308063751618604) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 950356287525617672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 7231970434992514236436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1663115) (lf 107215270101046) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880040) (lf 1080969475363045422) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353743) (lf 140751649767472) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 8707800041680603316260) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269899) (lf 105564794503214) (lf 1269899) (lf 1269899)) (node (lf 466985) (lf 1080963974181027894) (lf 466985) (lf 466985)) (node (lf 1007709) (lf 7674593206973476683784) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 1153049059365027882) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31339370061833) (lf 15033679996) (lf 31339370061833) (lf 31339370061833)) (node (lf 17248559281) (lf 139653010686078) (lf 17248559281) (lf 17248559281)) (node (lf 7047258181) (lf 7674611224670521081870) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8707746009480191049784) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 918839888643194924) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504266) (lf 950352989795991572) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823949) (lf 6936723459416915230756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 131954281570416) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825623061) (lf 927837188803641390) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 1071972722408276028) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 8707655927592038826022) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 352291) (lf 100066162311222) (lf 352291) (lf 352291)) (node (lf 103916399648939) (lf 1008918479199895610) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 8707655911099364409352) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 7231970450385677025328) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289445) (lf 7600842277067709333544) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 1080973869785677896) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 8560136005003482988558) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1153029269363392572) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 11745452199) (lf 1008922876306948140) (lf 11745452199) (lf 11745452199)) (node (lf 61028331806735) (lf 1044957720103157796) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 7231916400593078714404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 663561) (lf 113262784905294) (lf 663561) (lf 663561)) (node (lf 7852236821) (lf 1144009971320455214) (lf 7852236821) (lf 7852236821)) (node (lf 974919) (lf 1099008065611399276) (lf 974919) (lf 974919)) (node (lf 16846348531) (lf 6789194546121779052586) (lf 16846348531) (lf 16846348531))) (node (node (lf 30239724216359) (lf 116561118740564) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565801365676) (lf 102262903865402) (lf 105565801365676) (lf 105565801365676)) (node (lf 1040479) (lf 7674692286165279014920) (lf 1040479) (lf 1040479)) (node (lf 17249067255) (lf 8707908134668730171440) (lf 17249067255) (lf 17249067255))) (node (node (lf 90068884532267570048622626) (lf 7600959370658021179432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 9372026965513663807564) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 8707800059272789360708) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598025) (lf 109964250300488) (lf 598025) (lf 598025)) (node (lf 7583703085) (lf 819750797746552878) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1062965521945559082) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 8560118002699601379364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 1080956280149770280) (lf 10671546515) (lf 10671546515)) (node (lf 12416639127) (lf 900819989354315830) (lf 12416639127) (lf 12416639127)) (node (lf 1630359) (lf 1153002877594271752) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 1153022671085568042) (lf 2023543) (lf 2023543))) (node (node (lf 26940786663461) (lf 112160790216780) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114292383) (lf 112163071950924) (lf 17114292383) (lf 17114292383)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885)) (node (lf 141303352131776) (lf 9002857882564526833714) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 59926672416811) (lf 1080956277599633448) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 9372026969911710318676) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 6936768486617095995412) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 9003074085033454960744) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 12685025453) (lf 819749698503360556) (lf 12685025453) (lf 12685025453)) (node (lf 5302231115) (lf 1004406080123928584) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662989) (lf 9002857866071852417044) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624500363) (lf 927848738104918074) (lf 13624500363) (lf 13624500363)) (node (lf 7718002739) (lf 7527172397661583638574) (lf 7718002739) (lf 7718002739)) (node (lf 132506252353737) (lf 140752455090226) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 1153049058962374692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550660251) (lf 1080959578684653614) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719529) (lf 1144014369366933558) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 6936741458422261956616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 1153055656434892842) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824421) (lf 1144046257351671920) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 12885917816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693605) (lf 7674638246268285353998) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8707908139066776682552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 1080969475228827692) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980293) (lf 1062965520469164052) (lf 13758980293) (lf 13758980293)) (node (lf 1080994218402152652) (lf 6567806592340562624548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 783713206178758790) (lf 12886237308) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7852236851) (lf 954858786567913518) (lf 7852236851) (lf 7852236851)) (node (lf 102762974708232082422267924) (lf 140752455172156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 1153022670817132582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1400995) (lf 900822190659272762) (lf 1400995) (lf 1400995)) (node (lf 16845856939) (lf 9371873833230728282170) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956932425629850) (lf 7674647250169005228040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 8781496952580097933360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101716705222793) (lf 819747499211669544) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377247941) (lf 1144024264971583560) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1153024868229808142) (lf 7047274535) (lf 7047274535)) (node (lf 3522869) (lf 9002947960054632546364) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 1080987067414872108) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929432590) (lf 140751649669156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 8781442902787499622436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 15033983096) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 837769594571014198) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 6051171642093026263048) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 8560081977201117233194) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120682653817520134) (lf 12886196348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341563) (lf 927851487286640712) (lf 17114341563) (lf 17114341563)) (node (lf 1826975) (lf 9002857859474782650376) (lf 1826975) (lf 1826975)) (node (lf 17114816751) (lf 9003074054247129382960) (lf 17114816751) (lf 17114816751))) (node (node (lf 129204361732267) (lf 900812292504485928) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 9371900865823608832078) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 9002749779680795328532) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 9003056050843736145988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261111941) (lf 131954482856048) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783085) (lf 7527109347266800336942) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434569) (lf 950362887279837232) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1153022670682914852) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 783720903766032428) (lf 12282159239) (lf 12282159239)) (node (lf 12282388647) (lf 918834387595395126) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 6567779555349635563528) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 8707709972986590625834) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061863) (lf 123159128031310) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114194079) (lf 1080977173152399438) (lf 17114194079) (lf 17114194079)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 1153035865762168882) (lf 3252619) (lf 3252619))) (node (node (lf 33538393350181) (lf 7379481350381815316524) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147913) (lf 131956428734576) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1153018271562596372) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 1153055660595642472) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 15906218149) (lf 7600896322462261133356) (lf 15906218149) (lf 15906218149)) (node (lf 15772278987) (lf 1071972718918615048) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 1153035863748902932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1679493) (lf 109964048269379) (lf 1679493) (lf 1679493)) (node (lf 133602945163411) (lf 900815591307804718) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898670280) (lf 950373883201585212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 1153052357497307172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810581) (lf 837769596852715574) (lf 1810581) (lf 1810581)) (node (lf 105565532897448) (lf 954868686601748538) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 8707628889501600137224) (lf 2056413) (lf 2056413)) (node (lf 8523833403) (lf 9002812845468741419056) (lf 8523833403) (lf 8523833403))) (node (node (lf 101716705222823) (lf 6715389554328785485864) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663171) (lf 1008918480139419720) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1153018271159943182) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 9003074058645175894072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 97318524510351) (lf 900814491527741484) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 950352990869733412) (lf 14027432133) (lf 14027432133)) (node (lf 1080994217999302828) (lf 8560054952304818077732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927837191354310790) (lf 123158725681224) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094107685) (lf 123156980236334) (lf 4094107685) (lf 4094107685)) (node (lf 134704470204565) (lf 1044951125986181200) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107209818288) (lf 8707709970787567370278) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 125905692598437) (lf 123157785854010) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 9371900854828492554298) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 6936804508817045258248) (lf 8389369933) (lf 8389369933)) (node (lf 1720444884832141406) (lf 8560172052492199690288) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6789194545579406164104) (lf 900825489865244712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 9371873843126332932172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 8781587005880947834894) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 9003056046445689634876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 94566322470956) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1004399485335765034) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 6936777502612443775012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 774711505488019496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 927847088569040950) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777815) (lf 7231763262812585050120) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 1153018273038991402) (lf 8121131093) (lf 8121131093))) (node (node (lf 127004935774343) (lf 1080973872335814728) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953444511) (lf 109964048662600) (lf 12953444511) (lf 12953444511)) (node (lf 1153045214564942040) (lf 9002893888271801679880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904001) (lf 6936804531906789441586) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6862972516324592599178) (lf 8855355982071061905448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 1080977168588996686) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 6567806583544469602324) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391821) (lf 8707908152260916215888) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109962438189190) (lf 105564391890984) (lf 109962438189190) (lf 109962438189190)) (node (lf 132504104607919) (lf 8855274920576303972398) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436448841) (lf 1004417077924724784) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 8707709969688055742500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 172041) (lf 918828892587393068) (lf 172041) (lf 172041)) (node (lf 16577388711) (lf 9371873831031705026614) (lf 16577388711) (lf 16577388711)) (node (lf 729161) (lf 7674584199774221926408) (lf 729161) (lf 729161)) (node (lf 17114783975) (lf 7674728333653995716650) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728185999399) (lf 1144027565653999694) (lf 57728185999399) (lf 57728185999399)) (node (lf 1144019870952046750) (lf 123159530963028) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1925315) (lf 6936714440123032567822) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1153055656971763762) (lf 3514795) (lf 3514795))) (node (node (lf 11068532865974057410602) (lf 1008901985585709100) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128106595131529) (lf 139653010145404) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8707664924895688933396) (lf 16040960235) (lf 16040960235)) (lf 3424599))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 11611234469) (lf 864791195556429868) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 950349690455752712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 8707691946493453205524) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 107215270035502) (lf 1171595) (lf 1171595)) (node (lf 864788446912544936) (lf 927847088032170030) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 132505178595533) (lf 1071972721602969648) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 8560172045895129923620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959644171) (lf 94568604172332) (lf 3959644171) (lf 3959644171)) (node (lf 3825655849) (lf 123157517107254) (lf 3825655849) (lf 3825655849)) (node (lf 123159866671304) (lf 6494001586253917896712) (lf 123159866671304) (lf 123159866671304)) (node (lf 66528306077753) (lf 8707800044979138199594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833158153) (lf 1144030864188883028) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559293) (lf 131956429291632) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 8781397854696597929998) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 8781496956978144444472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 837764097012875308) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 1004417075643023374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 6272640672762163413028) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 116561320345684) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929061901273685835922) (lf 918829989817319470) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 1062965523153518652) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 6789194543922755797030) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 954863187164561462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685107379) (lf 1144019870951653434) (lf 12685107379) (lf 12685107379)) (node (lf 1826971) (lf 7231916385199915925512) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 8781478938181588418608) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104447402121) (lf 864786797241417768) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 954873080487510088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1153022669206519822) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 8707746011679214305340) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 11879702671) (lf 927836089292013612) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 950362886474530852) (lf 15906611405) (lf 15906611405)) (node (lf 69826438094895) (lf 6567833613938326896676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 663567) (lf 954876383787122766) (lf 663567) (lf 663567)) (node (lf 7852204053) (lf 9372026949020989390894) (lf 7852204053) (lf 7852204053)) (node (lf 778329) (lf 140753059340392) (lf 778329) (lf 778329)) (node (lf 16577896691) (lf 1153051258119880742) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026913085091496068) (lf 109964048973896) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953559227) (lf 1080966173204283450) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 9002839845076273135624) (lf 1810645) (lf 1810645)) (node (lf 141304358985967) (lf 8781587024572645507120) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8560118009301034107016) (lf 105564391571496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 1144037464345657420) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 6272631656766815633428) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 9003083068043453907004) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899020807) (lf 107214867251258) (lf 4899020807) (lf 4899020807)) (node (lf 3288719401) (lf 7600878309163263246382) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 950367284923760682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 1153019372147982372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295408773) (lf 927833892818894888) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 105565331095606) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 6936642379230459625480) (lf 2023647) (lf 2023647)) (node (lf 134706416615636) (lf 6936804527508742930474) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8486322021408760414342) (lf 954875281792467020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114292407) (lf 123158994092108) (lf 17114292407) (lf 17114292407)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291655872) (lf 8560136024794692288562) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1417261) (lf 954855488033030184) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 123159530405972) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 1153014973027663892) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440975) (lf 1153052360450097232) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 7822239236948668891180) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769480) (lf 1004399483054063624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 7674692292762348781588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 123158390030390) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 105564794191918) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085556937) (lf 140752455073840) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 9002947946860493013028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1532059) (lf 918829992099020846) (lf 1532059) (lf 1532059)) (node (lf 8120639529) (lf 1080963974449463350) (lf 8120639529) (lf 8120639529)) (node (lf 761883) (lf 8560036922513145774088) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 8781713122063677227050) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57728186064937) (lf 139653010407550) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557171377) (lf 131954281218160) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 8707628892800135020558) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1153029269094957112) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 927847087897952300) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802504260) (lf 950356288330924052) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057823917) (lf 8560036937906308562980) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955783) (lf 131954483134576) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204083) (lf 927837189072076846) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632900) (lf 140750105501756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 1153018272770555942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 417827) (lf 100066162343990) (lf 417827) (lf 417827)) (node (lf 12550824107) (lf 918836586618650682) (lf 12550824107) (lf 12550824107)) (node (lf 2056395) (lf 9002803816279254106120) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 7674692308155511570480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101716168319113) (lf 1008901985317273640) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 1080973870054113352) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 8707709957593427836942) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 8560226102284798001212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 8855392013067104190508) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 1062965521542905892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567638062) (lf 7674638258362913259556) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219401) (lf 1144027568137027662) (lf 5436219401) (lf 5436219401)) (node (lf 7852040213) (lf 864793395250806838) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 140753327775852) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 6936768498711723900970) (lf 16577880243) (lf 16577880243))) (node (node (lf 88858040197222780681601030) (lf 15033958558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953542839) (lf 1144016568390189114) (lf 12953542839) (lf 12953542839)) (node (lf 1843423) (lf 8560136001704948105224) (lf 1843423) (lf 1843423)) (node (lf 17249067247) (lf 8781695110963702595632) (lf 17249067247) (lf 17249067247))) (node (node (lf 90068884478223274941366282) (lf 7822320299542938452008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 112158508515404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6936714443421567451156) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 9002947964452679057476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 112163273556044) (lf 4899282953) (lf 4899282953)) (node (lf 7583703081) (lf 819750798014988334) (lf 7583703081) (lf 7583703081)) (node (lf 44535523156041) (lf 1098994318964588586) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762365821102) (lf 8707691955289546227748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282159251) (lf 92369580916776) (lf 12282159251) (lf 12282159251)) (node (lf 16577405111) (lf 9371846809433940754486) (lf 16577405111) (lf 16577405111)) (node (lf 2023575) (lf 6125057697579801018376) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 7231970447087142141994) (lf 8523817079) (lf 8523817079))) (node (node (lf 31338833174565) (lf 112160790249548) (lf 31338833174565) (lf 31338833174565)) (node (lf 12282355871) (lf 1144026468424073292) (lf 12282355871) (lf 12282355871)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1153024870645727282) (lf 3187075) (lf 3187075))) (node (node (lf 33538124898341) (lf 92367299215400) (lf 33538124898341) (lf 33538124898341)) (node (lf 110514274869385) (lf 116556555026516) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 7674638249566820237332) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391829) (lf 1153051262549065832) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 9371765739143089799212) (lf 15906250925) (lf 15906250925)) (node (lf 13893214411) (lf 1044951121154342920) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930637) (lf 1153024868632461332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1417355) (lf 123158390063162) (lf 1417355) (lf 1417355)) (node (lf 32439284424723) (lf 7600959373956556062766) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008921229322191048) (lf 1062965522885083192) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 8781713118765142343716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269909) (lf 95668115800110) (lf 1269909) (lf 1269909)) (node (lf 105565532897448) (lf 1144014369366966326) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 7231889363602151653384) (lf 1827037) (lf 1827037)) (node (lf 8523849851) (lf 6789203556619568693296) (lf 8523849851) (lf 8523849851))) (node (node (lf 101716168335525) (lf 10604216440) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 139650862661752) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707655914397899292686) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8781695115361749106744) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 105564659974188) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 1099000914557960212) (lf 15906480331) (lf 15906480331)) (node (lf 1080994218402152620) (lf 6789167521225479897124) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394254614662) (lf 13087801468) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422855189) (lf 954858786836348974) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726246480931749908) (lf 1062965523690389572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419117745) (lf 7231970444888118886438) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1466531) (lf 918836589168787514) (lf 1466531) (lf 1466531)) (node (lf 102816351084699) (lf 1008922877246472250) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 8707664918298619166728) (lf 1810525) (lf 1810525)) (node (lf 14020088509751603462204) (lf 9002857881465015205936) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128105521225897) (lf 1008908582387138600) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747289221) (lf 1144024264971616328) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 7674728318260832927758) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 1153035866433257532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1144037462198173740) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 140752454975524) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090799) (lf 9002803831672416895012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 15033720956) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 9371783759039157452854) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 6493893499862860808200) (lf 1827033) (lf 1827033)) (node (lf 7852679253) (lf 8707655929791062081578) (lf 7852679253) (lf 7852679253))) (node (node (lf 100617059377319) (lf 139650862923902) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953510063) (lf 954873085050912840) (lf 12953510063) (lf 12953510063)) (node (lf 141302345441489) (lf 1153024867827154952) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114783983) (lf 1153051258790969392) (lf 17114783983) (lf 17114783983))) (node (node (lf 129205167038635) (lf 900812292772921384) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 1080987069696573518) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1153011674492731412) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 1153051260133146692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92368171745412) (lf 13087522936) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030849709) (lf 7600896323561772761134) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465225) (lf 1004406082808283184) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 7231970443788607258660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 188437) (lf 819749700785061932) (lf 188437) (lf 188437)) (node (lf 16577388723) (lf 918834387863830582) (lf 16577388723) (lf 16577388723)) (node (lf 8120901717) (lf 6789140484234552836104) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 8781496949281563050026) (lf 7986798647) (lf 7986798647))) (node (node (lf 26940786663433) (lf 1080977170870698062) (lf 26940786663433) (lf 26940786663433)) (node (lf 864793395251757214) (lf 113262583545934) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1892547) (lf 1153002877996924942) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1153049059901898802) (lf 3326211) (lf 3326211))) (node (node (lf 59926672416805) (lf 7527055302971760164908) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 1144046261780856944) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 6789203541226405904404) (lf 7449976939) (lf 7449976939)) (node (lf 3539285) (lf 1153052362329145452) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 15906349229) (lf 7822257251347178405932) (lf 15906349229) (lf 15906349229)) (node (lf 13893197963) (lf 1098953083654496264) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 1153049057888632852) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1679533) (lf 109964250579016) (lf 1679533) (lf 1679533)) (node (lf 837769598262853778) (lf 9371846805035894243374) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898653896) (lf 1004417078730031164) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363537) (lf 1153055656032239652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1810621) (lf 105565331374134) (lf 1810621) (lf 1810621)) (node (lf 12886417576) (lf 123158188736570) (lf 12886417576) (lf 12886417576)) (node (lf 1810587) (lf 1153014972222357512) (lf 1810587) (lf 1810587)) (node (lf 17114816755) (lf 1153019372953288752) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121824393) (lf 864785697729773608) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8781451897892126474254) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 1153051259327840312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 131403519221931) (lf 9371846803936382615596) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832771277) (lf 1004396186398179364) (lf 14832771277) (lf 14832771277)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999))) (node (node (lf 122889) (lf 123158994116684) (lf 122889) (lf 122889)) (node (lf 4094107669) (lf 123156980269102) (lf 4094107669) (lf 4094107669)) (node (lf 9003002018649834406084) (lf 1044957723055947856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464106941382832) (lf 8781496947082539794470) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 125905424130181) (lf 1080966175754420282) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094124077) (lf 1080987068354396218) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 7231952413996934955016) (lf 15101305045) (lf 15101305045)) (node (lf 1720444884832075870) (lf 8707746005082144538672) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8560118009301034123428) (lf 918839888374759464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670170696942895236) (lf 954875279242330188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1153035863346249742) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 1153049060572987452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 16040452239) (lf 1144008871808794668) (lf 16040452239) (lf 16040452239)) (node (lf 113813078204559) (lf 950357389318963242) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 7674647265562168016932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 837761900271321128) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 954868686333313078) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 8389566549) (lf 6789203553321033809962) (lf 8389566549) (lf 8389566549))) (node (node (lf 100617059360903) (lf 109961766961224) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341551) (lf 109964048695368) (lf 17114341551) (lf 17114341551)) (node (lf 1153045214564942032) (lf 1153029265873731592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358772929) (lf 8707691962986127622194) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8633913991695816810658) (lf 918826691014000680) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57730333745221) (lf 113258020143182) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404841) (lf 6789167512429386874900) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440973) (lf 8781695128555888640080) (lf 3440973) (lf 3440973)))) (node (node (node (lf 109962438189188) (lf 123158389915688) (lf 109962438189188) (lf 109962438189188)) (node (lf 106114751766697) (lf 837765196256067630) (lf 106114751766697) (lf 106114751766697)) (node (lf 7583965261) (lf 1044951123838697520) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 8781496945983028166692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 466965) (lf 927836091842150444) (lf 466965) (lf 466965)) (node (lf 9076626847213796245654) (lf 1008922876978036790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991321) (lf 8560027915313891016712) (lf 991321) (lf 991321)) (node (lf 17114783927) (lf 8560172049193664806954) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241161) (lf 123159530684500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019870683611294) (lf 1080980471687282772) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1925283) (lf 7674584203072756809742) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 7231970454783723536440) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865974057410596) (lf 8855220876281263800364) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128107668971721) (lf 131949717815408) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 9002812830075578630164) (lf 16846266603) (lf 16846266603)) (lf 3473751))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 7379517379178834346028) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 1004392885984198664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 9002839851673342902292) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269899) (lf 123158389964846) (lf 1269899) (lf 1269899)) (node (lf 1080961229026328744) (lf 954868685796442158) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085573321) (lf 1098994319367241776) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 1153029267752779812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302683) (lf 94568604205100) (lf 1302683) (lf 1302683)) (node (lf 66524279136297) (lf 123157517140022) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (node (lf 13872496543863466164312) (lf 1153035865225297962) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999397) (lf 131956429013104) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953526449) (lf 15033958520) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 6494019603950962294798) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 9002857885863061717048) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060971) (lf 9371783753541599313964) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249052440094493458500) (lf 140751649488910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057873069) (lf 6494001601647080685604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 15033958563) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094107699) (lf 9371864819434403758126) (lf 4094107699) (lf 4094107699)) (node (lf 1728659) (lf 1062952873400983612) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 6936768496512700645414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 123157517418550) (lf 303139) (lf 303139)) (node (lf 12685107371) (lf 8855337977568157040698) (lf 12685107371) (lf 12685107371)) (node (lf 1728715) (lf 7674638242969750470664) (lf 1728715) (lf 1728715)) (node (lf 1144052310303654074) (lf 9002839867066505691184) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716705222821) (lf 7379481348182792060968) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 9371900862525073948744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7231970431693979353102) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 8781532987974186729532) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 16040468655) (lf 927836089560449068) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 1004406082002976804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834702) (lf 6789194542823244169252) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5436219407) (lf 123159128334414) (lf 5436219407) (lf 5436219407)) (node (lf 4093943829) (lf 95665834098734) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 140753059438696) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 1153055656166457382) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026915284114751620) (lf 112163072229452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685107373) (lf 1080966173472718906) (lf 12685107373) (lf 12685107373)) (node (lf 1810637) (lf 1153022668803866632) (lf 1810637) (lf 1810637)) (node (lf 17249067259) (lf 9002947953457562779696) (lf 17249067259) (lf 17249067259))) (node (node (lf 1400875) (lf 1144019869743693864) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 1080976068808933452) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 6493992585651732906004) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 1153052359107919932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73733) (lf 12886237342) (lf 73733) (lf 73733)) (node (lf 7583703087) (lf 7822239238048180518958) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 950373881993625642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 6936804524210208047140) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558232961156) (lf 954855490583167016) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669491) (lf 1144019870683217974) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 7674512142180183867400) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 8707691958588081111082) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8486322024707295297670) (lf 123158993813580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12550791327) (lf 1080976073640771660) (lf 12550791327) (lf 12550791327)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 8707709977384637136946) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26941055131685) (lf 123156577583144) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 1080980466855444564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461640) (lf 6567833605142233874452) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457359) (lf 1153055658985029712) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 1008906383632285740) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443753096) (lf 846751502306869256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 8707709960891962720276) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 105565599850554) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 105564794224686) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1071972721737187378) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 1153035864822644772) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579283) (lf 954858789118050350) (lf 10671579283) (lf 10671579283)) (node (lf 991289) (lf 9372026953419035902006) (lf 991289) (lf 991289)) (node (lf 680011) (lf 1153012773199069192) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 9003074050948594499626) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727649128457) (lf 131951999516784) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 131954281250928) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 6567833601843698991118) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 9002947957855609290808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 954868685662224428) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1004399483859370004) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 1153012775078117412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198697607) (lf 12886237304) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094058533) (lf 9371873826633658515502) (lf 4094058533) (lf 4094058533)) (node (lf 102762089264516544363790356) (lf 140751649865788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 6936804525309719674918) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1351843) (lf 1144014371514466358) (lf 1351843) (lf 1351843)) (node (lf 16845856947) (lf 918836586887086138) (lf 16845856947) (lf 16845856947)) (node (lf 1663131) (lf 1153018270757289992) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 8560136023695180660784) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521160357) (lf 783718702192640040) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 9372026963314640552008) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8781496933888400261134) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 8707800054874742849596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 954857687056285740) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 1062972118612672548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332299202606) (lf 8560081973902582349860) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 663601) (lf 123159530987604) (lf 663601) (lf 663601)) (node (lf 11363716799950966112276) (lf 1008908583326662710) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 974871) (lf 140753327874156) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 7231916403891613597738) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811120685952419553314) (lf 131954281529456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953542831) (lf 1144016568390221882) (lf 12953542831) (lf 12953542831)) (node (lf 1827023) (lf 8707709954294892953608) (lf 1827023) (lf 1827023)) (node (lf 140204578889967) (lf 1153049059767681072) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 90068884532267569981440010) (lf 1008916278968647720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 1144026463994839116) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7674584206371291693076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375433) (lf 1153035866970128452) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4899282953) (lf 116561320067156) (lf 4899282953) (lf 4899282953)) (node (lf 11216124826914795126824) (lf 9371765740242601426990) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843434573) (lf 1099000916034355242) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 8781478931584518651940) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 92369580949544) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002143725928598) (lf 6272631650169745866760) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 7674692304856976687146) (lf 8121147447) (lf 8121147447))) (node (node (lf 22542605918217) (lf 1144026466142371916) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114259631) (lf 954876383585796174) (lf 17114259631) (lf 17114259631)) (node (lf 1876131) (lf 1153051256106614792) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 59926403964965) (lf 1144006672785539112) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 1144030862041350228) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110232232) (lf 8707655917696434176020) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424597) (lf 9003083092232709718120) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 7379535393577343860780) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 1044957718224109576) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1153029266679037972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1679499) (lf 107214866939962) (lf 1679499) (lf 1679499)) (node (lf 63225878470707) (lf 7822320302841473335342) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823360118984) (lf 1099000916973879352) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 9003074047650059616292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1548443) (lf 95668115832878) (lf 1548443) (lf 1548443)) (node (lf 12886417590) (lf 900825491073204282) (lf 12886417590) (lf 12886417590)) (node (lf 1810643) (lf 7674611221371986198536) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 6936777509209513541680) (lf 8389615675) (lf 8389615675))) (node (node (lf 92919941079177) (lf 139648580960376) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 139650862661756) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8781442890692871716878) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 1153049060304551992) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 97318524510375) (lf 105564660006956) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 140751649538068) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218401956012) (lf 6936741473815424745508) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 927837190347636870) (lf 139650862964862) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852154917) (lf 9371900848231422787630) (lf 7852154917) (lf 7852154917)) (node (lf 119311307415701) (lf 140751649931332) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 7674692302657953431590) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3020234789) (lf 927843788423544890) (lf 3020234789) (lf 3020234789)) (node (lf 138001260109995) (lf 954865383637680186) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 9002812823478508863496) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1153024870511509552) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289417) (lf 837761897721184296) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 1008919579919499340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 8560226076996030562318) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 8707908141265799938108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 11745419407) (lf 1080958476622889004) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 950352991003951142) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1153018272636338212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 15033983100) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 900825490804768822) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777863) (lf 6567680476157833232392) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 8781442906086034505770) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96218610196615) (lf 927851485004939336) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953510047) (lf 123158725656648) (lf 12953510047) (lf 12953510047)) (node (lf 9445746397716005191888) (lf 7674728314962298044424) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099734106334) (lf 1153052358302613552) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102816082649227) (lf 9371846801737359360040) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259986953) (lf 123159127752782) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 9002758786880050085908) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490121) (lf 1153052359644790852) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109960357789828) (lf 13087522940) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783081) (lf 7822257252446690033710) (lf 106114751783081) (lf 106114751783081)) (node (lf 7583965263) (lf 950367285326413872) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 7674692301558441803812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825393685) (lf 105564660285484) (lf 3825393685) (lf 3825393685)) (node (lf 135801968418983) (lf 9371864823832450269238) (lf 135801968418983) (lf 135801968418983)) (node (lf 729173) (lf 6936714436824497684488) (lf 729173) (lf 729173)) (node (lf 17114783987) (lf 9002857878166480322602) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128487) (lf 113260301844558) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019870952112302) (lf 113262583578702) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1892515) (lf 6272631653468280750094) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8781713126461723738162) (lf 3350935) (lf 3350935))) (node (node (lf 59927477755949) (lf 7600842279266732589100) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035269) (lf 15033401464) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 6936777493816350752788) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 1153055660864077932) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1008908582655574060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634004080183119200394) (lf 140751649439752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 9003074038853966594068) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112161729888388) (lf 112163072270412) (lf 112161729888388) (lf 112161729888388)) (node (lf 1089973376620322978) (lf 7822338317239982850094) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 1044951124644003900) (lf 696403) (lf 696403)) (node (lf 141303419363505) (lf 6494019617145101828134) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120958896783508) (lf 900819991636017206) (lf 120958896783508) (lf 120958896783508)) (node (lf 1531963) (lf 1080969476168351802) (lf 1531963) (lf 1531963)) (node (lf 1827027) (lf 6567833598545164107784) (lf 1827027) (lf 1827027)) (node (lf 17114816747) (lf 6936804530807277813808) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289447) (lf 774711502937882664) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 918844283200045128) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1153019370671587342) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 1153055657374416952) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1008918478260371500) (lf 11879702695) (lf 11879702695)) (node (lf 15906513101) (lf 950356289404665892) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574799) (lf 8781415881189735350308) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288457225) (lf 1080976073842098252) (lf 3288457225) (lf 3288457225)) (node (lf 7852236857) (lf 1144037462332391470) (lf 7852236857) (lf 7852236857)) (node (lf 8117540287063797563540) (lf 1062965524495695952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818463007429755056) (lf 1153024869840420902) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 774711505958748292) (lf 102265185566778) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8389107771) (lf 123157785542714) (lf 8389107771) (lf 8389107771)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884563640414) (lf 1153029268558086192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8560081976655523119240) (lf 123158188589096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 9371900864724097204300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1153049057485979662) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 8781713131959281877052) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 1144008871808827436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717199) (lf 950360687853895722) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 8707664933691781955620) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704425491) (lf 105564391850024) (lf 5704425491) (lf 5704425491)) (node (lf 11437512781245968597014) (lf 123158188703798) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023635) (lf 8559928836122088685576) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 6936777505910978658346) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715398561535624495238) (lf 109961766993992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114341535) (lf 1144024269400817736) (lf 17114341535) (lf 17114341535)) (node (lf 1153045214564909264) (lf 8560226073697495678984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303419248833) (lf 8781478939281100046386) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8633859947400709554314) (lf 1008919577503580200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1144027563506466894) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 6936741465019331723284) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457357) (lf 1153049061915164752) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2885804043) (lf 918841537910636588) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833321) (lf 837765196524503086) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965257) (lf 1044957720908464176) (lf 7583965257) (lf 7583965257)) (node (lf 62129856716849) (lf 9002857874867945439268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825377289) (lf 954857689606422572) (lf 3825377289) (lf 3825377289)) (node (lf 1515577) (lf 954863184614424630) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 8707746001783609655338) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061861) (lf 1080980469405581396) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144016572148727966) (lf 116561118429268) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1990851) (lf 8707601871202370748430) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7674692312553558081592) (lf 3457297) (lf 3457297))) (node (node (lf 97318390292645) (lf 783720901215895596) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 1144046255204139120) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 1153019371074240532) (lf 15906726091) (lf 15906726091)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p31299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359419582bf1a951db609582191a2d0a460978290843308148474005825e001410c829183ca423210cc005025e0a442d38141028a086401f8d4b19ce0b2c1588d65210634ca148c005025e04f400282911aca423c1028d171ac2163c8338d27025e15ac2d08d5f0d06085c6a582b305961ca46998ce7202e3ff440d90990eda1e7c84a476f825e010c2d68144852304bc2d5813d80760512002c13d1a66001469f82a721360a62002d059040a41646b181af1abe065468585b30f5604f469981691a2e425c84a82910f421dbc3cc8151000a41dc6b08587200941de10d9059807604f4699812f028e16ac6b282b30572352c3cdc11919cd1dce3b9879aa00b09bc2fb87a5101f15943bb880e9ac7419c693812f03ca358c82c8d169ac707948338d27025e022401d81470ad2169c0f08d6103ee0c9c6a54299825e0aac1568ce7053235923d5c13d1a66419c09787ab208a065469f82a705560ab46a58ce71aca00fc2d58217028d1eae11090671a4e04bc3d58d3f032a342c11582291ac63374303808d101b08140ef47ab825e0a9c15582ad1a96339c6b28203053300fc2d5814684df17dc0e5413d827a339c097803f04de051c2b58ffd0b56359406b82a320ee0c946a5426f827a339c0b490671a4e04bc0f290931a2e0a6469f8195035e425c68590451abe0b4c84a85b31ffa1e7c3d087a30ae615e436086c90eda1dbc3b98d650f561e64406858902a202ec0028cdd0aca17e46b1825d04de19cc334874d1acd0a6684e813d19ce04bc14c8ffd0d92359415f909e8533427409d8299200a08646a582bf0dc23592851c633214317f42ff8532a00b424c68b9067213242543d0876f0f321e7c3b687c50f560b4c84e813d19ce401484fc3471a9540166b0813b03ca05a48338d27057e359413786730d0640146af85bb0332342c8078bb9029a053c1e784a9097600040028561074a355a84ac1e521294276849813d19ce035c097906b053a359416990971a7e0afc84dc2171a9542661799044a12f345c0f2816920ce425a849c13d19ce035c09782031a960cb4845d06b053a359483bc2bf05c234fa09ec13d1a2e41d4101813b213141d609790850ad215ac2d58d650596352c19582a30036078209ed0671a4e04bc845813d20b307ac6b0803b20ed04f683a82d32116424c6b282c51a7e06bc6af81c720ce06548228d27025e42142b5813d20b20a84210801b013d424e09785ab0d92051c00682a0a117071c0b490671a4e079409d90931a7e06540d78d0b208a357c2d9909b1ac217dc2c3868303961e7c3b688111036175c80b86d92115426e10c90999a960b2c8455075838e05a4833907503ca424c69f9097832a06bc68590451abe16cc0a787990ede1e8484ac1cb0bee086c6b0509382760b14845cd6521071b243705075a0ea34fc162908aa0eb071c0b490671a4e04bc0ca81af1a1641146af85b3029e1e643b787a10076051c2d38d610bee07ac0e55067825e083c8338d3f20ea339c1629082a12321243d05073832604bc11b90910286159c2b49072a123002400581630ae2077a847c12f211b00ec09f50839aca16ac841508b9aca42262d59084a10f04bc0a35085825e420e01d8146a1030914144507f872e010c2d683baa0fb0e5c02185ad077941ee09785a1028141e6423879ea0ef169c0a35075807e083c8338d3f025e051c2d58d65057e04646a5507382c6004c0ef50718a0241be2a284c0a0db20dc3e4506b8d920a8a833c03b20cd41a611c81daa0cf069c832c12f027d418e09780430b5a050a830c81f0f2320dc3c8505f8c16024c0f0505d8b561b24151800d028d416e30381dea0b316142d38d610bee1a0c0e590578c3e1e7c423881aa0ab0a7414f800d0ad6051a829c53d09fe156231dc21d0c6f18dc2b4863a817704ac024822f02a102e605c801301752ee636486e4974733ec6a582c719cd2e665dc8b99173a11c45d14b9988fa11dc5cc5051826a042408682a2977311fc23d847517713fe67fc8ff2a09f011c2d981509ff33fdc33a8ff8a09b1354269810b2097024c29947d58b3a1b7a3bdc08d0c02078a3bcc0e113f117c62f888e112ba17444ad44cd9082210c3bc877b0faa1e241f384cd02054126420904790661f52822cd0b1a4e088c68b45f18be223b42e788ea8be3174c2ea898e8bdf17c42b385eea0871ad414550418a9a128427f84eea07f05dc0b58cfca07b1534241841508c540ee0838124a04b153c8125039865a0a942bc81e2a06f18240ef47238672103e39287230b05102620784d7081140d61cb84bb0b520efa302c12f0b5a051a301c6050c0614ca819c6c50dc140c6084810b004940be42787eca05b104c213502b883a11a2814c12f026207023a1c55109de1d0c29947518aa213bc3a885328fd31dec3f450278a9e0f0c20a848108c540961e18466a0470f0c2a6848708c540862a6848d0a7e155a80fc415088d40766828d2102f634a2337c60703c519b633785710cd9406e37e837aa033076c0ef810d0c12182c29950178bee187280ac5b10bf2192a809c13b0bc606f2808c25b02cd403e2ce85e6a01b0a3c16e500b89fa4026184870a8a0f19ec33b8fb6898b127c26285070961401e1808ae2a00b358c6b086791a4d400e043808b0a6540062be85691fff00fc0a34ffd81ae0a827fdc1270271) (ReplayFast.packedGroup 6 0x399a643c3f309dd21362558c868f93153442647978f2e1f2289dc8550fc3201c3f048578fe621523e8c3c1205a0f943e887da8fdb052c75f47838fda133c42787830205213629f848d0ab11ce637687150a96127c27a86d70e0e20e441d8859109e215c3f6884d0e7212b4395863f073a183c30a8a2d1456105489cc53f0906111a89bc83b0e0d1f4e41f87d2a26b1c3c899c83910b2152c42b873aa1d71c6c8755131894e13ba897c307225b1bbc38744af893e12ba895c54d0ab544a61e083e6905f1a3c41e883f105d449e0c88d028f0f411c3c3511f8e1e18fc88f88408fe7201c3f947e390b21f8a892c54b0dda4492877c13321dd4496320868d0e7e448e876882aa1a7128486951218baa13e403683c108ea0f9a88fc68d106320cc418501d9d52064480e511d82960b7a88dc489204944663859115a22a21324cec99d0e15445e2e783e6a20b14e48825115909e20ea882c7150dda127c27a86d72209444e38b86d922230cfc39750fda1fa1c1a887c49f0dae12c24cdc45b0171236e4cd88daa20b12c43f687f3109e201c41d885b10aa1c1c39c86750e552676817883a9337266c1ab899ca0e31b6c38547bd894241c23dbc2dd06461edc42787bc9337266c46d49a3893e0e7c25649a18e2a43aa4cfc031013d1ed642c87b4933726744cd835f1345266e4cf899b0dde2684805883910b2215c88249a193421b644cf510da1da20e23fbc8590fee134237dc6f70df6160a837c4a120dd442e2a684930a06155a884c0dd023d441e42f87e790661f9a806c6ef06064032882c54b133e1bbc39d87151341440e27c85cf0e1d43ce2a590f2a203129429950ff8b8217aa87ec4cb07cd130625084c0a1f70b2473250f985ba1ee641f87b88f0b20fc3c250f78e3e1c742c146d1894a1c7436850f58b3618d225ec4a1097901f61e384ee80f701ec004807ca1e7190439e50f186020b723ddc7c30f75436e86d87eca1df18040ef50ed90b2215a875c54b0de61cea874c3c30819439e427884c8fdf1fbc397883f10a1439614782cea1c70fa4870c7ed0fa3213c3e850df907e1fba86ec84d21b7213c42d50d98fda213c3c150d78e2a1cba829c54d20a504e60178138a1ab14042a284bea1a7150c1d484bea0b70224127905a8b8f17242e384eea1a315f42b8805302c5433e4218789900e1e2282cc5a920b143362cd85e8a19716742f4508d8266022484650c983ca18d285fc5e9211715cc3704d338af21b823cfc79f0f371e6c6a5479f8f3e34cc00282af19f51e6e3cf8d33000a33ec15a879aa0ef180404490769acb17046b25069812214ca5d1c08920d11e7e5d1879e9a7f04d48454ba3974634fc0028cfb064a42fa863c56b0bd143168288532a18715e431a4d6580b2059a673c6a70b3617040cf85e88f3f2e8c69f800519f60b041618ce70f3e3592860c74b0e011e7e09a879ea17f0aec6a550bd8bf208cc03f81cca17709042e0819f028142e602b84eea16f035c14ec135053942d603f822f0399130629e84c0a12f023485a4d5f8112027a5d1c2e1174620146b2800519f6357c84b4805826a1b2415047cb900a1f2a85ac23b03bd357e09a800519f60b246af82a0a167166c31950b18eda1e32857c56b0af218e2849c435088a14ca5d1c00501ae424c5d150ad878a1032849c325212542ae2d186e0a1531674370509385c2424a853c4330a6542962fb8620a13f16f42c1509d870e091414550858cea421284dc3c7004942661ca84ab0749425e6a582cd0f35425609a85710af2059c00a82a4a12704d40028cfb053e0a7436480d71aca0b34673508d84120782845c0130036059c2b982a4a10b17d430e50778416078283ac59d2105419e33985e8a0bb1404277505989761ba281ac0412069415604280b2902b20dc40a50458bf618d280bc5a1210940163d1877301753ffe2bc86689ac7093402c81df0ae2059a6afc6c91ac9342e2d38634901b181c097808d04aa2032091c1230165208633e85d68f4318242994797906e207a3c5c1e521090efe1cb8443077d16561ca859509560e9a3bec12f1ffd0a663be878a828b04bc2d081448527169c10cc12f0289051e1cb83be827f04bc01d8217027d050602c8162827b16ac096c12f028100160a3812f027a0a4c0a3812d000a04bc2d582191aca345c10b8d4b06420afc69987a11a7d0a4e8478147825a001418f812f0f2e051c69f82991a660a4c6b282c51ac50a4e097905c828f1e5c844812d000a04bc6b281471a6620843d08d4a828f06bc6af8589032a342c2d9879702d204b40029067025e0a4c14782b919ce00fc0a385a70b5a35846ab8395200a345c82285f7029e15943cc884910154016800812d000a0c7c097808903c120863cb812d000a0c7c41087aa9ac7339c01f80d7028e15ac15148218f2e04b4002831f06260d2a3d5c12f20a91e8618f82e1053e0a7436480d71aca0b2c673479f81ae41aa3cbc79f1a661e5c84d479f840a345c09680050642426a3bbc77710411e5e0968005063e04bc3cb80d719ce0b2c15e8d651a7e1b24170829e8f2f04b4002831f025e422a3b6c8470f2d04b60978129025604b46858d171a661db40ca8d3f0f3e080c6a582bd057e339c6b280d7065a41aa3cfc1291a161db40ca8d3f025a34cc0958d17025e41d4673803f01ae051c2b585ab0546)) (q (ReplayFast.packedGroup 6 0x1a32031c08d1051001e4078063000d475e30a842a9a17180468551d58112077a8e9c65f23a3121423251cf80a644fa8e6c037028d472e1cd8532945f1b6451751c987a21c328e3c65b08c1471626b8460a3871b7488851c1a1ee1d5a8dfc6ed0e1546f613b85e382aa06f22efc5df0bc6160a8ddc1570375444638b9110a373090c33551b783023ca28dac7cd0f29198633186610b0546ce2d283ba822304440538124a363150489551af90a21caa8d6c4ad22be10b28d5c537205a457c25648618fc221828d4c6f3234f1fec42e51a58b3a422c80751a38d8e1b828d0c3c308c1463e30a918f08491ff620987fca33f00f41dc519b807a16a41de51958782358a052c0a5015600923e1c0590f8545862a39031023d407e242901ea1c7114c05f868c947316b40a34a378a2e047a51ac511085528ce02981bc94630e7436984bc945f0c3c3854a29894214cc25f803d086645fa502c39f0a6e438c25748f7933a12c239cca371462150439c846b232a414c2ae8559146628bc3ac84f10a7228d451c86d711ed1ce651885410e7213c427b84fb0ab228bc514849314091ce65188541146e1ce48a38a29146a458451784ff22561b643ac8a390e2a1bb41879197a2661c2a8b0c06b146228d429c86d7232e15743ac8a3911ef1c54376873b10b621748178809096203f438547399462150451b8a330e7228bc27f912b140a28a40358a350ec6173c36c88f71082411c1f4839d097e037418784cc945b03a41808102945700f41dd4a059462150427f912b20a628cc51b87c9090e28ac516853b0c2a104c51a87630db2458447b4739946628c451b8539233628a451a86d70b9e1ce45028a38a33b215c395519b9462150451b8503225628d43b186d7140b23dc41d902f207d23de47b900b06e228128b1d16310bd4656235847f146246545145199810a027a8cbc491091628ac516839f0782413c25651958a82140c2ac519381e240ea8c8c42b231f1444395503f8a72038481f518d806e01da8c5c04f00ed460638a86ed230101f602b807ca31310fc04f51878e2a1d028c2c4cf0e15460e38a91818c7e1d028bfd003013d1346268904707cd211e27f8846a2fb106c3298460a2f717d42c385d922f3187c8bbc80b1025458e3f384508ff31bb438a87fb0ff22174428884322c545d638a91738dda1d028b8c03300ed45be018809f002601da8b6c71b22d71bb439d512d861244b2227c3c1089d45a62eb87ff102543f62e790fca2cf168c31a5165882e14ca076c0f301d9458e3a087070e5618f42e6860f0d71458641d87db0855457e3ef87f0a2bb1ed4806483588a6441c39e47e98fd220d288bc3c1222d456e0758024a2b31bb48abc7150e75455630a868aa2a7136c81d51518b520eea374c41508c11b8e374856b0dc544f62a08558a23b1bbc27b849f0dae14e4805883910761fdc81783d309594386209844ea16b16347fd508581d6036a827d0e107c940fe36e84b0a073167c1dd5011a0221c1a80cc6d72015404626583e29ac7104c2264ba380820eea42cc6410e7d213e0198037097d212602a84ee908f14f42ab40ed81da0092266c4fb099920fe0999018907b1bcc88e46058076181241bc135207120ce165913c8273166409c48298266358a411c587210920761008ba2903304a485a480782ea40fa137c17d209d04ae095826e829b04a40a647c3826240420a8c12902a1053e094814e839b04ac0e641cb8256072a0e7c12b039d0e8e1ca83a2874b0e541d243a7872a0e9a259c49f0965113e2a4844e8963127c25844ad893e12b225ac49f09691cee2a5873a8e7b152c39e47418a961d02229c54908a511362a4844c88a3152422847b38f861eca3fcc8070ff11f5e40387d68ee320dc3b847ff90921ffa3e3c8490f8d1e3e424878e9017212440e47df90661f7a3d4c8330f511dfe419877e8ff720fc3fd4809907e20f23edc84f0fb51ebe42787ae8f4f213c3d347fd90b21ff23e0c7c11051200e3e088188f9b1f043e64565908e1592400c8471045159640485648fff202c2b245139006144a3fec8010a2513463fe84d08ff71fec26847f98ffe13423bac7f909a1001e3ba80068ee31dc4003514f8b66054e0948152a29b0cb40ee857903b6452e00d82a28e7f152c39f500b8dde402a86ac4a121a9165601685949acb04c46b250bd825642f284bc133212d05060988140a0b704cc82d503b8aa640ea3bdc1330ef541ae09a906aa06f04cc81b502b8a9e40aa337c1330cdd0ede1cb83b6877b0e5c1de40db894e036a0a1c12f02850596098816482cf04c40b341db8266076a2aec54d0ab915662a685588aaf15342ab41638262058a0b0c13102c1057e098815e8987128426144bf894212fa20fc39b083d0ee61cb83b887770e5c1dd44638a9e118a2afc54d0abd0f361cc83cc83c704cc0f141dd826607720f0c13303c1077e09981de88cb153c23244618a9e1182233c54f08cd11a62a784688eaf15443ab4cfb800a33ea151c13505450a9609a82a4854304d4150429f826a0a7a7fec1351ff904962a981248f93140c3e446d18dee1b4283bc13320ed42ee09890baa0bf04cc82f507383fe41ca810c503204145262a0855b8a9a140c2ad51478a82153428184930ab1451603d85ef1a51450e1cf83e4a2830054073513f806201d289ec2c5059a) (ReplayFast.packedGroup 6 0x7bc7224e339dc23b240fa8e32a47348e491d8e63058a372291dc2c3058237f291ccf611bea0b3472c4f759ec63dec3828f74a46f169c09647c38b8a1f0a91ac53d09fe44aa919c5bd0e0147862f291e0a46315bc2c086e0a45f15b42bf86e0a45b02b40538024a45700fc02184bea453151425e52278a024782912c54515a9488e2ee86590d794886167920f89fe14f4907521d8a76487290fc5110899487638a861509fe14f4829846b0826460442d87db21ce1094518872a90c3104c31f842b10c21d0290dc6c92155486637085a9097d485e2f2840ca4271c54908c70b221a1d02902c5c702cd47ee24d90d30931107620e8024a1a7140486951ef8a0210328f6c039007a12fa8d6c0c91e6d403613181c91d99375e01d920496731c5c3974b35810a02da57ec5d90f67200c3ca46e5820e151c08f45358af21b92259d0eb0f764032168c6ef166d0b3e167831305a20bfc582898917c613dc0708bf70dba40fc3fa87b306a22ce2168c2cf09660c4c27e82d11bae1b8c1a88be50db2041c57e86ef166a14d419f83811f91375e16782d112f9247e8da83a285a30c4c16782d1124e038416782d105fe247a168c0e10db60b3c259831305fe375c3718b0706a22b3c19f87171c260e341a48df105a2283a6ebcdd70dde038416784fd05fe0d445a085392425375e07086db059e12cc189831f051e1b8c6fe829f053a15cc2bc801500360e041c3835b1c2637c40b381e3067e375c6f182231579421608790849dbf3b7c0f38f16a2bb1c2c88a87348a6b0bfc1c7811f0a6a2cdc5f2515b820e047a87cc45b093111462098450983b0f4425648f581de456a431c53f23d913462a483c109a11eb638b86150e61157e28184930abd0b3e18984b311ea218c87c8c1d0a822b5417f86db051e038407486e3059e45743d64c1d983a150456a82ff12821bbc07091f2a1f3218c47a84b3183a150456a831312720a3c37189830db20cfc1c0811f1ed6042414e4863896630744c08313096630742a08ad505fe1b8c27b886321f21b744ca50f981c2388a431c75d10c50b3e6fe82cf053a0cec492c109023d23d618988f509663074495486390c643e247ac3130966307447a8924a2e314ec59b4c1d8a82041c1c0811e91eb12cc2a088f515ab04341a2811e95a314dc1cf91ac91eb12cc18986e30db60bfc496891b0e2e0cfc0708e13071a0d2447a8df0896712cc9088ad123f60c4c27e8ad515fa24b448d853923de40fa56acad12422037417f897d123f48544c544b395a2485c36c84b30eba150489584f10ab648443719141062647ec85b80dd05fe45c456a891b123e249438b833f00d6354c1c683491a5a23d616888f495ab1b6417f86ef15aa24cc49c80e907a601ac60e4ad5851e2b5490c51efa1be47ba90cc33f051e3dac1c68f1aa42f12cc3ae85410ab6484456886e322820c4c8fd90b722e224b44a0895f13060a3c03586db1a6d485637791f2a42747cc59b8b3495a312cc1898ad106be24aa568d1fb15a2484449f4ad1851e2b428f1c61b0e612b4656886e3062647ec85b921113020cfc36e91e2a4230d7c25947b18f624392568c4b306be2652259d1fb062612cc5684b39a1ca2cfa56ac0c91a6d12ce371831323f642dc06e82ff15aa2ce42598b4f8dde1bb458a44b38db613d447b870b0a1620ec81784b3073a2d3a56ad1fb062613f417f80dd15aa47de37691f6a41f0e248954b378db22cda899c7150db244ca906c1e703ea07cc77951c983da07bc7985141801245023c0c03f098b16ac84343d78016006c07343d3893e0f4c3f587f5205e1fdc14c883b02060f5c38643d3893e131425983d302061e0414c87f7108a47221e9c3d307be1fdc41c870ca41714dc25843ef87fa0fbc27745bf8b7e16f4277520988f22812903c5370856457c25850fb83da07cc76d4aff95fe481c87d8f6ca40f0acc15b8e8095ff3a7457f8fc8a40b169c10d9086a3ff03a480651fb8072039c00a801b06a20e241c3834f23fe265437180b323f6480636e8980a3ff0e2401c80e700360d3c371838706a20054059920123fd480e37691f2a4031b648fd51ff8072039c00a801b016647ec8fec6db130547ee7ac80c31b8547e636d853711ed12be1cf84ae90af215c86b51f78db2465e38a91968e671bb43778b0885a30d0c36c84f50a7212c43fa90df0f66214416881f50e6547d686f88510e6544461cf91aa9edf122c2ae4c91841643ba57fc2af1ef52b4617f90f915fe13dc431caff0a721b7481f87eb21be43b44289111169a268456847bb8f76218a5a7c49f09ea47d458a8b4f0dde03a4805828f11ee20e44218c911ede14dc3fb878917f62f4451687c907a62ed28fac4f50dda465a8f9c4f50dae14e447b51338dda44cc80551f18072039a59dd0e521d643b43d64ad595aa2c0c59d86d9201643943d9884495ab13d436b853911ee12c437790df15aa47be42891128f631fcc3d851ed892215728f5c06b0205439619f90e4a3d3402c8f3d10d21d543e65888c0321f22d2a59bd11922252bfe59b8aff17de43e687580e9051e1bcc87c51e59ae603247ac4b3996022fc45f68b3901d21bbc875828f21f343e442e51e387023daa8f0c3c30912103286ac3af01ca43528efc46709ae155a8e6d1cd080947763bb861ea3b71b5c38551d9801601da414c2670c82))) (q (q (ReplayFast.packedGroup 6 0x4d2670480fb1a8d4d1e1e3840ca68b18040ee51e18a0247829a1c30f166d4d062d39086a67f186c1a1872ca67b1e14081533b8b560862988c5450f7a4c4299cc5a30dbd4cde77c8edb03e6390a99ac3cb08d14cce2a28532a663397c74051f9861e47e2997c54524334864837532d815e0092995c21f013d28ce51981c4a65301ac575520b81c21b6c90551e38e2e478a993c6270b0528ce5198076a6034c0478451e38682478a992c61b08554bbe24492eea64703a425953218dda2c3a804c6ef20114c7e0ce931d80a601e298dc5ab0dc14c66232846907861272969d2d310954c5e29d9112a62b01ac4e85313a1ce1f6c29d861b23214c4683f84c288a311f432184510fd24552228c64308a143a6004800b016520be281848721d11c3e417870e946b20ac41690ed0fb61cec2858a34a61f038c0728024a61b1b6430a872ca617445439553098bba178487b51f1a3e2047a983ce5123923b52982c6ef0dda2b9a981c6d90db62e02664cc81198219f46644d7f9b5a35fc0f68d8ca6033b9c3828f0ea5ff07842b49086a5fb0e6425184ee9c83390497e81f503ce3c3a97ecf5303de3b6297dc5690ae217b297ccf2b1e6a12ac6f552f7881a101c2cf8146a5eb013c979c03100f13dce7838f7306423ed2838c4f520e14bc6895855909261d8a88fc4510fd21a32384c6ed223d131e38484c70e21281623c85cf14094bbe32f91a0a5db1bb431f92eb8e7e4ba68838450a33b13d48ce52e783ae074404f45358ad214d2972c503090e1562971c6150c36240a8fcc4fd01c247e2970c4d70ab112be29b84aea4271bb490947ad8a761eb2904c4f3241128162798a04a5bf13f496f5261830e4982931c6f310b149560758124a4870b1493151c983ce4722896c4fd2259318e2d48c62a39f06748e751e78b76490a88cc05d24a9397e01a8e5ea07f13dc81f4139824e04e240ec133103944162a59104a1af13fc8f3441d88ce11941e5841ca0bb128482e499d8dae267425643ed8dda446486b43cd80aa0fb41e652df8dde0c2438652cd822604927f5c3970afe15b42a292cc917f3c147a181e91f5d220644088bf057e0b2473648bf9f063f041618e7a91033e6c74b82bb1f811fbe36e87ef096121fe43f86150c36220243fc8bf0c2e21fa45dc5e711763faa96ec57f0ada1b9a96dc85b25b3439c39552d78c2a21862378860a2730e5c1cd9138a5ab1c1c41c92d3a1da4562968c4ff0a7a12f2967c3970afe15b427f853d259b1b8425e52cb8e4e14ca8cec6d723393f767ed8f410cf23f72957d2391c0e0aa46e94d058352050a45dc8bb11a1201e68292af100e38b40c08d0ca5930cc429952c788f62b42962d2c31dce07d476552c383ce07bc79152c1a422087a95fc2cf05060e4a95ec28107254aee0838532a55f34146948e4f02de3aa27afc1ab20f539be2a284be9cc339847af8e6f055e3e127afc2a9054e39f2730ce611ebe0aec7b4525991420e7c452519d8a724674258515588fa45528f3c53d097d318e25d83bc8e6b09ac631472d8e5a142c39a4c638c2e1a2a62dc08d0c0e4962623c4fd23ce44b261ecc5b188e318c0f98c3c988f07a46234c5b98ea31040f68c5a99230224648834f20ed320e0048013013d313e9578c4f03e607e46414c4f988207dc62743bf807a16941df52b998aa32cc0f98c8ca56f196432a8582a47f153c2a6923ea56b028c4bc52b3999e32cc0fc8c54981b0224648426f825209ba603cc0718194ac609981e10af60092623c1e7188d4abe6548c7503ea311a956c08903b54aae2e08160a55316840d8803502854a7e0d2929e989706dc359828c982f15442a686b50ecd301e6038c170302312a603c183180d4a9e2e086a321994a962008078981b3104606818918fd4a8e029804f04bd4a864a5839f12894a7e2e0929d80a6059294dc5f70399301e0c78c06a53318fc55652978b8a058294ac05902bd4a4e2fa861ea02b112c80a5291806601e20b1c05302c54a3e029815ea51b17040b1528b8a4a148c2a8855306f20df40e88338a513011c93a52878b8a058a942c04702a54a0e2a78553010a499a940c5f9039949fe33e927d8b62176293dc32d06f149e6024823524e949de11892758b6a0542929c67324a518a63148582a4e7021405a52718d3a19b2937c08d0cdd49b60a8926b8bb249a6401879ca4cf013c05a52658b8a0502931c2bd058239fa930c1830312348292fc0271ff54976830861ea4b70fe483f525984aa077a2b0c5610ac6187a6fad2591bea0b1c72c525985620abc6e552578c8a1cf292ac4ed0eae171412c82f902cd494e2fd86328caf195c1e4846095a313cc5685251830642d2879c71b21e5484604481e2910f00dc2cf83fb077521f63769210860f2344469888d10fa221c2e8830702963ac2927d24f1cd638b40bc8cfca49f493c0b681851a19493e6a0816f1d613b861e785e69a0b34140c18177031e33b2682cee1031205c46824ee19dc233c2926d24d1de239e40f38f2ea49b49340f481f31c75493672781ed1da5492e30391d4a493035c15252479e1607b4749524582e205dc72452438d224332920c14b11b522ee46985cf117548fe21f8498a47b0b3c18c4e419c823a5c0f58e54a4770adc7114f19847a181c0ee4ee182fa389a72fc1a920c938ce7198ee11e32079c72f4ee183d6) (ReplayFast.packedGroup 6 0x78aa2bc1c5037a014c0b35455806a0512a1bc08d03b54dce9b98f4f0cf63d229b9c67f0cfa3f7a501c6c9053d28062c385b307c21a042ec49fd8b1609bc4fcc3a313eb1f1c3cc49f18b321f1ca1b477986be280c3bc89fd0ebe27d23bcc9f113f21de48828a0093e715048ad49f1940223cc91a867309fa1cdc38a876326e627cc2e7835713e2514e1849134a6e7414c3e4848726e527d643189f4a8a318240f04f61a8a2398c7b582bb1ec15146a288e7f05523e1aa28c2a7055e39c2a27c553020e472aa26c75d2469512e0839199024951262308465079602caa23c04904520542a22ce471cd605dc7144dcb9b960ae473854438de60b7aa20c60903b950fe7118f9f05823a72a1ec4a1094a1b9aa1dc7210ead50e62ce93a30bd9057e174815ea86f03841d2432b801a002c195820303c215e41514e0787be0e8a337c32d0cdd057e12b819502bd380614e829f002a15cc0b349f79c02381c1648dca93eb27d42a089f713f2413e91a875f0e7127de50084fd0dae1ce43af855f1ede15744f989f708d60e7c39d806b0782413aa1ac60b03bd4dce4fa921d13ed495600b801d016548f691e8316895f13cc257410f821e495284ac60b26e534fe179824b065a34fc84a81e28ff3152c3fc4307a7360c1a1e9c4fb07a5438e23b90e294531514514511d81d244723e8c46d0fa150ce3948d2ca863067c145542f81ae4d924e6c06b13990ece26283b3210d1cc638a8730a85b129c25282a0907b0c1441e542b882a4cd29eec54f082a12149ee86e8a8533e341ef8f96a79f00ec9e751cb8946472aa13c65b23a150967e08ef703d63cd2a11c33d1645508636d9008a83f129c25282a4a7d71c5c30b93eaa83b179420251d1882a47421dac3b5097d506e7c48f9d03e23baa32bc54f082a121432b901f0c56189488051d3882a474a996cfb50e523f8a054c0a9265950662ec83a3282f1f1c40950fd80d643f2a0ac6d70e0d504e20a8481234144062c1840f2201471e20a8485238d50462f78f96a25f1744897540f82aa06eaa06c5a5028d502e825809103bd318e0208c62a813056402f54078f821e7289ac6ed2269501601f9064a807202c412540182ea4a229ffd30f0f794ff601f933aa7f74f2441d90e726194fe61e0846d07c94fde8239128a7eb16942d184bca7e71b64804468d8c861a323c3c1030f0e44a29efc5710c690c3618693dea7e3456486d910ea7df14e43f753ed8afa18d29f5c3410e614ec629c93b0a173016c85c53e98d621daa9f3c04f0049476e27a91daa0231b5c808518f8a76463a0e7c233039d4f9621d919e87670ecc26153e38a7e12442ac53e180b202ca9dcd3b90cb6122c28c851b08c213a43ab519588da4652887c539221d4f7e2ea84c6a7bb13742994b9da7ba2e742ea89daa7bb17442e789c8a5c314fc24192e10dd14f6e2418558a7b306b409f47e9813a0d2a346c68d0fd2114a9ebc1b50bdd4f563ac8862a6ef0e749bb53d38cbe1ada8c2c4c923090f8e2e784f910120f8c2659102a02311e480853c9861a4f2239dc39f0e75404629b839f0b9e40429e8c347023d1cee27a85370959109e3f587f121da1f7c213873aa79f08146af53cd861a47da808c4f920212f9636c86db17c94f2e28184870aad404625687f1205e411c41d9010a793174426353c78c16107a9e2c471205946164049184a787173c89642e585ca13ba260c4ff09814f0628183c3090e101a84dc399213546463ed90e723214efe97b803d080d4ef63ac9234a5e31504978537781ba435a978c4ff23da4dda8e6c5030a824bc2518c53b07d91c4624383c30a06473441743e390121f4c3888a3107c54eee04a80eca7731d647b753b78dfa1d5a9dac75922154ece2f286b8a76303843f753af83ce3a029d6c7150e2e2c92825d04b107d478e29d91e2a7571b5c39753a982ae06fa9d3c5330116107a9d2c10b0a654e8e2b3908aa7433e1c1638e709beb37d47338f5b056a38029cfcfeb23da40c29cec6d90db62fa21e4c1670792171423445c78b8e05929cdc56d0aea17a29b4c56726d14b2e2bf857b07364b2a9ccc56d0aea179a9cbc56f0aee17a29cac2050f0123de27a88f6a727002404f4511810a324a213c511084d324e02780b29873315461c82b519254db6167936c9473010c51c539181ba2b529c7c3b9076e41fc01b859f0389144e3fd8512a71b15a42b885e8a717099c55f5389880217ba9c3c10905494e1601f9340a70715a42b58726a703035c1514a33946601c40e251258b9e44929bfd1a30a654df636286e10ace1c029bdc15f02c201742e353799f823d4c0f98e96a6ef13fc260915121ad4dd62d48a2aa6e7024c0f14d4383e63a62216c60103c110a62148509085933a66748d42a24b099c892503987ee40e23bec5ad0ef9443e27a910ea6e3115c299536f822a14ca9b6c27d072542fe2ce90bea6d7166c2f393698ae218ca9b3c3df13a14d9601f80e6a57b1d7c95e53638e523fb29b0c6c70e4d4d7e1e38071081534ce2b48d32a6bb4d34855535b8d8e1c9c2b491a2a6b3013c03a4d6d9c3e03ec6b652db8e2a4b6a990c6ef264133a607e810119d13e4e7918f930cfa3e629abc2011abd4d562d4803d028d4d4e9a69338a5b74b6c8ac5351842a18da9a7c4d50a654d362b585790c65350e70280fb1a854d2e6b980fb1c45)) (q (ReplayFast.packedGroup 6 0x23fc42d86d725b123e651d88f906be0d5c1a88a3d140e4c8c50b54d386b627ea505c309141553461ac8928a45748ac26254cf920624142e788f8a99b100424e483d81d220f2830d0610271381e0148e06a9970d7c48047b18dba038481f83010f61532675881831d49531e05188fca98b3a9c6c8822f1d99530e1cf87d0a983129c250852b23e14a5e12c9296a97f00cc07354bd89124682a25c107289652ee01c811ea973460c31c50d9a1b2040aa5bc46b296b15042ae54b3a46a0b3a348c59b0d2218d2a58c325053d52bea2480b8a07310ec81c54ad8b3e28aa943c243250d171e27782f10b8d52ae2d885d910221db4118826ea14f00f4853917ea953200432554a78d6a1daa84cc17d213149ae3b68817250a0c242ed50998b660f7c014859113fa09bc30c926a805b00b484c54a580a201d2936c1710b66012493654a387f201da87fc19f21fd1ef601e83bb0f7a051a4f8c9f1102552862d98fd6a93f06cc18e4d05806a3412a4ecd330c71526e1e78076a9331b3c15154978ec646c28dac599074a019e8da8138800f019c0035495806201daa49c8f509dd524630d842888a70f0423a8452906b191441a532588264c92372c09d06961b928cbc6d70dda465aa47c85f0efe0342661c6790d06330aa46c04f227d522e0898532a22314f49724b0f89f21b5c8884ae1873e4fe2494c92915c12c3691a86e31f3d24a64948b0b961613f41af8b0f161a0c3c8fb54898c8a1c6c3a0548788b619b2703c58b1c0d07362da85f90462073299fc76d20f202ec2b18818a4d3138c26b84eb09ba16fc0db83f30bd53f5e0a892690bad337666e8db69b6b35c47f883df1fad337666e83df1b69345e77d83df1a2d46461ef8e82a30b3f1c77c82311d7d23de36d830f11ed44ee82f860120d20782384c4770e11007600b801d016d44862fb8dfca093129415147ef81ba1fba3dfc5370c2a476c36b919110751ede99f913b26491a3682491208a1b028c34643238a1a1bbc19187b7230a1efa9e8c739138309a413589c0a40304349e84bbd8dba2ef2047c08f016d47f68fe9201132947f636c91fca90b15443a2900308aa14caa41d25911392e76083886910ce40c22e9cb9d07ca2f1c2e98b9ea7bf159c9ef54818a6a459a981d30317261b745bf539da73a2ff436e8be6a8f710fc31d44558c06115420f53718d6a0a224ffc12126e127ee3bc89fa91e70434199904a8ef327fc39c877911e5141ea3d85071f5a19d47d7547b9f623ee43408fbea39351ec90691c91d9951ee7248e7b03d638da55ecabd15754e867c48e8102da3afa55ecabd157e0d7c4884abd8dda13f49d0947b0da61c2c41c90ed22b22af29d0c30927414d8e9b18ff2a74329a41ab891093ef3f243828fbc906727dc41993a0a8f72aec1c58387061e51ec55e4e5985923962a3fc2b31ec151f6a3e82ad0586396aa3ece67056e3d6aa3dc6d91f3d51e606b8ffd069a0a8aa3bc653234151d6013928521623fea106c20d1cbd51ce01981b326b151c6115864aa2c7191405191630e8151be31f84770e2a45544158d638fc643b46b184cb0e814f6e30d861514994b5e29f93daa51b14ec96b5233833e4a322afc75f0abd475e1849102a3071d7c4315165a8be47c2863c38507060e047945005a2ca160a731cfc31d0207bc77c4e1787ae450405b4e0b8c56160a3a4c1df069e078203ec24921f2116c2aa8b350cda125c3a4807c9bfb401440c4a2d8e9a097433649ef849a17040a049cd80d227324f0c6b307de17ba2dec245048e16f24d9cb5708ea2dc22dec2ed03720c544d989e1037216f486686a71922097a4f6ca2d13da27bc16482af1bf928b65168e0b1cfe0ae472d4e0b85620b2c7314a2d9b9237341598dd293df27b46fb82b71c2527b616682c7056a3daa4f3c013001601d24f0c2ed037227844f3831493d700bc0158e1693cf0bb42de81b906ba279c91984010ad617b24f3c2ed0b7a0e241ae86bb218e48ca4f2c6792525278617681b9070e0c524eec6772525274e4e9802b005e382a4e9cdcd005a39d24d9c2f1253d26be201807a91db1e743d281cd82a2000c0e647fb8cb61bec8e043e593ce270c476854106be0d5c4f789b307ca27841ad89af0a1e27ac3fd882b21da498a3fdc9e70a820f944f092e513a6270c28789eb08fe270c47683e513c20d6c4d789e706be27bc2a0850f13d61904133868b13da185c30a88db013a2772287c75f1edd0f964f383e513a61f248a3918313ba27ac42d841308e227b43ed853b23ad0f964e188ed06be27bc1ab89b30de603a42a584fb07820f943fd885d138623b41ab89b306be27bc1a890eb136d0f9623a83c107ca270c4f388ed06be27bc24f850f13ca113491a863f0ebe27aa1f2c9c313ce23b41af89ef06ae26cc37980e90a961f943f387d30f0a217c8c189d309f601ac1e084750ff60f9424f839d13ca435c06e8a2ca307270c4f388ed06be27bc1ab89b30de6451c4f5918313d910ae3ec842aa8db013c59a546b87020c5a852c1ef21493d8ea3582c1056a3d8aa35ce09055237faa34d46928d637541588e64a8d70b1c1578dfea8d33a0470a82b51ed9519e6aa83df1f55519600f8011013d518e00e800f013d518620d8468a8bf005400d80b6a8bb19f43418ff4a5db11bc976545b8ede08642d0840aa7f71b649fd5459811a) (q (ReplayFast.packedGroup 6 0x29c636b8a7094eb0e5c00883990032140c53b849314e929f608392ca94f73be479b81eb1f8529d603a84068fcf1b5c45247d7a1ae1e0496846eb8fde29d445687e70aa222a44588397073222d438b92cf114a1bac2e685cf113a140c202848d11421854070919c8dd722c445a92cf114a1b5c29c871709fa11dc53d872f0dd6215442885030fae202487e889c94f70cfc45a46eb89fa29c437586ef25fa222c078886894e31cbc87391368fcf22a445687ef116222e431f871b22e621743e9885f0fce20c453891cd113929c623b84f90b9e0f045384a75863e29d445485410a9a00442518019173a4b2a53bc397073229da53aca75115129de2818493283929d63ac8011003e00645ce88692362136c1b980b7024929ce12d80b694d30d5c58548cd8fde15ec00f857500320fa41ad80a30c8a19c405b8167119929965349239055a0adc6e548cd9b3a368416a8d8491973d844658e5928f9232e7b082bf28f9232607491a921d5231e1cb839b118b151c22348a38a9a150408691ca8fdf1fbc4514893873e3572212c72908491fbe46588c70fde23241cb857f0ada15041a98ad5119a037437092d127e223123f7c7ef118a48bc1cb92d1118d1fbe46484f5004615fc1518893119614e438b833f14ca1fbc25492dd11921b6c008856d14d2421c1a48f871c260aac7b54a69a4724abc15582b51ce12996011857f054612a496e80110ada0b3c10c80e7070227b2531c1b128a9298681d835b016d193e294852309dd19365bc86431521158e32685630c9d291e3169326940f1f043d249f38dfa1da24d5d0a121e900b62c483df005926a62d58bb88e5707fc6824707835a4cea1f4c3e9148913461088f5e87d30d5c1ad835f14c213443958acb14da45b442e880907d22ad427a942087d313441ad8a6907d21cac561835f15960d5c5368707154a414c91a848707120e2c3368aad0c7e4bb418480c31e491cae1f4870709a229841ab835b06be1cac91a8389071627cc4d48a6f154e13f4377830922e126a682984871352298c90e8a649353456442e87b91012121c07484fd0612402c896912f28861b4c2e6814925a20fe40e189ab085626a24f9ca6906ae0d6c1af89290f762b12395c4d114d20d5c1ad835f0e5624a45628ab109ea0c248cb472b94c21c5c38384d106ae0d6c1af89f314de2adc55385390dae185439588511012402a4f9c4d114c21c5c1f4870706b6456442d902f21ce281c88785390dae0374397833b13e5281e54f8541140e4b9455443e98e0e13441f48a6114d20d6c1af8a99153a2a4c8b6885b21ce2a6c19f87ac8e0f0fa41ad87c9153629841f4835f06b61f2454e84d114d22a648b6885b21ce291c54b853927d61c1a523ca6107d20d7c1ad87c9153a13445348a9922da217c418905308d6120c54a863f0e6a1c1e04e89fa89a329841ad835f0e0e2b221f4c35b06be291c564835b06be29a45238ac507d2134455390111595134629f835706b60d7c5238a6f0dde29a456285cf08fe0fa4279849f01d201ac18484d1155e120c2ae8559070a135c896903d099a04848844a4787d229a41ab835b148e24a45368a6b22b21bb48868a72948f29a41ad8a75148e2b0a53aca6121d6217440486f306b6291c563830f2205291e53090eb14c20fa429c8a4694e713cc2e7941494e3438c89443e987d22984534835706b60d7c5588a67156e1bcc875885d1012475c55943e994d20d5c1ad835f20a648d429e846b070a0fa45378ac9158a173c0358309225a133406e915a87d32984534835706b61c6c1f48a6d158e2b0c27c85cf28a50fa65308a6906ae1c1c8ac86ed07d2217449487b9142d1c1e1ab835b14d61bcc875885d0f720d6c1ab8a1714d50fa6829846b22b213e437685cf10ba20243e987070da64b441ce806b07d12986534835106ae0d6c1af8a61150229ec3798a7f14fa455c42e880914e6475c5384a738f9229cc30a853b25b61b5c53b9053243a121c53a50b189e643642574a69948a29a46b1c5410a1d29a60838a450ebe29a40928abf89b646c255dcd2314f3030c66c4a6994d20d6ca2f8a450ebe0e0491a854123e129a6522875f10c60d6c2a091b10a1e136c81d8a5b14bf02149c98b3494b70d2495e4a5780d201ac4d34a4586a20d6c5228a78948f43748e14a4586ae0d6c1af8a69157e4c8c55d480f825216d44074a4199ee05d471547bb8de61eec8754a3d90be1f9c8ca4a3b8b9e44d2239c3c108e618fc90f9172944f05b47904a1b85da13ba509c533086245fa483ca1b1426241c1ab87389437286c48347bb8f76285a512c7592771286e39c8a5b01d20d7c52f84b306a2289250bc0e9051e43c250ac0e10db60f4a505c249051128266b1884a88571c5429d861508fa104c31f8d63085523f6858925e91f31ce447c88fd06be1f241ab8a0b1482282452180e906a212cc50c4a0b91fa0d7c2818541228e4b942ac846b1416297c52d8a470dda0d442098a250e36458ca694a0b86ae0d7c29d8a0b1252295c990830906a213f459b8a20941714ec1ab835f0c2a282c52e8a11148a1c543798860941714ec1ab835f1416285427e83510dde0c2459b8a26941714ec1ab86ed140e282c1a884fd166e286a503c6ed0e2a4a3247ec5030f92241c47d8541228e46c429d92e5120a240c971875d11fa242490e91810e2a) (ReplayFast.packedGroup 6 0x38a62c681891ff50bae17584ee8247015c0914c958a5a146c8e2855898db4a546d94c6b90664e044654c699ce60aac7324c4998923422633c615170930ce1808c3298cb01ac6a04c61862646f262fc59f0b3a12f262ec0490b6608a47eb4c4998923ae262cc4ff24311f0e3e18ebe98af3a9c11a8f32989306247154c3b894e4122619c28f1eb530ae1289436982b1294253832d05c20a9209ec22b027930166028cc0981330cc66584ab1969301666587051929053e115814e945b28b40c18181182928b6602818f189120860bb8f608bb717ec8b3458988b61a7451641958b6216240c68705104105ce2e2825902cd053e0b982d5027b16d40a740ff844e4a02016ce29187600b401a813d042e1314636813f023206b461582c518bd00b67148c3b027a176c62f802d035e04fa016cc6901fe3164604818f1c5230ec09e85db18be00ec10b8c67027e375c08c9087098a18140ca8c6b185616146368c6518ae1a0c01685b30efb505c2ec45db827a38a461d8153185600ec10b84c5058a31b209ecc610a5614a425284a7027a0ce415082e11c5230ec01d8c5f0942129c07382bd185504f625284a7054604f462e42b1835e051209ec0ff18b238b46308e2918760a9c09e81ad18bd054e25084a726c903fe7148c3b041e03fa09ece2918760ac41598c2b27fa31b207fce291876054c09e8fef181238a461d81530f0230ac0d380ff18bd054e7f78e29187631b480c901b02d2064c0d381ab18ae317c63485890e0a1df463485b31812011c63283df0bb620443b6830102a5406e7149405187540666158fef01f630227f7ce291876397c714820f18753fae35486329ec316cca234eb18b1a05c42d985d8946f14ac51b4ea9879e01ea752c22b280138a675282c91c51319e2508c669c5338a463049fd87be27f2752cc6d09421b8a714c2cd1c5139c636e86d9149d06960188053034a4a9272cc40125e5319e1e783df07c231949f28c669c7f1674a1e4e2d81923022714c1191855128e01884a3094e02149f34e139c2631340f88c3a9c2707e40f68c6a9c03134c9a74dd38b6a49e46e5d4070c952bf657e8ffa9b43168ca1e4d9d8ace15a43344d8589424cca6b0cec71fe605f46b94d0d8032007c0594d0b90660c9453249a389e6268a5dec71527dd2e6e23e8b9a88bb153c26e845d0a652c2e1ba93b706f520ce4198b0b248637341618e129197232ca3e8f60973b005400d80b2919751fc4654b0b9066490c15d82bf1ba52b862da9474958f17e411881ca958b406c1ba4ac386664b22522c19d14892ad637c909e95670bcc12b8e008e771b5c39d4ab187be3582442c8ad04ce2212557c3df074929ce042845b00b229ca411c5870b62208c8bb85d8955b1a8487c49fd805227f2228c26708a1150e29c8542923f00bc48f48778a7621da554c02f23692a7e2c990a494eb166453a48d983d6236254ec2071a151a462fd869095370b84a584a99883651da4d7c1b9135d2a5e36290a88cdf094c3374707806a1c1a54ac20f1ebd2a4e10d92369523024c9e34a7f812650d253ed139004529de1318738946713e487e478789f61e1a4cec00914651146051845088df11bc88f454389ea26721d9c543076528be27e8a2e94eb00bc1d344538e82441c2294a618a8e15140a3491f8b32247c09c4a4580a64a1a513c03d077e110c8f791b284b7096c932497d8b263fea46cc22500fe4a6a467ce6b02fa38a2451c2b505723a721dac5430769225e44b88a3203a06340c58d0c9147225c6838ea5031e3ac244bc897114605d40bb8d409147225c690817d1e41225e0b9817b02f234a244ac897112a51140b9817b1c9d225e44b94c902fe061c75448979c52389c0c68e2c912b05ac0b88a2691231384092488d8db22ef2445c79110f3164c92f487788e24c9243ac25524dd21be15a82cd05823c545018f2690cb25f44c586d713111bae4a9894b0dae2542183c6eb11ad05967ef8fe30cea3f92011c16500460c1c44847ef89464b2a183c86502ca008c44a8541020e154c2518306804721941a888a910ca0d8c432886f09b6008c8d888a30e420d443b140238fde008c43784db0a924f8c1cb857f0ada00648d88a751fd61d7c44e86df114a22d44459259292a1b5c88e8d5a90df219400f801906ce02dc96644738fca217423948698dde03a43fb486590e221a40b2886500464b3c2a0886f15aa0d4c43b80dd27e221e2436c18d030e33c2435c06b15c1156e2558e0e8047059444b88b111a64b3c1a2810d0a82008c8f8416582ca234c0b2855b10e91bae36b88ce82cb22340b286eb10ee21c48c1886d072e00442bf856d003229d4967886b00ee21bc36f839f00d61b5c6ad488d8dd61fbc2ad835f06ae041c2a9831f09464b2c2a28a4511ae2364376948910ba20244469019119d233677a8ed703e638fa439ceef1da207cc71c455b8dd6041c2a9831f09461504183c35f25950596375831f094605942a68541060e0d7c53e43078dd6059496787ef0af615fc2ba856d10e621bc43b86df0dae0c1c43593990b9e3fcc3ae866710f218fc7f7430790e621dc2a0855b0f921d74436842b10f1059643886eb06be1bac1ab88cd06321bac1ab8575003223340b2835b060d23365308feb0dd60d5c18f80230afe0a941678357111a233446c4a618dd6007c00c84db14c1))))) (q (q (q (ReplayFast.packedGroup 6 0x45248cf8fab237a4db496d807b25d33cdc0648d54a37b4ba44b491bd073e2eb430d91bd073e23e2974d2e9120e4bae30c896ca5d3185430b88faa5b726c491a936d22922fce03d85ef041e465a139c94d04e6263449d898726a23cdc1c98bf306aa249c875885b21ce1eb64c587ad12cd2fce4c3837f062609b4474427384e625323d0d0950f4109ce7e18a3f131a261c5f98f3704e626c41c38abd0c823f1c10791c39f123a049d08185148a35525f9c0cf018619e47da8db321f23f1a5e1c9870c2a259a51fca3f17e6470c5e14c6798ce2d92529c587294128fe96d8a530c2a28fa861c94121d624b26f0c56b21853746304872694e31bb438a8a7098cb374463281e71bc14a869508946a5c74b145bb52dd882e1d2296dc6170c362f0296cc71524b14b2e73d82a91ecd4b2696486170c322daa964cb8f0c362d9a5a6c06b00d226ea542cb4d0c8218fc5424b4d96e61914545468d8e2a1c5c5a6430d8d1a0c32962c64508e2028c97552c38ebe48d2227c0a3089d4af62459052a56f0e241c58f1ea3af1b8c7e4415982b206fa897c16b1d01443609d91d68f873f1c3e18db290b31bb442c910d225d3c7678e82b51cad4ac62fc80470b6a08c4567c151280e19224dac1c9159e052c4da52af8e0a3cba952d38f1f19179e23f83e287df0fbc2f348238cea208a94cc5b528e14a4e0b7947488ab149c22a441d9c7a10727f7c5871fdd4a061c893e8955f162c5574b0f8cf62c3a937c517298128060be8a009c53009c71445db8d26176a0afc05902bd40e601e90389533122454c499b8492266a03ec6a100f91ede29d87b6946711fc51949f1805627c2936c17d295527fe2a789fe88ab146422a486989fa21a2932c58d24d940562d1949c961f08cc80a446d88da2c3a92cc4f7276123de07088f69faf16c47eb509ba136103292bc44b046a374a329c6050fad106e48a80a312ed075632981d50835490e22c84ee889f104c22742fd81e6056417e444f88da113a8ded1bd27b6241a802c6a11f692cce2079004947b191451e925695032d245408643166548e625093f5214548be2318022a457428431a521f8cbe215a3fec5490ff94876499839f1269215e24186e88bd7436c257459f8b3e17aa258c857096143861e0846d0fc6438288dc6dd17ed18c632d911a8c5318c4314520d8c32185c5e651ef873e25728ebc5670bc2515a62bcc571b214736218843d0a65472e0a2821ea39306147244111822202b401251178c8a11c4974917488e711fc23987d309fa01ac88b450d8782143220dc41b0c19471651a9154a387186448351bda7b618645f451b788f61e7a8dad319093146967c181f51ccd449633d8f2e8a1b099c2864f7788fe4492705c6251c152efe0f78f5496c7303487d4b29891e4eca577c07b1a8d25965b1896515de0d445944aef92ca0d7c5df83570f762bba0a0c2570281341e0b88d0698bf2a44561484189f21754186806f27ee21025d1c53d09fe469462f8ba297c33ddc5f0864315953dde3209298912f3a547df82af1eed11762b792311745023e02d84dd0a661174047406780ce29d244ac55305420a74a1686cf29150a4e44a8897006a0a4a0a2c03b028946a609a812f13d9465e6aa8e8103123ef28b9cde91e4e0ae478a5007861e401a8b1c51d067121ce439917303da458a8b9d1731ced1c063628700a0570b3478d4e339c663714155902aa32b07b4767517b9a4607b46884edfa2f60ad476f517b9bd6079c6ef4dd983da07cc1638dd8a2ef45dc7398e570316340a8bbd1771a8e05fc6975177830a46da8b9c87303d239328b1ceef03ce3cb287dd33721f64ebc79b50fba1f607a472b4e3d87320e6c23080229c6347248b18e3103d207dc71e4e319ca207c47185163a39248340fc9306a2af06bc83d514b8112078289cc461226f316c32f8a7f08c544b60448748934714dc4d14e259c4a389c0f48e2aa25344a475081e71d4d44a60f981ed1d3d447e32f8023256d40ae632902b1ba337446e350f184523a827b1cedb03ea3c42771ce432212395a6e2cf631b893b7604492b09b8b37147234de388f20e7c2144ddd806a065c8324ddb9bb6377477482b91db9376e6ed8de305563b8a6edc2c5055a376a195d0f10656421a88ed22b097944260f381eb1d313d8e9628e3503d639b26e8cc6503d63742634cf6318d23752883d4510a6543f60c58e6ca057071c0f3902a9c1350fc70482c3058a3752704ce09059a39ca878c5690ad6452c0f050e3833241ea86cc03520c940ae6e282c11bb237860f78dee9b8b4b0c7654c659bc237640fa8dc493d3014482049e39362236a4edc06b11c126c613e89b105020e1c1c588e922920f942f885ef11c201ec1878c6493af48d407349d1814e40aa4d8c38b136248d41f4835f06ae0d441c1838704e60a0413e809d020e45248d88541233e17bc03d84db0aba047c1f2903b290e083c06e90b7061e39844eb8a6913b6278c98a89d101d242c24ebcd470c8250a44eb49b186be0d5c1a8827d136a27a43dd89b09fff15cc7ff50a5a246455284fc52d0ea611a2735ce6b030a062c7274e6b9e4206047355049814620d280ec7630ab9142e285887c8d13461c8918688a037120c29f855c97474b445d184c0a0330954027845b1eb53fbe33a92929faf19d48bd4f5b811a02da716c45b092d) (ReplayFast.packedGroup 6 0x1a3c3e18911a9660e4a3e1c68f1e6e05cc0a582731216099c4a7468f82e6052c13985410f861a3c0b9814b0f8609cc9504835835206ac3df47c384e6452413e9235233e3eac31b91bd1f851a3e9e585af81724d3c6d9427382d2150408691b1296a0dac26d84ff0a060d8c08f919f06a24b341b380850072462c04f82730916517c073427383ca35547d5831f195e32cc24b9487015a115c7e38ac31df2032479b820f0d1e3a042cc81390f1a1e5483c8803158e3afca1881671f7a16bca3385d88297052c0b9836304e516e61e7849484e7052c0b98351170e2b7c184930684cb16cc949404d8b7201340a8414b82e609cc4a6834f129a052c1a689111e6e1f0c77c826511d2098c4808973021a0ccc659936d0186033c6c28db308ae3ed20a5c14b04f625320a5c94d050624441a688e9124e4c9c0a58d551d7e02f4636427382e609cc4a6471f970a09b44df4273869e253451f898704e62f0c79b427384fa26c41a9834d157a2634493864102963f1c94b8ebe82e71c7c139810702e646c4a5a8541228e136c27f848b023e40ec01c918b1aaa459412291ac8fdb3554140827f169905ce139817306da05cc3f6827306b62c223bdc1e5013d05ce3f6871f04e605cc79b89b5019e03247da8d55009e00c499d8b3482e709cc38f87ed15421dec0b9835717162d9458e871b106a2bc45ab933700d609fc43a483581422dc459592c5099620d2578cb1d014e2a6424481e31f6a3be406592ed1aaa09fca464aa184e61c7c3f689b5a32605ca43ad16f1aa91dee0b98357151105ce1bb89b51e6e0fa43e18ef902e61dec43a86b71f8e359455041739b6605cc81d49b586ee0a041418af1286e4a5477c8ebf157a26d49208a0e95e332bc6598db32076136c1f4937b1d7e08bc57847ed84e60dc4139837304e61c7c1af87ec82e703bc11682291f8e05cc75f4b2b81962b86a368d548fdb2a243f68f370f8603240618ef91aaa36cca2c8875009e15c47e38167154308ac75f47ed95122c7455087ed04fe50dc99947ed95be2a2494a87ed137d2a866d980a3017a2dc46aa865b103a473c8c248e183ca0a323dfd4671f791c7e1398caf020e1efc8d894b50a82136c27f8503023e049401c808523164bcc716809f1aaa02c44ff8fc703ca1c7c41e88e106ee0b4c0648f370516083c10a81691d023f0c2c98ae11d7e0ba41798f8905523db2470c35707d24db494a9184907b1824a2c471f820e150408f80392362136c0928085296a027c0f285031c5a3f1c65792f313fe02b405884492316355439b835f06e21c7ca2c8ef90bf2032479b828b041e085434781691d023f0c95888791d7e1e340b388010b5e191a347c1e50516083c10a81691d023f0c43c86750f1a3ef43b6907928621a3a3dfcaa104e620f45c287bf1f6a20f423e8b648f7f20f43df88e106da2c2658e8adf0f762e2a470c7bf107a041c1bb80f1024a2a2487c8fc70c822e2a3dfc83d170a20f43df88e116c91efe41e8b65107a0dcc5448371093a11ac58480a7015a229c4548adf170e2e24377830909fa319c29d915d0f7e1b4c9ff8b7a961312741e181071b66049484f91191d7e08a41178f3715e3207477c483d907a2a8624c8fb515422ae65e0847117a92a8624c8fb508fa4c5241ec35706b60d7c98b8fb515722c2423e8b2b17f22bc4550883d21e52ae698b8fb506be0d6c5348b3d17ea2ae487580cf107b0314065885d1e6e36cc6aa87b9014e00c404f883d13614c5e1af931714d22cf43dd8bf4a62f0d7c083835b06ae2c241f486411f8e116c6d9812501de05cc75f822f04523be479b8f1903fe0e1c8e189b096134e2c79b838716123e22470c47d1f6909ce13988e1262d276e03489daa69f2524051890aa66f01ec5a68d54a6674bb477c5317929a451c950d23525414bb654481c90e71487618e8f88a3df09e418a5135818603246d992f51aa923869998273262e45248d884ff233e3eac27885411ede47bc976921d0e364cdc13d8f3707260bfca59807b226a3554a33818f11c14c5e9999316a67712248c553179276259c4c6898922da216c873931713154cce1399333144a45241ae9337817236cc0618f3705060e1c03d8f8902023552999c98b1276259c4c4853b09fa0d64493932586120b424b9c91112e602e4992532791d2249c488928f0fd94c960518db2a3df25ac8f78980a43b487449c5307862e3e22976c96f130a0e7c4b04b0986022c225fccbc104ce2a825e1c98704ce2442582cbf9167e1eec58247c38446089411387c28f5b1b747e4468f839a3afa139c273260e4bb449d89870f5a214c418898b178628fc4b3898708fa26241ae891104ce3cdc34793198ba226c251fc637147e3f0a98ac499176e11dc7da5307929a4bf691a91492543467c95052f39732125c7da52a1a5423eaa4f0c53b0e61174e4a3861512a509ce97982730ba63cdc2a091490aba253c97e936b1f7a19f44f052fd8a8245242ae8fc31e6e19e44f0cfc71c5a030c6d945d384e64bcc2e993511f85174e2a0912b09b6136491a9149233e3eac2ae91bd0ba6083c983861525fa32bc659807b13c235548cb93671f794c1e97e8caf196601ec4f08d55232e3ef41ef89d48ba7174c97ec27106f5174e6578cb313c2174c7de52f384e64bb696d8fc30c6e48d49b6914926d617c47de52dba46a)) (q (ReplayFast.packedGroup 6 0x46146d9842f086e07fc561943687bb000c0c9820f20c50b6e7e3814b08423fbc40f8791103641e43b680031d0238a46aa82db1df242f46d983d11d7e05c40e643d1848206740278b3528264bd216dc14b08423fbc40f87911d0238a46aa881510361db433a82db1d7e05c4758927902720f3c6d98fab009e463216dce811c523554001819d046e43440a8c20123a904f609e8a95000504f67e18fc70006052c09e8d55036e3a042c985f50842054477c82db1b6642f43d2877713ba187c7da867327110b6e2c9804f25ea39641e783fb1f6a3eac4ee802f0f2e0e8a0a8ce810b2617d42108caf196608040448547107e088411d82371b663afc2da81511f6a19dc4ee844b2952206a0a8c1b70d664e2209ece810b263f1c001814b027a3be416d8ebf230a011c0b785b511fa054216dc0270b26108485d819f1b6642f43d187a520da1ddc4ee8a9f1f6a10ec7d58a7507461b741e794391f9104f62c98003029610846578cb3040204f475f816f24be1e343ca876d0eee4a2493c89dd044236cc7da825994fe50dc21e8ac2827b000c100819f046e236c955818505d23e22001c00317e5020640888130eda1f1c0a88001074501361ec92648097079434840038256012c7da8fc305b63ef42c38f370d06000c974814b084201340408ebf02ee16cc09e81e514f6316c5fc413d818e05346d9880d1df102067e18f37032e096c2e28db302c6093c77c8a7b0101013616d804b1f6a3cdc7e18fbd0d06000c974814b1f8e17d402681e514f6377475f81770456171c6d9854704a226d2026cfc31f8e17d402582db1f6a3cdc7de868325d2000c0a58421009a3fbc40d8801027a3afc0bb929908ea3f5a09ec035032e4d62025c2db00064ba40a58fc31f7a108421e843b0862012c09e81e504b229ea09ec5871e6e1a0c210813d1d7e05dc2d9814d1df2081412cc253249504f60cb85c504b2058a025cfab1f863ef42c38f370d0600d46568cb11f8e1adc2fa85131d7e012c0f28a7b136a04f40d69064827b02247e38f371d7e08ac7de8177195e32cc7c482511b6631746e98ac313ee11240f093950a6a1f5c8fd404b845605dc09485b10bea0e542c386831fae3fbc1ee83d11036207c3b688010aca205409e81510c921bc438c85d70096469c8b54513806a014c0cb807487cf079483242db8006298c97442d9809e01e20a6c5f70446477447640039e6e000c5ea40818bee415c46c404d97f23ed2001cfc31e6e3a040fa859325d2052c210843b1f5600bc0018fbd0d06060c4be80670f2a12a43bb88030ac2188c2eb86d723ad000e740802f1f863cdc0fa8593195a32c42e681a51d7e05ac4be891f00ce1e343ca84f30eda41e43bb89e51f8e053477c821f0446236c94d804d0372000c0408f88829b11ac0308cad1962022480c8db304520124a23804d029a16dc1f387cf0fee0b6c3378f6c825710fc0a54083a8ce381ca0b8a3e810317dc2c8878d0f261e543b690790f961ddc0a6929b02560e9c31082d905ae020404185390e2e144a636c4490b71319e0c182230b1a16cc758881110261db43c7815100023fea62fc6a52999171e2258dd285e30bc427743ff8f2a200c51f43f1a94a01e41f883ff0b8d2fe60638db297e73cdc5eac0cf1f692f0e0b49064965718147d54b0981823ed2578c1e5202d2b1e11185b30bb2200c4764abd9d4a501c94c4aa1807a4d5a51fc67524f928ae0f2860493ab169c30082070c7125ce2d382111a0924460f28e5e90eb05c499f878d02711fb60f293408d1f0f641d145af83ca18da139c5a51455075e6aa8e81232e05bc2cd90ff1d7d05ce0b88fbc8297052c2a0817304e61a3c885807b1aaa1fb443a81d71e6e244446d85af152643ec086854129764b9a488c1810316063c7408f8922ae3ef22d7cfc31e6e088418f88db154216ba0ebc1d70d5a52d20ebc8750a82442c03d8d55021a3f0c0eb8911047e3afa488c16f02fa3a0454a8fbc83af355446d81d71df207bc740907b20c63ef4a3389d50c3627220ebc8db04f608843398caf196607640eb8237047608f475f8db31f8e17d46e984490896107c7da85330d660cdc7de8f6d21323eac8318e810552487243ac27510e91fb60a582730a8205cc347910b00f635543f689731e6e244446d89b5181a2a4c87d49b5995e32cc4da8a7a92e71504885807b1aaa0a142878a5f017a36ca488c18102ea063c7408ebf1f7a17042d085ec8fdb05cc0a582730d1e1fb443acf370a82442c89a47ed8a82442c03d87ec8d1f1a3c31b8fc312220a349e88f368d1f21d434781d104420c7c10a8ef903ca3f0c09587a30f2245240f2807b1aaa083c74088790bde465a347c68f050e3cdc31b93d11f8624461a892da8d1f1a3c43acf37229244d2347c28b22922fcc4d84273829615040b9810d195e32cc347827304f224444b9873910ea29ec87d90a1147d21d66598caf0a8221d2550c1f51d0200ec9734a3f8b4e18e243ac25104a6317c24591de8f87122c05a45af9f863cdc77c8a7b02561e8c3c885af1d0245bc01d8d55013e02fc0428db28b5f21e443a427384e615043e18973122216bc39c848b0aae135c8be8a3f0c7217842d386bd249643ea51fca7b226e1aea4dac089107d25ce2a0910b04e648d49b692a08f8709cc14192fc8d1f052c0b9868f069e09cc97e468f8296) (ReplayFast.packedGroup 6 0x278e4f18834903320647d749f593ea39e467b81911ccd27d64fa8185030e35324facf81031234ea4f2c0bd018a1e7a4f1c17b02e2399a4efc20f007609e483248c5918a31224dacd850dcd25ce3ab943b2881205e40b8eba91fb39e40f78ef0918b23140b8817d19ed23666bd81ef1b11231673c8d4d02de3ae241aceb91c56061c757481b862e070240cceef03de39da40bce2b03de3a82406c16f1a451f560f58ee483bb07940ee47cf94ee09a44d247c58aa6524a112c8f52075088e1128d890446360a112c22521e1171e6c286e28287050c2e34797a36213fc371477d8b6a2b3a2e5c4d709b2172c8e04259811a0962091c08d04a2048a3bbd14900f51dc62fa92568e57015c05a471980760ac2378d07903991a463488d4d03163e02348c18f031a34ea347c0c914f119be6a680bf1b55188e0fa8fb68c43031c73b43f180a600c41f845c799b2031c6a545c58b8a33dc0c78e788b8b060c0c08d4c8107020c67b45bb948206040b58d088b6f0f3c24b459f819e3eba2b0c599005e0e8ca0b8eb0877741841dd44d1818636ba21bc5b10b6a3ae2217c0c31b59103e2a3883e8297052c79643fb85c620121eec59324ba21e21ddc59313c909be1e783ba84b309349f041d7819a39da0a5c0c11b21050e06680bf1b51037e2da8dcb2511034e099840f28a102ee05e8d90810702fc6bd40038006020c06980bb12e608442d38d551ebe3ef406f816902fa050c75f8009250d037e00180d30176052c4b98d550842110c54a8a931f563ef40c981a7106a162c7038ebf1f121f143e585b324d502ee041800301a6052c74080bb02d2037c6aa8a451d7e05c48f38fbc825700c4a5240df9d0217ec34b806102de465c0eb8ebf0b7642ec81391b88177034c04180030296037c6aa812b1df2291475f8e81042a09bc6d986911f7a16cc12c89f5017509be10a85fb0d2e09242888a0b06be367431a40df81be032c7da412b81a6020c001823d1819037e09580d38106000c0a58fc301a63ef406f8e81041e09bc72f8d5484df037c740820f084209bc75f83fb07ba3ed21fdc13d1df2108421d8fab13fa08bc1e88db287bb280440987c71c0e2caa1e8c2490d42266ca43835f051109be121819304b636cc0609005050d037e09e8ef90bee10840f780df1aaa291475f8171148a3afc2d9813d1df207bc2fb85871bfa36cc124804f166a116c7da86810c3e206c40f876d0f2220544be85d7000200ac8a78e15060651cc7c440df8b0e108471487930f2a1f2c3bb8e070c3e3eac340843b1f69034e04180030296037c75f85bb0d363f0c2108a951d0204f477c85f703de09bc0b491c302de35541ee8db3009201fc40c87a301a60f447d540d3805e034a1eec69b213909be54a8e81027a3be40f785bb0d3609bc6d9933f0f1a21e409c8d551f5606dc1e8c3fb0b3d09be34d824904de3ed40658d55036e278c145426f84922a5474085bb0d36108421d845b1f5619ac48f85691dc104f611e860702a1037e04180030d36052c121819f013a0a1a041c00302963f1c04180df12e6355409e8fbd04de3afc0be85b11aaa108421f84431f6a3eaca33867b0b161df4703426f8006020c06f8193152504f6001808309a2037e0418fc702963a0406f8fbd027a3afc21f844304b23ed47d587cb0cf60f6440b8eb084b31634210843f08863ed47d5802f0d1d04f67e380df1f7a16c4740858d0106000c0a58421027a3be421f84431f6a3eac33d802f07b20e8c3e287cb1002205c58785d91b660f448cb413d84de020a06fce81027a020c7e3800302961084353859b19ce3afc06f9185087e110c2228fb51f560a346aa9269036e1ba412c8287274209146d9844b0aba277a146c599005e05bc02383db13f249d2137c003046e303212cc3870519037e00180830d4e04f430090f481a741b4093839514ea1dc425480d301be52fc70a413d8106085400140838006052c7e1813d03ca020c12c8ef903de4cc212cc54703ca02246578cb3047220fa041c13d03ca3f1c7e18003029610846aa825904de3be401d8a951f7a161c33a83dd1786020a1eeca951f7a418c21d81931f6a3afc16dc3e124d909be6aa8fc30bea000c0a5842120e63afc16d8fbd0b0e19d40be8083195e32cc13742db9ebe000a12ccd55027a07947e38fc30bea000c0a58421195e32cc740859303de3be416d8ebf02de09647de8675010609be21d826f1f6a495c6d942599f8e16d40b78fc3027a07bc77c81e50bea052c12c8db3046a49e43cc83dd1f5610ec7da86770b8d0f763e38fc30b26049c2fa8421072a29d43ff84a90daa1b043ea8fc884b3000c0a58cb3195e09bc11d8a7f04b22312137c23b011209ba12cc23b04b10b6e7e1813d1d0207bc77c80890b2635540f28fc70006052c2108caf196608dc16d8fbd232e09bc041cd5501063eaa16dc13d03ca3f0c0f78ef90112000c11b81df0ae215a485d819f1b6617a43598b0884df110441f413d9f8e3f0c2fa80030296108409e8fbd0b6219d47f7881b103e41e4400906d05b609bc6aa83dd085e3be48c290bd0c9636cc224804f048a2cd2217c1a90e5607fc2d585ad1f923eac2ca94051c290f7601a81a920e63be485e93591b6509be16d8fc7029610847f7881f20da205440d876d000632bc6598e071f560f7475f817d140209bc93c8fb50442))) (q (q (ReplayFast.packedGroup 6 0x15641fc91f9170239bc96880dd0da6213a504c0fd13d20e144a949e98f92006247bc38501fa20ac4a9484f81d213f408190cf2011212e42790d3098201da416c6dd20ad1e0e070903f0f0623da415d14700311fde1c287628e7f185c30d89688e7b1cf439f87150e361bcc56947f3a5b223fa3a0d2d91301142e4c1895f12da25e427a87e08983014402a90408033130400c9494898352546588009002e013c11244b189fa1bb447b86db0a150f363a0894681ef127c29c83ed0dae12c47528a7101ee212c42a87f70fe630721dac7c90a7e13fc1da84c121ae316496b807727460f3436289e88fd30c3c5b4450997061c5428447e396da4b644b24509970625942848b6e8e8325144a89011129511362268477211d03f61c287e901fa29dc1b890068e6b0c0456c45098c7e28244f0444d8e2a185c8308735105620b43f190ed21ce1d0439884cb0a1214e42268b6e9193152c4644e5fa4b2293a665c30f12a12a161878b8c8fd303f453b8371070a0dac18b834b0c76397c07e838514ee0dac3f4463ba6061b8c1098f2681fb0e1407e894f01fa0e1453b8a85021a254c39083470a9a046431d84ff145118ee08c87390c2e0cec98186e30e5a21543f98ccb0c7635b2665c7390c2e15042a6809b0f92332c7eb903f16a9332ea3d8ccb14252a161c28a77022e04642a0854d0696027410e8095150a13fc97884c1265e4b94699871d083e3612542d3030dc6174c542894aa13b2c8480c8b7ea0c318fc830508fa5b22dba836d06d172d2a160708e1e8c9b2a143265073a5b2252a836cb230f762b92830cb6f25b22dda53bc38514ed405e9d692589e4f35140648f26a00b11fc2e7806b099a440a7ebc47f00d61e7a7afc02306e2025404c821714ca04d414e837328be089272fd017023225ee86a905309fe4b3c25084c1265e435c04a92310dee0fac3e2496192c24b944bd49e18c2a27826fbc6dd15a10bae17682ea9bbf13f49054a7781fa1d8a417c82f16bd21de24890528a87124453e86931c7903f607e875f0eb2150c8a38b5b09f621dc2458b7500d6405c5b48b5b0fc22dfa43bc75f01fa2e4c3ac8e5e8a872e545c9871506761244829925916fd03f63ac875f01fa2e5c19d854312aa2db48a38b5f105e405c5c1482f8dae1cec81790df107621448058ea515ce0d8c9d64543892225548298b83200a3f5a07ec75f01fa150c4178347192a1bb45b58b2323f21eec5c08ae520a60db424592e3151d20be3af80fd0eb2150c27e9147105e405c19d834b26061b8c1b1831720c20c246ef8df6905f1d7c5ae8b6b00d611ec3cf848b16ee1f8480b8b808fc314dca614543a00a124482991471ebd03f6376875f01fa0d1c2a184fd12a6251c498853b2685150e3af833b0922254c38a925920a6252a07ec75f06761ce407e8953128e186c4f088550fc21fcc43b89490916451c82989450e76252a07ec75f0dda20bc19d849120da254c48584fd14ee451c8298945129601ac29c84b11a4e29c407e83d90a8541b6248875f228e4f8c4a284d700d6487c3cf84751291419618783eca0c3401c1f68adca0af104c3db50198e2e496280bc11925e140161a387e89fdf14ec4b244b189ea1b5c29c84b0905f1d643af86b5105e2e4c72fd05316fe2e5438a833b24b120be35a87590ebe20bc82991471cbe09fc7af8b831faf2e5c29c834b11ee0d8c9824f5f86964c0c3718363062e32541878b5d1bbf01ac6a24c958dda456442e8809145d20be2a086b51bbe1ac434f875f0a9a3d7c05c90e9105e4b848298559192a397c269827f22fd397e5a68e5e9ebf1ad434f875f04f2451c5a6879f128a11d423d894725c2252272fc31d061e4c0c3718d449bbf1ad434f87590ebe377c13c8e5e9d4b14e49d54e5f9cb6254472d89551cb61bb48a38e11269e254c4a28e0712921c542294e5b8a82454c2ac4e119c22119a6efc75f0d6a377c2a0855909b640ec46f4ddf8d6a1d7c3ac869f0d62377c19d914720a61e7c7528e5b1cbe399a752c0c519bd399e5ad847b16d1397e8e88e5b16b611d45ba4e5b8baa0c446fb4e1188ca135c28c85589c0f25244aa8645121537de5aa8b5f16b62d741f6c5390dae13d41f64ddf8ebe451c5a643ff8b1a0ffc71446c38d8645a26e5ca751b950bc62b38dde85df0bbc1784ddf8ae218e2557c029155d374e7768ddf09563bda06cc0d90539372e7d68d4b07be3e826b2c399073648ba673c54715a932c600991d8933f02244cf480d843602148c44691801e008407345bb901a16ec75345c58d223cbc78f81911a45052e2e28e491a46062479741438286052c6914cad8332100401a931c845b08b466c4abb846a17d43be4a019b5a07ac6c4468f8b0e28042fb917881772aec34780ba98bb21e43d98a00893b0f3c24e4c4981963eba424c05110912fe64d794a50b7d088e11194c4901b16ec4068e4897e741b42ca474f82de3552301c6030b861d3c3334bd5895638425e1cee51f0607bc7334b9b9d6e3bbc1188fb096570b0c7d949e388fe2e6a4e5c0591eb5269e4d380a3139520d641a89e31f0205b473c4b0986e62532567ce7d03de3bd24e4c06b13912a7e02c8b3494f30a0c140908e94eb29d47d183e11a9129d61ec83db1a99273e23d89ce91fb23f47db4a6399ee353c0f78d12948327e472d82ab1b9927e615482c11bed) (ReplayFast.packedGroup 6 0x1bbc18491f2876b03f44a64301932224b49e1895e81fb0ed418080fd06760f341a28349289a0d7c371850b0c6e12c44838e7112063fdc30a896520322862258c3cd06920c04285863701fa0ed4a26835f229212c4389861b0dc647f408c916f1ad91c4e25880fd079a0ed42859149296a11aca26835f23fa260c4af89910c322b42386c4d3107e510482644b1860203f41e683b506be142ca2686e323fa12c44b4450b879a0ed4a2686e301fa0d7c1a48a2506ba02e428589070ef239c4a638dc28a171c341da8a25079a0d7c07e91b106ba52d4235944d09e20d248a4830101721b8c8fe850b0c361c4c4ac8971121e01ac051916f19c11c4e0708ad1240e104c4ab470d86020ed41e6835f144a51341ae80b90dc647f44b58963121a0c3c13180a31b460e346cc463b80d61f42284cd751b3e0ad46c043cd8a1218ec38683010e26254c1e6894e8e2703f48a4463b876a0dac07e837122920c5c1a580190c751c3607e86e30e264c0c38647138e2603f41da8a250dc60dbc05c9303269e370a389c3b5144a1b8c07e91b106d60dc41b984db06960c5c81d8e171ebd18ee803863a8a17257c4ca806b0a1519ae87087d889e713cc3f0454982e2343a1f1c54907c50ed607e92350769131e3768b36876b19ac26383b506020cec1a283490d1a1c4c72f861b0e621cbc4c047318c3603f42a0855d08d64524397895d23fa2b42397c0fd2362136c1a4914906ae006481d923d06b6150418080fd0232297c6748f6f0c6d1c4e4b28b2d0f622bcc1ab896a8cd7131c1da8301179a03f45f6854122920d2407084f70aba2ec448384af08d601ac1cf87f10fc21f7c5ee8429091648345fe44c78cd603f42638bf122921b645d386e3130a01ac00c8d72898f19ac26383b5060203f437187130dae45241a4811922de4d2a389d14923f20c3c0708bb5099e01ac858466b898e0ed419d8713069219ac969853b0e2a1cc4397861b1ce119ae1a489070cd6260a389c4c70dda47e2335c30f07d2098c86344c7860225941da84c712de2f441ab834515ee1ec459844c7860225941da80fd0676131c2a091b1068a157426984db0cd60d5c81d89ff0e261bb48b5885b10ba439c3dc8ea5165e285c57a46db891652d2263c30112ca0ed419d84c70cd74b644b644c781fa46c426d8349060240ec1ad8a5e876b03f491a8301076a2da45bf80fd22922d6c1cf806b12a200648cf8d5c876b03f491a83b5098e03f419d91490cd625545cb882f170519ae3358c95170119ae37683b523f2131e18080fd16da2c6437691b109fe25948b6885d10121fa4838444d89f601ac23d9142876b03f42a0912b09b6134ca5a846b246a4c0c37183470e720c048a4919f067611343f1861b076a40ec1b3832913fe297a226cb6b17022d744a9806b073e00646ad43e3878221a2180c53f01fa0f8c2ae848308d6460c810844d060112c613583831eb111361af80fd246a1b8c8d88349068a0cec22684b123fa131c49f8981120a1c5c29c903f0c2e47d2263c30f1f3e52cc03d89db1ae512c61af84f101fa48d44ca91fd12f2260c4af830f01c201ac258444d86be48d44c8897f127a1ec4a6843018a7e03f41f1855d090648d41a4834520420c04226833b098e265c3a08994898f0cec263866b130a40644a1466b86761fcc187826b218d131e4bc899908e6257a226c30101fa0f8c1ab89e928d60e0c1f482671a5e0404794430181fa0f8c8c1923506760c044c7897f132241944c9430187c6460c07e9235273a1b8c1ab89e914d251ac1c183011e4d0f8e1f1844d0cd601ac23f850912a2252c66585cf01c21b6c26684c68e1b48f48038f9e8cd703f48108944889b03f48d884ff13d2113403586e3260635ca226c0fd236213fca5a848307c6408419d8b5b16a62d542268b5f06e20dac56b8b1706121bbc5ae86d70a72476c88a8b3887c719ac1f1894e8cd703f481094b52362124424184ff0cd60dc449480e9171a2d645b98b7d150a1bbc2a48a148cd703f48d884f1296a12445c68b91150a47dc5c7450981fa48d2258c5cf0f0e1334267870c889b0c3c31f84b087c703f443143b5928e25144a58df712a50b4602a903c81fb0ed441588f70a820e1407e80610676113427f850905a219ac6658951128e174c98686d909fa14ec23e885510a245743c483e3099e251408180dd20a60fe4737466b8a8213fc07e84a9076a20ac47b838500c21534083837106d600648299239200e0c5c1a583cf25ca25ec1fc840103ca037496886d31a664e8c1b9866b0fee18547c58f93041a0a2c736816915511fde8038b69109e2b62168cb8d129e2a145b384fd06e20dac29d892905a22c7a284c82b0fed11361da88f7070a03f4030833b089a142466589510f06252a284c87700c20dc41b59007213a13f43c18b1b05a22b72226c8f7076a20ac2a0838501fa0cec50487e300324074972846b146214242268739068e405a226c44d105a2de2518cb9125b22df243bc5391fdd0ed607e89e9105623dc1c28061129e254466586d90f06252c3e4894508fe173c26384cd01ba0ed23c1c4fd0a721e0a415c8f7070a03f419d8759105621dc4aa89511996251c27e86d9146121de07e882b0eb223dc1c2833b10ee2826839895491ef0e145048b6b11ee150407e806117261d8c4a9837100322b9428183090dde)) (q (ReplayFast.packedGroup 6 0x49c489980dd23e6212c29d88dd166e2d2246ec53b020e185446e92391f322cdc54048dd97a6114455b484b97762f2c55382670c8620be1c58f248ec3099c32086f323890c064178995105e04443998a5b0a821bbc18483050eba1d844c883011332257c41c900521da037456a90c28ec31bbc2a087c925ca26644b68979258a245c1a787611281210e03485f11a8120be399809d060a1d7446e884b132e210c379811114b60d3c4b5895d131e245423f882e91bb1ccc182875d013a044452d854125ca212c4cb86f30e2a25ac4c7928d12ed212e89986ef0e660c143ae809d0222296c4258a2f107625bc4c9894321ce0cfc986484b86121ccc182875d013a044452d8541069e2b5406e8960860b0d2408891490609210e3dd893e860b0c143dc43038db20c0c59d482f84ce18543edca350c824552182c169060a01a457747b9822226c41c947338e661ee41a8835f16091ee64c487338f7202741a8835f0e662c1c5fd932316811cce399830f09fa47dc5e2917116851ee649387b9131a44cc4c547b9924e262c184834902221b641a9893b067e3e1c5018c328f5f2f9488d8be28f4326644af8991122e3ddc4ca47898f42078a384c6811e5d18fe46590b7106512ae6688cb7095630da267c071268d0e467498f97030a35aa191c6411052448c8c343139b3a11a2140c6ed0dae4b520bad22d044904461a4832302ea0d7c08383570aa6258c14082cf0f12151404a811f0fde0264071831307d22d045fb8b0717f623545a791ff11ea08943dc811110ba52245eb431386be1e2417f83890c7e133c59f4281872205d60ba896305021c24477831312821d8449647898ebe52ca384c28106461d6c38494b313151c261ac831885030c8c0ba870906b20c4c140834912c60bfc3c485410a1e1d7c895877709e20d5405c87af067e02ea3d7c9b723ee26e23c4c1750e120c4c474470986460d244b182ff06320b3c38492c31312263449d84c9124d1c262a2875b289a249449d8709124d04ee2b4813b105d05d60ba89950f1205d44cc86ed064602744b691f913064b0c4c5478986b21e22263cd2f0186338a0bac17506460d2404e82ff0f12131c4c484b30ebe48d44c044c786b205a419f84c70abe1d7c3bb89db1aa9131e4b3898d09fa14ec263417586460a044b18169063224ec2af875f00f648d4371893f0db20ba47ac8d7302ea3b1a3b0c7bb13311c26147833f1ed918fe19f800286471c2431f8bf706920c8c4b1863f06be1d8419f8b3e8f1305a418c463f8e120c8c31f835712c60d7c5838b410f762fea31fc63f0e130c8c1ab9221063118fe4b1834906460bfc1af8761067e133e27e91f716850e461ab83188647133c4ca84cf06460c4c1f2863f099e0c8c1a48963131e1c2449f833f246a0e44189806904da282403d8d228e1324fc25989808c7f2624267c3230c7e0c4c47787af099e48d41c8944d064618fc27e831305fe01a44c889990ba209b4384897922224512267c3230c7e0c4c47787af0c7e13f417f8069130626448fe80e1279220ec421902f0f12377c081896d099e1f24802895e8c7f13f43d7832306260d244b182ff1096513491a9053072223743ed88eb11e21b643769213166e18fc29d88e50906238a3edc4ff09fa1b643ed89930dda2cdc29d89690f924b5c4ad830d12e9237646e846b09fa24f44a185d104da1bb4384870f126e1854241893490970c8c18989631096246c25988e69237258c19183131096246c259897e92370c8c371834923fa0c4c19f87db07223f22425c939134a23723edc5d104da1b6419f89f68f5f262c1918963062624ec4c388e9067e4fec04e896689671c5c4fc4323a47a483c4c4923d12c60bfc19189290966513427e892d123624bc37686d9166e484c29d863d0c7e248497089228967249c191d23d0a8a0d244b18323289a03a449287af128212cc4cc47af81d2513427f86ef05fe28bc36c8839107643b43d790e70fb60a3c19f84b321ca444c7b580dd01f614ec9be8d31109625ba3edd05308d61bbc17f893d1286460449b9111090624cc3ed937720091f6e805883b21ce1f6c50a91e91326463c4b74a15927a463c49a43238dde258c17f84fd131624ec38b86d9166e0a3c19f8322941315043e4914925ca25ac3ae897728de265a492d0b7124a0a723b0c761000527e619f92588f5b0cfc3d644c9896613248fb49f79e6a42fc79749e981ae275a4e5cd731aba12ac67549a580d21e0a4b1c963069a0c624c2d0cf12f71bb451749718dda1c5436b930b23b5258e910896292c32584377892e92c325bc4cc891913261144802896092c70d444c4835305fe26344c584fd23ed256615088ca92af3034223490f8bf6199a486c7e31f1123de1368267134921a606e93f090ab19d47a246f789b21bdc90c485189121022417c62d25811c364fb8f8889ab13543864783861e1e0a326c6730c990b6e33d82da905b106496e43f183420fc2415c03729451fde0f38c668fe70aec4fc47cf83ca1f3a3f4c587147d1c96079940883ab1c940ea47e3870a4ada3f0c0fd0ed5115629084548f0f09344e5477984822a7a095c1b3025509ce22182728e83236c14187388e63376476f450d88fe1432397c0a3222d023e271808e8e2744a4712429382d20a4a285c53d18b102960588023014912c62a393dc879b) (q (ReplayFast.packedGroup 6 0xc1c07e8023072e00441cd801f2782121c81187111c7a092412a939b03624caa2f3c56d084215ec2428633060e15fc36f8023072e1f6c45685750c2a4f043888885273606dc7a945759162229444e9011115912161838023144a122c71e863d090a15d43af88b1114a22e444e917521b61cea2bac48500460c1c24584210afe15b436f83970af63f647f384231fee18e40889482890b451c183c8a90bce234c18381110afe15b436f80230af615d43ed84850c6a231c24088ba890b008c1cc84848bcf235c088806f00460e6430b861b11a222f4242d1c7090914f63828f52890b008c2a784850a7a151c6b285e71a191f6e08894648e83406c011473983f2395a2f3c10706a21fba29ec023090a197c71e450f9c8a395415c8dc68a1b1f6c53d8edb03e23d52239c4172142111a1d9c721021a154419c836911e50c8e18b81c2850300ec84483b3262101be28689070bce11cc14080dd27e214342f38473120e0a0406e910f0fe2411c29e873911f201bc2a0832314b2460c2878a4310d62922191c50d0bce11cc483828101ba443c817883b0fe2411c36b8a3311f10a06286806f0a8203f408f81071212143407e8541023e041c48385e708e614f447c83cf0646533c14043238a1a1ce447c80fd0a82047c083806b0bce0c8c23983cf23061d7c8cf916f112623ea2f3c73900de2974482835706a228443dd8a228a7b143427d88f880df1ce4286944d0eba0d4c3a088f9120e03f473886e30f5a288c3c1830f00de2c34a5988da8a1b1ce428694cb14a9143629e8a0f0a1a1eec50f453d86ae2402286c73906a22402264c6d723d111ce3a0832391f20c8ca26873886470c8c239904f14b111ce1918473209e240a239c32309fe241c827949706a229a4510830f09910c8e03585cf0ce60f3c48392350ec611cc31b8ba30646290c4848615003235a2191c90709fe11fc2e7853d0e2a1bb419189fb06b623ec36c830f0a7618542f391ae88e713fc96b8673246a1d8c2e7882f01ba210c239850d29a62422421ca490dda0c3c802482fa0a610ec86b47419496241c4178a510e2a03f439c854111f2293c1e784f911fe0d440838357143a047c50690eb01ba03a41848c4710ba28ec2ea8785149a236c081875f23061d0416783df254920be39c835f11fd19b6130866d0d111fce0fb81eb1de23bdc3828ee48fb729ec0f481f71e211ee673187b91d3207c472147b983da07e478847a188ee11d45ac473d9ad605bc76147338cea19dc7ef46f398aa331c0c48c208d1b4dcc7ab8ff10d0e3f92345c68b1e823d2c33b8f4c8d171a2c340867b1ea11a2e42a8f428d133f7433f86851fd119b633e86871fc118160f88d768bd74ab4718446fa34a3c7a1a4ce3106de4ab2180c60522390af6097923114c909f66fa87f3057a0a9c6e4417585663c52088c27d022205d4180835906aa296c2a0835706924b943d0434982ea0d5c13e83010222296c1aa8359013a25b44c88999122e1904133899512f202e433680a308de4c646cb427d822205d41808a5b06ae0d24130827d136217ac4c78a09061617bc03d88428bd705d41ab83010222296c1ac83491362027427e834d279a264c4a1896f067e4fea1a4c09d022205d4180835906920d5452d8357069a1a2448a893f0bd6265a344cc95132624644a18267067e0c3c78f45eb92d60c444c743058db20c12180c30102ea0d5c4c445d193c62ea423d8bc088bb02649dd4311a1e6190413390a4860b0c3c19f8f86860305d41ab898b02ea0d5c1808c9513190c061ac817582221ccc52d830112520c1404e835f06b605d45888a6b15e62c4c1a882670c8211f430a868b22461cf20bac1110e66296c1a48541012a0c04182809d06b6041c08f8099062203741af892902ea1174575932915ea2814580445d88ba1bb48828ae912ca299c2e7847f0c2a1904344445d95da2bdc8088b02862304443998a5b0a820c04182809d06b60d7c49492e5062229b457a8b15169e4b1457c431186be325457b8a6f08a22bea182c30112560c0449687330222296c1808929060a325449743058222296c1a4944d0eba45243dc936d06221744a084301860211741af830518060d443dd8b4a860b04443998a5b060202742a0834901321174083811f01ba0254377830909fa0c142f5801902ea467c346806b200a34f45e4839f17d11a363778ba123f22e922f5c6ef0a820d6c1af809d0222296c28192e50ab249c42f5868d07d24b145ed8be10222099c42c89b11e491a365e48aa504ce190441745eb98022b2c1338be1105d11761a487330a820c04083811f01ba02641ad835f013a02540888a5b08ba1a3400c8175233e0c1437987db07d21d844d08bab0bd62f9a3b0c61508fa1d823edcb9f11822f1c4618aa300d611fc112826724c60284a4746f397662f3c5ff8ac917de01ac133839f07163492346c45d0a820d6c1af809d0222296c28192e506a21564346846b10961bcc46e87db15824b145ec47db8a761bcc30a88611556099c3ed48dd8222296c04e835f06b6212c3dd8b2c90972f3c5ff8ac908a22f7a22ec3490a82041c08f80dd01320d7c04e80950222296c377830923e6212c0ba9133174e40145f54175a59e414c22e80e302ea125a425c3490a82041c08f86ef061213f41ad835f013a044452d854d2292140c97283510ab2) (ReplayFast.packedGroup 6 0xd44534887116890c0e08883010c6e01bc1818991090a264c4b4830f0a760444037897112fe414c235897b0db24c4c41d43038a82044403780fd14d20d1ca258309190600e426d80eb06a23b748d883e907160e241318ecb121a07c479143018f920c045d5895b175a2ebc534834706a203741818b2686031f24035878308d6120c464870b1322264c4ba830f0dda1504088806f060225fc8f983ed01ba0d0456a893c860301ac27d84c912521c542a0811109fe20bc18080dd12f61b6418684cd10fa23ac2e6864518c2244a264c54101d20c24264897f105e03744c281028e1713ec035835714d20d1c99080e90612037421d81030532211438586d325a24e72464c4fb022201bc07e8bfd131e2ffc5ec835114d200641e08b450682303c464478380d61f242a0811100de03f4a5a855909b623943c1898f06a240ec5a283e9071630ac1a0900c8f071f2403594b511ca414c471878312fd132618484c911aa4852471c11111c601ba472c11100de26445fe88e394d2006418483e907160e241318d2091bb2e1446e8a69130d23764c38b8506a22e1459e87bb06be2fd246dc74d1b65235e19e8343168d23569c8893c899711c496284cb2091234e01688d303d2079c62248d398e607b461f455ba5f2374c0f5855b1f492346204848f0ed5231e0d382cf0712079414081e5270a40048a5850c918700e408a909322fd23067c187051f6d22ee46088bb1e9523060f481f71e1114f629e88c103e250949578f1e91833b6476587051da522f64f38224917707c476946f18eda1bc245cc089081e320a45bc56910ad22d608d936e88bb3ebc73b81f51e590046008845c8153004405448b1802248b22e5c0110b95034e00880d28f8b00443e2422580220892456c011166518a600886289153004470548a780222ad2452c011148d228e00888f4914300449ff47fb80221fea32bc0110cad22760089100912f0044984489380224c3a076c01101d9177e00885de911300448b046618022198237dc0110df5221600890f691070044818472380221c8a2c1c0110b050096008802490ff29d46a54871a1d643748f1486b864e0c94719486783d24c0229ecf4b0a7a3c8a430c56f27d9216e42d8e9103da3c2242dc1f903e238ea1c8c39110b6061c0c48d4690b7449c739462390b639e43118f2e90b7216c0f981f91e95216e74881f71c9d21660f48cee90af0444896485583e23b3a426ce7f1d2e07dc72a45eb822217ac037484b85923e7a421c843165639da421c2bb057e3a321ccc21f02220e6403747ef8b462ee23f3c30f13851f6e48f8fd88f5f03f43d74711870a1c423b0cc77109a30b23a0cc2f18820b34644473f9852314439dc2c518851c460888de12156375c36dc1191c111a461078193025918d619290848c670cf449d44858e7e1212309c6130c663d7415c8f9a8c67184c16282ab1ef1184e70f8dfb055a38122f3c9290c32185c57a4581858a390204fcc3b013e45fc00d94988aef15a42bc89b4890b4bac4c842a9a0be022408b811d220d0a3e55c847708fa2eda132d0850149027604e806e80430aa4453802101fa0aa42c0812f0ade04d44338371062e1212010c2a90aea15b42f38867055203f4010800f068e275c31a8633111e0a3c1b682650d6a414c348428f85521eec4444265915615f409781310aee04d4441866905160a24879864103ca027410a885f1cc2225c75e8f691cfa227c41881b30c260a3c23e882904ca3542319c63500420d1c00789d705520d8c1b388890c6622cc4d0905310b61ad49b890e7115602744f0889e8c6b00841a3800f13ae0aa4459833f0686223c037836306ce027444486331106227c82987610d6a22aa319c021020e150407e91f08bcf0aa445b457f8eca43ea2bdc8a3247637522bac133025e15b407e821f01fa16042b78541057a13fc370869123510af62be856f0ab20af4895427d84fa29022b6c2a9114d0af621f8fea843f087c718806e85530aa41c0813502320af22a1c11914c9121637088ca855304440378581026604bc09a82a91c6212141c490ab11951216099812f022243ec03742a9890a0444037838b05520d0c46a44858b0204bc2b78135090a0e1c46586e7071648d2242c11100de15f4099812f0ade38c4a5c8634855304440378133025e04d47408f6d1df243ec15481e7070e24321cdce3107330e2c3dc43978022059c00980590449025604a806e868f150407e915a860f3ca477581eb1f39008e9238fbc803f0d1c0374011803e004496788a8803f00449678871002215142bd857f06a20d7c393944e8023004445a811100460c1c2bd856d14fa007c31a402380221f6c45a40118022008c18381110af615b431a8a7d28c9008e00883070ebe008a008c0110fce22c2011c3070db6008a00fc54310c5004618380fd0afe15b436f8023072e0e6c0088399091638f432f801f0a7e150c53e89571f923c4c317869700de07a47ac401f80460c1c2458e3d0cbe03f42bf856d0dbe15ec00f88a1022201bc3af81df0c723f2478981f11fed0e660088399090a1f6c4504485860e008c2bd856d0a7e29f42418635022240721ccc30700460e642ba88570e9a12122bac011060e15fc2b686df0af6228431981110eba21fc7fb44858e820c1a008c421090a179c00887db0ae900462b6857b0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287e5af8a1f16b921fe0358a6320fa21fa50fcb5b27e22d5250cc06b16a51fe68bd8cf08dd7287c66a42d1805a0b440f481f119010b4663981eb194903d607a886305a240f426b93e285a30b4432f92e085a3021424886eb05a2105429f94af21d249545ce869f0d261a6450b901f1486027451581be8dd710542488503204e0f0c9778a190a221032229c6a3088629d207cc0cf1a4503de37687150a9613ec07b40f5949a460c5248453148609e44a48491230613f49ea895520a6451c4a586eb128a127c29c83c10ff203e407a920288a7114c526d18312a5245e95a891688a72924431875f27aa29344aa87150dda4d3c703845312912936431875f1497451c4a24a4990c61d7c4a84a4780be0092521d183063a460c9f1850309fe0c2c371807b26062d346a24a41a8be285a51fc3d907c234540f68cf894772f0c51d8e3503f23b9a51dc1ed03e239b251ac3371ba128ce5198c3f189a07dc6224a33946607cc0fc8c80946732940fa8c729463384c0168ca503de3112517cd551ae61ca46b74a2996d611ec5ae4a19a8261a64810446194321182511c06d236d2886245865f04a2384250fc1f319a526f64de8f42853731ac31f829b1195287650f8a21143a33c2510c1f503ee33da50fcd2b19fe07cc6a749bd83f239324ddc9bb08f626f250ec1f91a45286626b913c840f10b410341cf8bf201fc0e74a17810a01640124a158052260a509cc7d18fe14ca22ac6bf08aa1ada508cd3309091f9e0d6896086170c2c3f34a0f8f2225f2506c54311950b46a4a804f05a103c679086751e49036607880d894171b3c3934a0999fa063467a49fb8df650ea0bfc17f1a5112e625c86e293f303f42a887651871143e28789f91bce0adc6f849f9856a40aa4fbce931c3a0b347f949e39c8637941668f1293c31b2454d49c39cae37cc1668f589373016490249b79cd618d40c48e46936b1bc43c649b18aa64aea4d5c9ab1b9e3a341628e68935726ac70c82c31c0526ae16082cd1f1d20be78e8df2900b00cc03a457b8af639944028f7a8c6b063c73542b98c6a3a3472e82b91b9d18d631a8f71056a386240dce8f1fce0b3470d4805859a37fa31ac2b7059a37e2052c0a504490ca61c183b504260ca41c189b08653084c14183030506045c08e85530042084c31a903b09b6138427584ed06d60ca441790030f8a026c402861b12ca03f419d92d91789201607e8b888c6b084c04286350ef600ec018827912e20d8c14188051356206c9d1816690370d8c40d49ab842618d4042877b00760d8c14183171a1518d631a836304f22014010809b06d622c4a3687790506084c40d828101fa2dec07080fd067613dc5c48bbd1715201610989ab152a084c4028383042626c61818367051120160da86b105060c0c1b1863518d2201470449ab81fa2534141898b0c2e261a4d2c0a923a51bd685085a509090b7e37a85b305bd267e08c8df293330464710499781b600924cac0e50942224c112805b0f89264e2c385b302fa17624c8c60703c1263e2d390c8931b181c0ef48c78b4e25ea345c111118e0e4a344c8a3024919b6345866d0d061a224c2ca2b088d260e2c583d90b6250624c0c0fd0ec9230e21f94b488b3129ca2f84590f8907960f288c292ff07948a548b983ca22e2154c1e505510cae0f2832a92f70794822486183ca42ba1d9c1e510c10a060f28280813f079404f434983ca0eca037c1e506910046008806e827704ec0374979a21a01ba088c11100dd0bc60f282f092ef07948cc44d583ca13524bac1e5210125ce0f293de92e30794641496f83ca25ca4b6c1e5133d0f460f283d0905b0794416496b83ca3782207c1e5081d034e0f280d283ab0754037465383ca194a314c62900dd25a60f2922a92cf07948774963a39601ba4b0c1e521b125760f2915692b7079489c47d783ca1f5a4a1c1e5211124fe0f2940a927b0794871493b83ca377249cc1e5227524de0f290f4926b0794956492f83ca30aa2edc1e50bb510b60f2842c925b07944d548a5914a01ba495c1e52809249e0f28a5e92470794509492183ca405248fc1e51a09246e0f290a692330794a25491583ca282a479c1e511e5244e0f29480921b4804037474983ca1d22484c1e526e1241e0f29450920b0794a20490383ca50da480c1e514fd23fe0f29462898b079426248fb83ca459a47cc1e5209523d60f2934491e307946af48eb83ca4bfa473c1e5255123960f28c4a91c7079483d48d5a51601ba464c1e5249521f60f28f1890e3079462d484583ca48da3c0c1e50f0120fe0f2916e905f079451447ab83ca4532031c1e500c51e0e0f290968e17079482d464583ca418a31cc1e520bd18de0f287aa8c5f079481b462d83ca400210dc21b00dd0846108806e8c4f0794843421d843a01ba10bc21700dd0816102806e84130824037420f841e01ba109c21300dd085610a806e8417082c0374099813201ba103c20700dd080e101806e83ff07fc0374201840201ba0e9c1d300dd04b60f2812c850b0794142428783ca0a1a0edc1e503b50a260f28288899b189c037427f84fe01ba13ac27500dd1326317806e890b079431c41e183ca07820efc1e503bd0fb6809806e869718b4037430d83ca20fa181c1e5069509c6138806e83a30744037430191ba0444037830106062ff44c78bff178e) (ReplayFast.packedGroup 6 0xf5e1eb83870e251cfe67e81ed1a311c4e1eb83891bae1c4c08c8039022223c487d46338ff207cc319473198a607cc645471382220f5c6eb87130f6a218449089ed05c20a82389c38107ad18ce42c8cf087af375c08888610e7e0f5c19dc33b1065176e01681e918f10f5e1eb8345022221846eb811914ca1ed415144e78fda26120fec713274607f2149c19110d907f61c5811103fa21a438988d3187a0a4c1d0c5a32156468c849886085270e2c08881fd10d20a4c35488730d461d7c38985a30bb6234c61e851d0a62079439f8421088618941d08731249a043427386331cfa39d44e9849e8e7f168c508811085270e2c08881fd10d21c4c2d7843f10e6110c47d85fd12e60a4c2ed88d3187a079448990d721a6403c92689870e5b1a1c33d88cd1e6607b47294713871604440fe88d3187a21a41c486cf822220cc465811b03ca1b3ca3c44e782d24934319814b248a44fc0298712867751e44654293888a16ba0fec111071621a41c787110eb61a8c1a280fd0676183c4c589890db21cb442987a901fa262c4c486d900420cec08b811909ce07f414984538136218a149c3d710c20a8c53241fd8c1e26744748137052607f4029845289cf006c00684a70ef618ac312873f14ca036c9ad84e721251cfe8418a0b21261d0439f81e718dd21a61c58385043d218e04b802490b71ddc0628604909f35a46a681f11a31210633d8a148c2325c42a08610905b15a43c5481988d60a3c81285d0901b237423e89d88ffb0f2c05784628feb180486447f18eba0c023f5c9070a651f6627084dd094e291a26bc4d709b6017a302cd7f11b207e4302477790321ddc0f881f91c711dde78281ed1d151bae67781f119fd18163028d7e8bab0d0c4c545398baa46c426b80fd296a45242a0806d0222125c29c85af043d14e6088853910ae094c12894608bab01b408880fd0b5e087c47880890a8200f401c90d715aa078429a8389022216bc10f88f1007220ca2afcf0d1f7e07b474a4539926a043429c44d5848a4152198c2390f7105864808ac303b503e608880fd0f7101b608880fd01ea1d7c036839304f615048d894b50d5a03e40b0839885e3216c47e41618a720cc426a40f98ebe03f40368a79072501b63ec92c3059e157c3af80f501fa03e46b194b50eee0584178827b0d661fc405c88ef122e01b42ea8cde85e3044417886eb04d201b42ea8d290d4a257450e46eb859e23ba178c2f100d628ba178c2cf0c1e0bc403689cd13921b5c96342f182220d0c6aa41618ebe4b0c1678777296a358c07c87d90abe03d408880fd0fd61fc44ed8a2f0d4a0bc46aa834112660d3c1a680b902c22a4c3758807134d1fc635689db145d1fae07c855f12bd1f7e6bc80bd19e11f6696186e28f6f194c08841db9202241483481da8f6b006c006877a8c7718ec87d4749822223d42f5471583da361a335c0ed2262009231dcdd70a1918d60c48c528c23220c08f44af895e457c6f1454b91a6375c1684539823e00e447844f592e244fa279c1311481114e2298a08893f19ec4c142a985520822248c27f12f111b6908821e88a7098431a4427905a0442212c11111a9104e3678a34865704c450b41d5899a0752101c32b04050f8e01d880c87af248410e43d38e9204421d0c1350d92160a16fc309109d05360f5814c85bb05dc563429983722fe214bc39f0fb21fac21289a2852b11c41cf84f3017e19ac816413b8fe21f7c1cf85372789041628d9162820700841eb8224800f001c07cc54101ea03f4088875f157e2462003c007172603e40818b7f277a2e52081c007228e2d6c07a8b690e2a03e45bf905309162dd451e8a8d06da0d9c57187bb164103e607a800716d214ec8a38b5b115e399c1a3803901ba12a4257839f07721fc43ef9491205a02545ba8225091602b4a4a806b1aad001e1a380dd01f204ec9f8834701ba03e409d910f0fd6127c8a380f5000e2db45a88a2506e22d841f18ad8800f451c07a8347007203e409d84a907721b5c003810308f60e7c0828b7909161b8c7e64105a28e03d41a3803901f204ec25483b90eb2289450c80191ab9040e5af8a2516a5001e1a380dd0276443c817883b0fea0a643f587b50dae14e427a849f228e11c4236841323562d7c44d8899240e0e841b583710c222c5c56b8717061203a437782dd25be1ff408182df052e0a54082800682770d1c06e914701ea03f464a83d309fe414c91a846b09161ad43ac802116f22db45af86d9061e13f403584130a761edc420884f0fa202544e38ae7073a26541b6836325a204ec81943d3868e03748a380f5170625945aa8a2506e60dc427c8b6f150e2b74227806b061203a499e87e481f303d407c83d30dda2dac5c0905309162ddc9628a8f06da0d9c572932316450f4e5cb93bd170103e68a380f509ea03e45ae8b9716d6289429b839f0c762dda07cd14716ba1bb41a380dd228e03d45148b6b0a6e12bc1cf842681eb12449ea80f5230603e43e4845320a60d1c04e8343172e2e4c2a586ed07a62b941b1942287a72e045c980dd061203a498183d288a7414c5ae8b5b16be2d54434834681f31f24248905327aa03d48c180fd068e006406e8a1f00d6352c07c80fd01ea14fc3e493d523060064431849120a60d1c06e8a1f00d6352c229809d1cb64f8c269854d0d6221fc12288f3125d)) (q (ReplayFast.packedGroup 6 0x6c00683730e9a02dc9ac918b0912141222cc3030dc611642a1450584fe1ae222cc0d9060608743f08021040603f41b8903b216e0a7c14e83730e961d34372856b00360034a2f814710a2141422c873a8ebb2c7c5c784b316f91cee10986b88e2335049308cf48b031e1c0df42ab855607ac6ed450f802a0db459a810e883f06cc142406d8eba01b2154d08318d1080e10183850b020aa471f8711234634cc371854501fa1d942a8802101fa045c04c8119012a0274299841f129a421415cc8b104490aa610183850b020aa407e876b0d5e085c08c82b9019e143a2a1c2170a851c4608c859d0b420e1410180fd14ca4a043b5850f0d5e033c15c45818b022bc408c8117070a080c07e8e3f05520c0c4fc876507420d9418b886a8b032bc4101811914ca0e1407e83030eca0e3e1b28316864b04342a388ac85530e144374203a0ea0c941c783451876160410181190e760aa22c0c3250e220e2c1c7811120ea2bc42c0432590d20c94181487d8d6206d4470486f81fa4fa2434c86910db0b8418b4869a0ea260400f80fd27d21dac3578119076a0dc480382171356033c434473b8e76325c62882c118691cee39d82c3059a30c239dc73b1851160608c858090d3391c4378de88b0316046e242ab855645ca2c0c58118c91c461c786a30e21216e685829f14c91f6635893d68f6f0b8493d47a1809a1daa3a9c293136d0aae3a982c505563c6a3a9cdf1055a379a2ccc36920ed165e128810e850b0a1402688e08653046419442bf8b2e16647e942b7856e33dc68082b319e50ade15b8d37059234c215bc2af056e354a0bac175057e0ab478b417582ea3c7a38ec12f0266087a22ec43f0b5d07ce22e89bd03ee07cc74547138f422dcc23f8b528013151400480e504f51c36054933500491bae04a89948c23025c449427ba73e047a026c9df009909e66d684231b4d09d6054841c826f00ec4bb404d84f604dc026836d129904de09b827504f609e407a8971000e44fc37586b50d561ac4386863f0f3e23c4510803d08121842386c06911bd1bae13c827501ea25c489f8541026e09ec88594b50d5a08e45a6863f94c61bac0fc81ed1a351846235807b13761844511847516c118465a8847116a50cc63a08958846f32bc62981f91999013611c8331009a09ec803813704ea09e41488a3a809b013409b82750d56169c3088236866309ec8f743159a660c5431f404d809a0cc435a8239048a09d413c812d026e216a348c0c50eed0cc613a804d04f204b409b83308cc710ec550404d84f609e418a86110d4e1aac09b827504f204b402682379f123bac0f68e72809b09d413c812d0d5a1aac1108673047608dc300848508863e347c88da51d663e5c0268e728c6f39dc35a8e808abf2b3c2af461184f6401a09bc13704f609e418545eb9d2638bc0be8d02826f09e413d82750c2218dc33180fd0eca39cc09b85ea8cc709e413d8275062a0d84181463784f204fa308c27504f60da418145eb81fa26fa0c8c17b032233b22e5c38b1211135e7db89fd1f49077608880fd0c2101b60ee838700d907760ee835902ce03f41a9835d0bd50d6601d871283bb01b41c3806d022207743db803b054f0b3c1f341dd8ad2059c07e8857043d01b63ec806d01fa15a40ee8167054e1ee408842a7807601b491a835906ba059c07e856903ba0d4c1af81110a8252d4153877b0f6a042c8f842a78b4216ac08884830c6e044407e84d70e1a1c747ba81f105660a9c77444d78172106c6d98dc30566367a0eec35302220d740ee416791860f5a036c02102ce03d41eb835d144a01b41a9835f022203f420d80b9126a18148d888690725059e07e839302ce14fc33184d70d222a542e5912a89af1d4c26b471da8363fdc3828fec89af059c3318111123e054c29f835f0aa20d74895855d050e266c0c984d70076220c491466382ce14fc436811101fa157421f87b882cf46c426984db0a0613fc43e871d02220d741ac94b50aa2125c4b8883f050e198c0b383ef03811c7607e83530eae0d6438e86df0c7d21f643491b090db0d4c088887d06ba25ba434c4d3022215443488a950076172c3bd85410ea6400a431c343284509f613e8df490c33cac6918f2f13fa3a9a42ccb5d067e2c5a303c46d0bf7181c2fd821e90a701ec05c934f169a33623ecc4d92361145e027802482a7214c28b84a524de0d1461d931b02a61f646eb861290a7083c488803b0942129c0738517041e2a5401d8dd70942027c83e8a370fb2131465a8cc1183230141ef8b5a8fb30ca409f4517841e069c28b813f0a5624ac08f47a98a5614a419c823902a105362c385b302991d8625083bf05a1177e2678024813f027c515809f0942027451c45278f52333228fc0950049027e26e84d302a6027c54a820f1222102a0ccc4a701cd027e6eb803b10a604bc28f84a109ba138428b84d3033204444a182910f160b3c2d0840b09464f3c016854b15aa40ec3b080fd013e2594309861b131506666eb803b10a604bc2948527094a137426988590816101ca2d85e50b42177c0cc878b040a18343ec90f908b60d1c12e80b88fb302543ec485990a6216410b8a3690b34f3c09784a309c2152c81d83b490a704bc25384d3013a00ec148878b0b424d7c4314761981207ac3b047a983ee322a3a0c83301ae232a389c6270221) (ReplayFast.packedGroup 6 0x250c1068dd70726044408c82810f5d0e4e104808f1e263fdc0f58f58870b04441c2838306310e16180808f06ff0dfc2d1811905510dfe04786da86034f641808111071a0c641eb843f0232023c1bf838503ce033c7474385811e270c90d882e86ff0c049ec8111071a0c6408b81190412023c0168c710742278a18cc209011e3b8c18c8f6286030c044f080fd011e4f64018811900420d5c4a681b3210a20bc1c080c306fd0e0601880850a2d0c0608c93d906010dfe047850886af008407e894d26b222f21aad21b18d10d360299232864f08cc85e844b140e158a18cc209011e3b8c8848bbe8603023c2bd886d1c1109ee13d8ff11fda19e47a742fd82222532104c20905fa0c9c18142fd868a046484689350ad215e4699878b07020d5442d42cf8222008407e801f0132046404a894d044a0cac5599084856334e415a8cea84f751747aa86750d063d5a01fc03f056109de79691251e6507766f78deb03f2371a0b3c43b007a23c2096c095112609ea07cc62d03bd03562d187f48127024c08880d5067a0d0c07c831906ae0d344a040f982ce0772049c09300c648d407e82cf01f21b8c46540f981fa018c91a82cf0a821b9436481dc81270444049878a81ab018c04981110f16035409680f883bb0444049878b00c603f44658833007227a20b3c0630f2d04b604483d300c648d408886e301261e2c07e857906760e1c03192350126044407e8393059e04b406a821f01120f4c2b885fb02ce1adc35d84930bd9059e07e85fb00da0444180938d0c46517479b40d580c6059a049c0630222024c32981dd12560b3c01f806d070a0c0407e85ab0b4e16842b485670a9a275c1c984a701aa09dc3348ff9296a1ed48e6938306a247f20eec09300420bf401d81dc85fb01b407e80930222194c2b580210a7e44ac26c803b0dca0d1c56a829111121a2c16782fd04ee0dfa1c2c0fd012604443298111257e0a42049c09307ae00842b3856b070a018c29f811108ba1572049c54101fa49bc07e854d01260e621c4d19119f50e1645483d686bf3f8c7ef86831e910a9e4478341116508be031876483fb18e43f5418b95861faa0c2cc4f1466103a049c56907a60244049811102c22b0c299835d2705018e1c4806282f333246618c7d0cea32120bac0350989018e0ba806302f200d408888b70c4d05e60ba808f071607f442b860b0c1204445198c4f08b222d413e406382ea023c0fe838b045e04445198c4f00c600e4478811b022a109c299860910ad018e031808f045e11640bc827d244a0b3a0bcc08f045e11640ba89ed070a0442031c175011e0e2c117806306b60d443a44063871205d404781fd071608bc0888a1d10ae018c3af938d0c461d4c1f285390f9217c2031c08f071607f4117817502222874474818b030a07e40fb8e4702f2389c03187de830b06140c090fc830b3c8c0c28e5080c70444497834d00c508be0888175105a215a111cc1903ee30420bac223011e0e2c1c4817506ae0d6c0fe821f022208bc1488af1038508be10f803b0e3a0e5c2b3878a84531abc24d422382ea0e2c04781fd043e144c00c811103fa0e2c047821f11ce0e240ba835107d20d5c1af835b020e00ec38e845f021e08940928223012e136c275822903ee07c41538d871d3e08d476b822f0d3a28ac202422f871604447ff82a51d920b542f342298716023c0ba83e9044607f4088822f03d236341148ea288bf00ec09b946d0a8e105424084e6845f05d41c5808f03fa0fa41ad821f0076044476a8eab045e08c46ca8f51026e51b42c4845f0a8e139a1acced103e23cb20bac08f07160e240ba81fd06b20442153c38b02220a9c0f88eca8a971b3c2a543599312087c01d84c515e214f2153c111011e3e0c3ea87e282eb07f41c5808f043e0444153865302ea0b3c49542ab83d2346a0bac1fd0716023c10f803b054e0aac08887810716023c088875f0fe209ac0ba854a85570444313856b28f10a9e2a0838b011e07f410f811f054e0d642b59050854f023c0fe838b043e00ec38e81dd02221f84153821f00761c740ee81110fc21b8c15548518e1222ec0fb81f10d023b42384c8510d0a1c22428cfad0d063cb2426c0cf1e611fce7988fb70cfa3efa29ec53d0d9e1fcc43388c08fc3414c21d87d68a9750942a58f528d9f50940fb81e91e1d152e0f88ed883fb32441eb843f086a1114221838b0222023c04d81fd0aa6041c2a5835109ce11cc849838906be4d8436741fd9922375c0fe473b8a8e255a37bc05920a90cde83b83372125116622c83d70a8e116464883d7087e110c37b838b0222023c61e81fd11a611cc1a8835f1416424a37bc111066a041c0fe43358a621494295851d066a24e2372d051023e035c8f845058a0a4de2309c721120d150e16582cd1cf5141642681f903ea3cd222cc38b011e087c1968458831711bc0c591c888b30e2c047821f02221d244bf857906aa0a7a1c2cd3312fd0aae1558612811f0e1404783b4853b00d43f6421d8a9e490a047c08f062e03f41b88764840717dc16e419180420292047c0fd011e1d9206cd24f030e0642047c0d902321f842a281070942154c010820301fa1bdc3a3837306d61d3480183030dca087404c8213044a228c35c808f13fe417424a40d986d61f84371830308b2150c1b8821d0406036414e903b002a))) (q (q (ReplayFast.packedGroup 6 0x353c2258b0f1f6e04ac339804d0c960d342da8eba8257007c1a78d4f039e08047798dad217a1e943e08b0f1f6e06dc3d18773068a00c473d8ca519520a2c7e1812b0b824a7c98f83f308060bbc86588808257007c6d68ca519523aec93c816d1f0604ac4d787d90b7a321a0e7c01f0c7a0d3c6a7834504c236b473d8ca3194e0a1420f81cf02d206740db8f831f5e141c75d8fb724ae012411a858d0be617e4a5092651de607ec27c870307aa05444bf87a70eea013416b83611251073e00f834f1a9e36b473d812711ca0a1420f8fb702d206747c1858d0b623aec93c879921220cbc4b687b512e23bcc41585f9039e3e9418f83950ffe1b0415192ca865f007c7c18e7b194a32a4218888105824b2c70780d70d920a8c19788b4869f018400f8dad017a353a1a2c01f06510cee142832987163f0a18cd2791d7507861b481e0860f007c0c781811f6e238c73d43038d2e1aac3ab4301803e30f446981e4859f007c25288d3026618042c142c5803e1e041628c3d11a60c0c1678300860717f42ff88b48603007c3c082c511a630f42d18485086a22d436380210b050b3e2b990aa858b303430085a301aa121421a8445058a166407a822e858b422c00f897f022a04cc3c092b911390ab600f8e8f1f6a07b47834213939e2762104c01f0afd06ee00f876721f5058600f8a011b21046600f88c90f7100a600f803b1bae250c1f38af10c4e28ac0b48fbb1f6e15a42c28fa3023224440c9801f1a9a3ae401480bd1b5500a600f802901963eb40b087cd072a25dc3c183d108423bc47dc83a70bee1b544074161803e011c3ce80bd1b561e0c1e88ef124ee3ee208cc01f15e204647d680cf1e5d046600f8af11bae3edc79781eb1de2022401d88eb12863eec64f8ca10ef6151c08689230e42104c7b2801f1e5e03246a682ad0fce3e02040c5b301021762037c0630ed500661048161023201bc02682850d621ad400580970136151c00c813302a224d4480862f0ad204344ab8e010eca15440c58d85094e177c1de4019803e046403786b5009a1ddc00c80d9803e032c062863f28da181200cc01f023201bc34f86b50eee002c04b804d082a52f4a24801f0196006431f400b803e01bc005935712ee181408c86b50d21002e00f806f02321ad40268031001624d410987768017007c104806f007220cc4f68031001625c408c86b5009a05843b2855106d602cc0dd8c1501b106ee00f87770c7e0304302406f803e04640b08209043e313c519876500de036600f810d0112184c196836911f2046c4f6406f803e087c0448209023205843b286131466313c38e863900de22d44f681bb01b10466162816104122c2400f82c5059e087c0448a33189e082412882530d7604640868333065a47344f680390ef5046600f8089120e18e415488b510661edc0878118859f0134162c281126a0cb415442b1803e4aca154c01f15fd085e19689ec82c30584a5b80f50a8205848859235233e153410b804d05620aa44b28281011223c4186803909550ac600f85410a9a013415887770aae0224269830c8563007c00380f512e2013482a85410a9a122c48b86050112309c18642a98a8205842a6861b042e01341408089199a0c32140c01f0f71085e00f80f50f6a087c044828111e1058600f8007041203d4154821712a6292c30d83cf00d6058441f86b51439058600f85410a9a07cc3bb8cbf009a0582154c0f50412251a10bc209000e11ec5254209803e085c0448209189e28cc15488f10a8e103c1588115069e07f2158c01f042e0aa447882090a8e28cc627808913da0ac44bf81fd0af24142158c2170552339c47842a9803e085c044800d050300e4419811913d908261048217803e0e6a109c0cb0c7d08364328d6111d1047e00f811e841301340a88579070e007c19d41bb802a003444487b4827f1474295810d03b5047674d81f91fe90466170832d01b30a942bc81e0811f03640474117936e1c42047d24f011e341c67a408f8312233a00fc01f0222023c08c82810f5e04fa047c117003e023c08c8e0904120e3406489c2822f007c088808f0376046408e8117041a0e3418c83d70b46368490d843518724dfa106c01f023204440478c6924360c641c1801e83771b4c00f813f0221007e08c82c5042e007a07ec3df1e15007e1628213003e023c07e81bb0192340a0ddc0fd059e08340dd40fd859e03f40dd808f13c220ba106c0fd003e023c4f080c9056106ee00f808f23c903f6154830301f904fe0478943027e375c106839281fb0aa400f8021011e03f41098217022e45dc7048c69140625340088125156606ec4df42cf859e0b1410b42cf858a1b4c04782130232270c0648208858b0c0c154c119068a007c04782a906c60c5c803934885530d141da420d86523fda104c01f011e340c67582cd1ae5007e08c808f041a0c047048c690412084c0188385003e41ac00a808f06ae01dc16783ed055108261068385058a0c641428329041a0b14104808f1d320b044cc42c582320834180808f0589082610683010412023c7758e7303de0dfc7ce42c586aa3822106c3010412023c10b820d1bae0c1c10b8dd7041a250c1c982c507320e5c106808f133d0e6610b8dd7041a250c1c982c5011e26621cbc2171bae08344a18393058a082404781eb023237921c2c111070a) (ReplayFast.packedGroup 6 0x196c0409427011a0a0c13f801911fe1ed408087b90c0a529c20e8031003e1ddc060863e820315440448151120203fe317813f0aed023600f806d0102023410f808901fe0d4c1b5894c81ff196c0f190950c12518423284e907961d5c35781bf038a0ba41e4408d803e087c04494270c62196c018896d01fe078c046946081ff007c088821f0e3a0e3c0ea83650cb618c424889fb065a2834370857328ae1abc233808d879601da040c01f010a020413f871d043e023407f836b192503fe080827f01fe06fa080c36b04b103fe0ea80850cb615442ee85e10ff61bec2c186af06d6129482a94af065a048c1e585190da213bc25c890c811b007c040827f043e0444042865b107a425404685110dee52bc0df86af1615023600f808104fe087ca2c9095107a007c1b8857904fe1c742a88099020e22c46c284a70a6a22d414f89ec8103007c32d844902d21cdc339802b0102240c2af821f0f7217d435a86b10eee0bc42d88647104e20543f483cf07c218fc018918a8103021432d872106d643a43bd810d096101fe115877c80db007c2a093b50eb2001c512806d01ea00ac4a989470c3614ec0408f371292251414a807e8103007c026827f10a501fe91a894a806b018c3b1402b803e00d4798842f003e01fc01a8f3100563efc22d80c904ba51b46a7407f803e0c6401ac01f065200d201bc1a7006d01f60848024806b007c0158fbf006a01f46d680c51f5e1a84123828880fb007c01a802b1f7e01f448a4035803e00ac7df803500fb1a7c7e14035803e00d475d802b1f7e01f46a7807f1f5e03146d6820f04920a2c0d9823280ff007c1078e7b00563efc09e8ef300fe36b4040807b003e10041fc8fb710ea3e92040c01f1cf605a40d9933f1f061e3444082c10272383c7d283f918c501fe027824908b62cd203ec01f00563efc6528ca9019602f47d78dad0d42027487c8e2d00fa452201ac01f00563efc5228d4f006a29cc0a24035803e00ac7df8a451892353a015c01f00563ebc01a808d0196353a01ac01f1e62167c015c01f0056353c08980c91e6100ae00f81131e6210bc31e802b00fe044401a812f0702021409b918b2826499c1ad945e80ff00ac01a807f2316007c089863d005604ac0d887f31f6e03fc75d807f1e62048477982270bf204041e783f9010104ae00f80ff1d7601fc02781131e62048477982270bf200ac01a81010c7a0b6472c83cf07f23edc3f980819f4a162c04082dd084204da07fc513005501fe00f811302423bcc01580351e6204046d6807f02563aec0cb931d195a0f3c1fc8fb71f4a162c93f881120f224ec07f412b803e36b47988ef30bf20404015863d029216d4a23825f1bfa1e743e788e7100606b47db8f83032a250c7e041218056081400f802b006a044c79888e71f6e04840d681971f063aec0958dad02da3f040ca88110eda053c7b3832d125d05b60ba802a8257007c01588210f3a200c0ca84c51f8104864b0802a8227007c015812103fe04ac6a781a9022504ae1a2801f00560484095823b028b02f46d6412b83fe007c1304121803e3bcc00f802b02420cec1074121803e00ac01d808d1a9e06ac0c98ebb0462007c05e8dad010a083c3bd80790842135a046c02b03520232080c10102d202340154101803e05a40158f310202353c0c783071f6e08144b14101803e00ac79881011b5a05a4289807b1d7605dc7db840102d9044e1a282848203007c0158169011a3cc408981011f6d044e00f818d02ee3e0c0af8eba82030514015408d868a00de142820e8057007c73d812b006e00ac0468d4f009e007c0b48ca5195239647db8171030e069475d408d803e06240c0816f054500ae00f802b043e00dc0958ca51952040408981211d76023404c832a811b1e1c22b86f71a7e023408d9084824300ac0808113003e3cc411581110256087c01b8ca5195203246a7851128da115c04685411511044e00f802b043e09440954101803e04ac015821f04a2007c0958037010a087c7988ca51952240c31788b920aa044c8e6896d0192353a046c08d02422b0c3c4402b803e07ec0158d4f006e39ec14c8111039e08043c68ef30de23aec16b819b003e3e0c0808d4e85af007c8218fc28533007c1a2826192123f0a0fdc245025501e621d803d12ed00ae00f812b0466007c1a28037025639eca3981b3083e383c01580790ce60a2c120823b1d763bcc37893890f1a42d47db4079803e39ec09594731c1e00ac1a2841f006e01e41e784011f6e16342d88afc80f306cc97a4037803e04ac73d863d1f5e07ec6a7804f04c20b5c197834528e606cc14c841f1c1e3edc283802b0b1a16c485a8795100617641e783d900f200dc7d2432f803e0c664268fae85af05a4a464299803e51cc7078ca5195200c414c8fc30d62432c2a18fc085473cc47db90bb1d75098600f812b03f6353c119cf83003e39ec96582c10042383c06b838083f7007c62441cf803e38a409c8fb720723e920d2c3f11f0505b60638fae8257007c095842f1e6104ae00f8dad1cf63294654834f1a9e00c40e782011de642f43d187910ee604ac7d7816d046607ec75d81a5263e0fc47db83f91f0616347d28187005e3fea119c01f02d2067418c41fb803e49e40b893891f6d05b600f86b51f8504ae00f81cf1b5a080477990bd0f4a1f0411985f9069e)) (q (ReplayFast.packedGroup 6 0x1fe00f867327d21a7ca53828502de007c142816b00fe354466c8d4b064e065203fc01f050a06247148795100601fc6d78da907c21fa203fc01f00fe03047d8407f850a38a43c688010bea16c432480a30c8d012600f80028003007c00080c70202020403687370ce6012403f869f0eb6529c0b680831b063af475b832704023a82041c551251e058c37e85670ae6172400f805305f20ba4179827d141a4a4482e86de80ff007c75f928f00a60ba4179880504f9012600f81010002031c0408049011a360a024c01f251e43441b2846c8003007c06381010e6e19cc0158123010603fc08c814f000201240618f328003007c6d78d910bea16d403f822b0001046600f810101fe0444063865b0c0e0dac9a788da8107007c0a480c702021cdc339802b028a05c46d980831f7a04642d9813d22423be20b8c01f028a031c080808100da1cdc339802b0d3e1d6ca53816d02d616cc0b88daf0402448477a4171803e01241008d89046226b20a7c01f1af6012473e4123824605140a7869f003e01b40a2814f018e040404087370ce605b408894a702d605c40b7c6371af639f4193819682d7007c6d58fb91f5a0c9c1008ef0829f007c0b74145803e031c08080810e6e19cc35886b30d363f1c6d98fb502da0c9c0c041238226051434c801f02260514357810101fe052406387370ce600ac0a78e4918ae3ccc79685930246108421188871e55053e00f816b0c4235ea0a2c01f225e3cda089c01f248a3cbc0b58e78818f007c0808081018e053c0a48145043e0214089812a828b0404063814f010205cc0a2801f02923a049d0817128e63ef470a82cd1f9241d4a344173803e052446286b10e9e3a020b7c1731d01053e00f80c7020202040a7821f010a044c09589ef0295053e0638101010205d40a2c01f0d6252340b788c4818f007c08080810056031c0a2816d0222053c0ba90430d6252340b78e2b1d7a3adc75c8d0907c20ffa0bac01f1d7e05be94a805906e213520b6c01f050a1d6c3dc83531269053e00f8145018e01b439b86730056053c0b7846b0d6a1acc31b8fc71aaa3ef42fa887907ba1e343ca84211002200c0b68c6d132505be00f814f028a031c39b86730056061c358816f02ea17d4022877d0462063c0cbc2011c6d063e00f85f50efa08c40c781958402344a0c7c01f0bea1df4118887907ba1e34400816d08e208047774187803e3f1c6aa92b10303080477c4175803e053c0a280c702021cdc339802b166a0804224816f02da209c4128773212207347778e371de23174689416f803e39f47d88fb918ba35420b6c5f502d9053e040948c828b007c0638101010200ac32d869f0d361a8412d8e8102323ef47da8ebf18ba2b82063c01f0202031c00f8101043e053c04280ff01021cdc339802b022605140b780b920aa112402281751e6603246a84175803e17d42da807f0c8e348c445882682df0dac00f8085043e04040f18371010203fc088831482db16d4323414f803e0214080821f0102053c089d46d19264bd454c8112829f053c94a837104b1053e00f8ea701923422063c65b018e181a0a2c01f0e6e19cc7408e4919ee011c03f8e7d0d3a075a03fc5f500fd04ae00f85ba824717d42da861f28061922080c06d06ba2c22040c01f0102013410f8251003e0204026821f0cba088439b802b049604042688f328203007c0b486730bea04046c88d7b1b0607d42da877d000319240008a0f104d040600f81690ce60124046c0c31d4d020e00f8fc71b663afc024c0491575020600f8081011a087c07f80830c0e0274548801f0e4215443a6832d195e22d4a3440c786d602e2041c01f0102023410f80c7028a1ae4080806d01fe022438e81690e6e19cc0158099013a12541e7812302560fe40a78083003e19bc00f85930bea16c43f48811102620043c7864924be08b20a7c01f1c923cbc1ff8d228257007c1e7802b025639247958f2f02721ecc3f4412b8186007c0958d7a828b51b42c0412b803e36ac6d38db110461b745544123803e05a47dc8f331cfa048ca36807107f236bc0128fa70e8204e40d0878d1d7a1db47b04123803e3ccc0df8d5109e602fc6d740c7803e0404036808d01fe087c38e808102d2154401585e5112e048c04e8a91295a031c6558fb11cfa3f147d388b508462f5403340c7803e179404680ff013a52b4040821f15221c7444b808902d21544339802b025605147958c991f4222d406389ed04f202e4a2f8371106d051600f85e5013a52b40a284231f66326c45a82cd1c19051600f8e77084639d2095c01f0bea04ac73f8c451cee39d42c788b513ba37345f9881e8257007c2c9861f103e1e444be813913a6326445a4123803e08a481c84951e6e3a047e38fab08420eea089c36b03c5040600f8081011a087c07f809d152202242a88d3303c61c8408685c681ff007c10f80890aa2006448080ff03bd023613f80190202007c13f8019050602040b4806d0aa21cdc339802b0f7228c434f94a70d62157c3bb82f10bea161c2d8808d0842044c31f83e110821fa440888010c8e112c30280b90ef2041c2a3812105b63bb43a3891a8243007c40b4113803e00ac2fa8169033a51b43029257102d023600f85b1005617d40b489270c0a112c92b8647104e20543f483cf07c20f649ba863f033a3ad2040c01f00da) (q (ReplayFast.packedGroup 6 0x26c405c8a2b269e1092043c1db0866021c21d8091009a14c4297852b0a3a26c4a248a2b01b214220edc091009a10cc09fc525027d0246219844103b61914221821f0876024432886b925f60ea429a80188883110c2c741db886614c429785250a56147422086250ca2183459484bb03b628ac01e843b03e6000c07a89b30212269225dc10d08651106219809108860786515821e812314c4292852b0a3a24fc04881e0854f000c15344339456110c00c8441086612ec08f44338886006421985a90d8e1b9a219c003088610cc21d803d0882380431b84dd094e128431c85770a7204cc0448019050a00948cd8071242d18e6250809f20f918de219844101ea14cc0018553129904b62a2812c8c67000c83646318dd641ba317c003169918b6578821e83ff000c14281fe8c4f102423246238f921192310c4152342119229fc00301ea14fa18bc003062d187e00183170361119630f800308ca2512248c341005511960018b5b08ca2d7c0018c9516b91196001854106e20dac56b8317162e124442c84648c3f000c5ab451f8132147a305c0030ed6012229fc53f2039182614c825907b60eea303c17704b91816a1982588307044c155818307c917ee354845c829304349c340bb81760bcc17481488bf325fc10f45978b2e02922f8c339059a05d22e4c5c90b8d179e76183df1d81178600188de8bbf089417e45d99106265a2eac24f043d172616482c71c45171e74e837f05963752196c32d13521fbc10f45c5821a0f9a24fc003129905c60018b8880ff01fc0a7c49f029e05c41bf414f829e350a24fc123029e3d52158c02f093d08de14082b1046e149e044840e86a335f40fc8db8828b171401541118a4e0c9a049cc8d067607dc6674063828a066a001c09300c6044400183510baa01222e2c1950cea0e2a13bc089105a077a00fc01f04ed16f600f8dca8b77007c428459f803e1c22111c01f0445061600f818483bb007c0ee4359803e0d622a5c01f0a9504b600f812c8b33007c3724009803e00222afc01f0abd141600f85048b1f007c38e458b803e1cb22c2c01f0f510cc600f83308b07007c4624581803e1d0215bc01f056d15fe00f87f88af7007c3194577803e28ca11bc01f046d15ce00f88608ac7007c3b0455d803e18da2adc01f10a5155e00f89ec8a87007c2fd453d803e20d229cc01f14610b4600f82d08a33007c4274517803e18fa289c01f145d144600f8a3a8287007c0a1450d803e287214dc01f05350bc600f82f08a13007c3bb4105803e0412283c01f0c7513e600f88d289e7007c29e44e9803e1efa0f9c01f03e5136600f855a89af007c4fa44d5803e188a011c01f0045134600f8f6c8693007c1a444b1803e210a255c01f0a19129600f8c6a88df007c237449b803e1eb2182c01f0609124600f8924890b007c5cd4471803e17120a5c01f029510de00f843688db007c87d4465803e30ca22fc01f10e5116600f926e8897007c283442f803e51a2213c01f265909f600f827c884b007c302441f803e3dca20ec01f1879106600f88be8827007c8ad43ff803e10921f9c01f189d0fc600f924c87db007c23643e9803e22221f3c01f0e450f9600f8e2a87bb007c75c43d7803e3ea21eac01f1b4d0f4e00f8f7c87a3007c7d543c9803e35221dec01f1dd90eee00f8f2a876b007c75a43a7803e3e821d0c01f1b510e6e00f8fa68733007c6554397803e3ec21c9c01f1e650e3e00f8d50871b007c7dc438b803e3f1a1c3c01f1b5d0e1600f8f848707007c75e437f803e3a021aec01f1cf90d6e00f8e3686af007c73a4355803e33da10fc01f043d0d4e00f8dea869f007c639434d803e31d21a2c01f19390cf600f8c9a8677007c6594339803e385219bc01f19c90cd600f8d30865f007c7064329803e3042193c01f195d0c6600f8c12862b007c78b4307803e3eb217cc01f1a990b6600f8f2e85af007c7c042c5803e354a155c01f1d4d0a8e00f8e488533007c7964295803e3ada141c01f1ced09e600f8d8284c3007c757425d803e342212dc01f1efd096600f8d228467007c6d5422d803e35ea114c01f0671089e00f8eee842f007c6c441fb803e3a820fac01f1de1078e00f8ef883af007c77b41d5803e3b320e7c01f1a25073600f8cd88363007c78f41a5803e34ea0cdc01f1b21065e00f8fb4832b007c7de418f803e3afa0c3c01f1f11060600f8d5482eb007c7e44173803e36ca091c01f1e6d000e00f811102de000c09180631d0243ec79b907702e307d40154123803e044400181230521000e00f838b0222000c0b7c343067a2d020b6c01f126a1ee20b5d13f291a005c112416382c60aac695416383e207dc688414f83ee1ce20a4c2c5141905166ca81f11b0d048e031868a8233007c7d68f0303da3a22080c419274903fe04b809b0149031e00f843f043d02ee00f82e905e609f2040c245021d01fe00f90fb20ee01fc47880390102168c10b408d800e1f0a040c01f21f601fc300848480ff007c2648b6321f641dc21a92b9088a01fc3158625026610fc040407f803e132487d92b9011a01fc051c335066d02069118080811b007c3988cae8103043444e407f803e211457f82c528d101b6036807f07b634740f48d2e80ff3cfc0f48f0080db3d240f48f06800301b401587370102031c00080490eb601fc041c01f0175) (ReplayFast.packedGroup 6 0x13433986b50d5a1a840ca8181031e00ac1c585b30b0e1d8413f81c1039a1fa4936881103c61db494282d50f5613420e6c3cf09d2000483f417d82fa01da0d8c0c104f208cc2c382db007a4d5c10b418384ba0e3c3cd8771039905f60be817b0d6a122c07a82ff079e41fc0e0830a82fb00dc07a817b05fe01342a08007221611940be907f0382156a0bec4e902f71ac40c086b10d6605ae0658196802700840098039004a035c041816b27fa05ec0be80bd1a3e0acc696417d82f6363c1598d9882f703240618ce10566335a0b5c08302d603240618cd3055e335a0b5c7df02d602f41578d1e82d70abc6c74013802602240428095227e0a440f38083017a032438a87de82bf1984234411382261a1433b83928227044c14c41318182085a089c679072d03ee3cd80c5039901ee0bd8131022603ec04c809502be01ec0b59147093d057e098817d022605ec07d809502be1ad402686b1041e135c2c181830f3603140e682e92529060e065828303120c1a0bec5e1000e1d820afc15f02ef1ee42f4415f81061abc0be80c905f2060c3b08471029605dc0af825c83070324003808d0bc20164303417d84b205f4249862e82fb0b6412c80830ec211c40a5817d02be0aaa07dc28509ea020c4bb81370072143406480fb03b905ee09880f5093e027404d8097050a021c0b5814104d21d820a0c2590776032c14c848f0d5e05ec2324131828204c404e82850f2e0964065829908760eec30587c908ca17bc0bdc3df05b104c60a08131022600ac01a8783013202540bd837103061e1c18d861f01920692098c131025e4e5c2c1875e831b1ce430a876483070a2c04080a482f7174c31f4141a27e014c0a0818302f60c7429e417b80f600c44f3816b093e1f2427a913f00a60504a468183041e06340bd831d0361063616c80c3046505ee0c6817b055506c616b81b102ee09820c1c18300f50f763e49053277d0f1633a838f017a0e1a095c2f9017a08ca089c12b0f7e044c041419b87be0eea089c7bf152644fc03d80530282044c0c1c4010806279c018816b227a127a0a0c9e7006205ac2f041138226060c1ee412b82821efc549948d02964a9c0954141a91a066c0a083bf088600f42d28a610bc212842a98107214505060cd8a93078a10fc304820b0e3e03241aa83c9039e04e43c680c926d205042c4825d0de20e3a38fc3c5087e1824105819b0f7e2a4c15183bb03aa04e43c693690282162415586f1072518260cd85ae878b1efc0cd860908ca10242cd83c5013a1e5c2f4c299019609621e2c60908ca102438f8407078a17a238fc503101a1c7c14c47bf850a0852304c6090f73033c064879a8337066c35587b9019e032ca4682588f73066c35586a905320324a46879a83371aac354819b019e030c1d0419b853203140cd47b787a6096c1ec82d68f670a6416c83d90775042e085803b021a23aa3d7c6790cea0b6231ec38f07360f7c1c643b584ba0ed41ef83dc8b7b0eec42a8f3c891710242de846480e301c4232447b806a48d2208c3c308c90a5e32e804883b7021c26440f78a06119206cc3470a82153425084ff246a1d1c3a59003132900de01b8077a28e119201bc037000e191201bc3cf006e03641e78007006e289424580f5013201dc8c581db20a60f2c31e8463082211ec3ab85390af618dc43b80f722ea43b414b4037891603d401b800708ca01ac3cf847b88f61d5a01bd2bd091603d41e18503278200f497b4003800600da0ddc0030375082600182088ebb000c3ae47a180061e8239ac0030e691eb6001887c8f53000c43147a7800623da389c0030e25156e001855a8617000c18547a58006529a3cec00311a11e5e00189c08f2b000c4ba47898006332a3c3c003200d1936001864c8ba7000c2e9471f80061c7a3c1c00325911de6001901c8eef000c5624775800627ca3b9c003293d1dae00189148ed3000c98147678006305a3b2c00311651d8e00188aa8ec3000c4df475f800621ea142c00305090a2e001828a8513000c144475b80062db23abc003128d1d4e0018b688e9f000c56c474980062d9a3a0c00316c91ce6001889e8e63000c5ba472d80062dba391c00316e51c7600189488e23000c56d470980062dc2381c00317051bde0018b1a8dd7000c56e46e780062dea372c00316fd1b7e0018b768db7000c5c746d180062e4a367c00316d51a6600189c48d23000c590468b80062b32337c003163919a6001888e863b000c18e465d80061da21bbc00306ed196e0018a8e8ca7000c541465180062a1a325c003151119260018a8a8c8f000c54646458006254231fc003129d18ee001891c8c6f000c4a5460d800624c22bfc003121515ee00189528a73000c4aa431b80060c6a1bec00306f90dd6001837486f3000c1bc453580062e52292c003171914760018b868977000c5be446780062e42220c003171510ce0018b24884f000c591437b80062c7a191c00315bd0c0e001805100ba0c8a0f3c57f0af60d540f381ce854f000c1bd41db80ee462c1e5846681b303d441f4091884e3f9a043c003086614c4297852b0a3a03d44d8894c800301340008433000614c4297852b0a3a26c4086837a800310cc0438443025e000408682a6810f02442198531010e169431286fb0605021e0ed80870cb6000c2198091009a14c4297852b0a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x30424580270282006409e802b0a2e0bc4090909906ae07bc1de4019804e011c093804d028600646998150824f011c01382390511034e0a18172808f011c0a180d30182049c0b983190652050c01382850b5e06d422281a5126e17f40f282c1066d049e023814301a603040138127091604c41428289036a067c11085af08420b040b34131808e0304093848b0b36050c09880cb068a0cf41d0832f010a00e43bd8445022a25a2098c0a102c1049e023843f028616ba023c0d30182009c01585170abe07bc1de81e30262172c09b8221050a05a41ca802b03de164c2fa81270482048402390990b6a49d417887990f5a1ffc28886c1058642a40eb4131805607bc01380c10a2e078c1de848b044e1ac4211813121760a2409082210519034e1aa835d01a604dc069817b004e1e54358828082f703041ab80d3005616441ad8355004e122c178846b07be19d493683e50aba08fc14440d381820d540a180d302e7117424540d38196034c141416b863e4e020b3c25b07a60e1414682608297166c4bd41438182009c35686a7091503ee0b48193034e06ac005814a8183009c0a18001051210ec060823b01f6058606580bd0741030651581430876030428b80cb0a11050e5158142829705ac0c34143807a25dc47880c10a2e04de05e8424821700ac225813d0a121a0417840e18a52148c29889688183009c22180c10b5e1ab43538a26818309cc2218027078e0f0c1f585af009a1aac59a8173032e03040c0407988161192013c177004e10fc03c845d004d034e21f86a50b5d01e63548142804f020c0a5802701c2042c069893d00f2060c2328177026e12343ce804880f305dc03c80828297009c070810b01a624f40bb817b00f210ec0b38161017e05f2085c34f0192088a070c027069a2bc4515817a81a7009c01580d30336020c0648af1055607540138137084205dc03c80e104620e4c2c4812281a7009c01d81770112059c9e784210a8e103c0858221021a248c30980e111c6168406985dd006a0604064812281c305ec2b940278a1a03240e3857707e6087c070814b06a6009c0bb82a307fa068c16685048347052c2e0859d1a7e17b40d1827c838f15dc1f9821f01c2052c1a9802702ee059c73781cc8297022408d8083049a0c32013c02b043e038438583930bea05dc0b383bb072a0a8c2c9850d004e049c044818309aa052c2d887e91022204c2b287c7155e0e8c36a84210a0a1ed43bd803906a60ad4160831507f611ba070c177043e059c0708465030602241f98577038e046c04182510619071e1518353056a0b3418a90750a090386155802b054605dc10f8167077602241e781c70ef600e486a835313e2038430c8eb105b2073615182cd0a0a0ad42ce8bb9062903860708964838f05dc247848d0c1506c629084e6833709640f581ce82f7122c0bd80c906520c640cd843d087e10c4015850d03d6073c561810b8112042c0fe419b8b5e05f6015850d03d64f3c0e7417b84d2122c06483290632060400586a9005614340f5803b039e23c4044840f049a020a0a6c48f08c9050e091818100fe02fc09b8172828308842e58289028225c435686a109d2063c1c5828108ca08d40448489016e05ca0a0c48f09d21192095c1410016050c10785fb00560a2409582470789050e0058141041e0a24110824907c601e401580290cea0e3c1c19099073505060bd808307c600ac2c480df8f5e0e4c341838c8017002c35a817b00161ad406f854d006e1554041808500f6001c04681c3062e1cac02d84591435037e00586b5010602140a080df087a10c40be80c906520c640e78205021614cc309822e81bf050400586b50d5200ac34e8673279e037c1e780c90299050600586b50d5200ac34e867304b20aac1c98141279e0754118814282831ad421d8140830709640cd82d882fb002c21d848f08ca0ed434e863d04561084354802b0d6a19cc0e38143030503360f580cc829b096412e82f9039e161c0f5820281bf119483f8495076a18f422485f5086e037c12c81cf04564a643e081eb11d9037e06f8abd046207520a1c5f5008e1df439b822e819b161c16e400b8016122c0a1803d010a05f46eb812f0b5a1ae4066907f1472489c280840d213613ac1e3810901c6517c06d88a10d92447a066c48b1bae00ac3398421010e08140c180cd05b20aac14c868f03a903360668295060e0534113418384b2097417c814d039d05f6005817b837e01ea005c69f0d56002c142802b02f60f3c0e6800b0056032c1428673052a0e5c18385870fd249b440982270f1e07fc43c855c82f7002c142809d02fa002c24583b90306211c0bd4183891605f41dc800b050a013434f820120a6084c3cd848514ad05f601e848a82f7084c0cb400b891609fc000800b007a41fc8d991510031002e245827f000205ec51c83bf26aa002a0bdc501081a138c26790ad09160ebc1d684a104fe000447f93570ef629844419003110a1bd48a3848b04fe05ec117828082f728ac13f416b809a19cc17f817b02fa122c0b5869f0d5600ac0ee82850002070451c907f23c214041e784cf042e249c0c181b101820e1a10bc79b052a0e5c18387e90b0e2044936876d044e49e47ad83a083bb05f40b5827f00f5073612e82f9071e1fa440886f10402073a0b5c16b030105f60be817b05fe) (ReplayFast.packedGroup 6 0x101423241cf880e11920e6c3af08c9072e2408464838f122423241bb87ee11920d3c3f908c906961d4846483470fac23241a18bca1192039c07308c9067e1d6846483370eac2324199876211920cbc3f508c9061e280846483070f1c232418181ce0d947fe41438286359a0bfc5eb0e7a06242a4417d8ce601ba0bdc8b1024905de249846482e7123423241678b3e00aa078cf9301e219e43418f9482c30b9c172415d917600ac16c81eb03e9027e47384dd013e00b4251846308ca05740f4871306790576295852918ee31e41ec8a1280db01b400141559a2e0f641f08d1482973c0c77e83db1a31006620484650296055400c8d2682ab0f641f08d24829710240a5846482a30f641ef879e82973d0469483db1e75052622f83f107b21ecc8ca8e4a828f10e4a064001809a0004480873a828b000c08c840908ca345c0f6838882873f7c1ef8fce81bf037c00141418876051a098cfed1ade0f7c7ea412b9e063f6c0f8830681a7000c069812b07b63a140f68efc82571cfc00140d3947e000a060c0030182146406983db03e23bf2094c3590831036e2438464819f074c00940cb888219bc3dd8322811b1f7c06480c319a501d603a80c9017a366203acce1018634b202dc5c70b9217c2023c0c9017a366a00dc04d27a5004e2be821f0036150c03a80470bfa4a8c28f84a70bfe004c02d808d0a66150424f80cb0afa15e410f801b0a8601d42fe92a30a3e129c2ff801300b6023404c88b5053e0992065c5710afa15e410f801b114a150c03a80470bfa4a8c28f84a70bfe004c02d8629011a14cc2a091b5103201bc05dcdbd01863d22046c5530aa20de203ac57900b6004c03a9249043e006c08a80990bfa17fc1ff88b51b0a066203ac01b0afa15c42bc821f0c5222942ff854300ea150404691b510321e7c4f280c91b25023603a808d0ae215f42bc821f003622942a0862901620a3c24c80ba811b01d42a0801b05f901d62bc8013023e0524009831704f9011e01892a31105006e10f85fd0ad215c416785ff083a22d402d80130a8615e42be801b054a011c1c0825f253a068413e404780b6150c023401b843e17f42ff85690ae20b3c20e88b50afa005400d800d07d21dea02dc10d06d2016c03a85410411016e086805b06d2087c1b385690ae215f42e2831f0be615e411088a5013202342a285410236298432e832d0c6e278c2e389c3039627ac06780c90f46206c4e5879118be49444fb40af81923d22046c5710afa15e42b485c500263ff44864075843e17f42ff85710ad20b3c20e853280b7087c2fe8547013a0c0408f401386c20dbc03a808d0026151c04e87790375004e10f808d0a8615f42d780950132004402d825f02ba0554009405b8afa023410f85af0022026404a85fd0bfe150c2bc805b2546128c1c09283110622d46c285d926720b8414d405b811a087c2d7809900ea15f41b785ff0a860db4057851f04ea016c05d8b99051e140c1ee40bb82ee087c2fe85ff0f3e032463d8c791c9a22d41638dec815f005493984612342197423285d100d6359a046c075043e150c2bc857d0ae2133445480bb011a117a023c7a9008d02363da80cb0702079a03ac21f00ea1334354846c80eb087c21f857d06de17f42ff854308ba48fc04a80990022023445a836d00ea097c05788830bb214cc17080db0a82178c62f940e81b744fc06d40af815e126424b80352291036e91f857d08ba004409585fd0bfe22d404c88830bb2361429987ef0a82197410640758afa087c22e80110132025491f854302aa036c03a408d8afa087c22e808d06de150c25384a10a3e0db495185e123760b848a08035085d02360468128825715c4866408d843e0dbc2a184cd011a02ee10f80bb04bd023610f843f12e202140468208825305a410f85430afa117491f80950132004403a80db02524a8c89f412982d215c4866880681b715e42be85fd0bfe05741958883094e361445a933901b60b8c14d40758022026412f815d00270bcc2ec80750025045e08b82931cd605fc67e412780de053a07dc21f011217e40ef8369045e053a073c10d0451037e68b81f115623f2a069cd6907b63f42060c3e107b235640f88d1480cb10242328cdd07c20f6466d402981be00aa013c5e71a1d006679c83df1e81000e07d860b0032009c0608a95091604c42d587d70052108424684650006050ca1781288053030400c87d701f600ec3da80e70281000e060802700322a540018285032603ec144822101a600ac0938131005216ac0958169076a01941ef8a530e0a0f5a07dc027003203ec14241318f160062095c0d30262009c00c80c1152a122c142819302d204ac0a2414381a600ac09880270032030454a8285032605a400183c9071e069417c82c5066e164421b86750e0a1654a0b85d68253034c0158131004e00640608a95050a064c0b4800307920e3c0d2825d05f20b1419a83950b2210dc2fa867502521c143614141804e030400c8a95091604c401d89770ef6022c8da8541025e25c4441811e81a7009c0608019152a034a098c0270182006454a848b0d42091c144412785ae0f4c84c8260803303040138019024e090c098848b0d420a22098c2430d36067c14341278262049a09bc0cb0a2d04c60138019027a1a6c0a585170ed604da093c0270032030424586a108ba)) (q (ReplayFast.packedGroup 6 0x2ac0e8803d028e089c0dd81c70392055c12c802882af094c05540cf8156080400481bb002a069c00d80cf037e1d82067c009019e069c055824d01e701bc02340cf80120694055801b0376069c00a81d1019e0134105828703a2089c12581bf0017096400540cf847a093c12a81bf019e03c634e8046819f089c24c866504b20a5a066d0f9155a1a5410f40ab815602fe00d82710ec102be1648e98815702ac00a821f0b4a033c21d8009034e3fac02340ab802a006c00481bb034e095c0df875f002a00240cb81a7043e0efc0dd8257037e04b400d80ab11d1014e21d84988037006c0b480090376069c00a806f063a0e42024c2ef0635006e0298169001206ec0d181a7032e005400d804d063a045a00dc16900921ad408b8c07003628b463e8c3f0312302a024c169009102a6164807480a700240dd81a7002a201c3d2817e80930e44379801b198a18d460f403780920a7c739401b85de4dea004c009002a00dc04e85b9017e014c00d8095015e15ac1a585a90a8a087c81c84a10a9e2b0c101822f06ca0c5c198404385d60df200dc0bf001202742dc8037002a00f404a80af0ace15a42b5856f0696087c1f68597007a197c06690390036151425082270a9e047c25b80e3112602a44c5833f0106212402190c0819b14bc084870c817f00dc35a80090d6609fc00a8ea9063a0e443b040378012027424e4009806e169421c826f03be13fc0044037806e16a4057c03d041900de01b8053807a02740ee4037813a13fc837804104de15ac01b80530b6e038c01084a1002a198c28f9235079602bc01a8721030102be2a684a505d60c5a029c6b5246900de2a0854d002a10ec10f803d04de07742b4856b0b52128427f906f022a48d40298007006e1d649d3872703a215ec38e85390eae15fc397864480a7005421d803d03ba13fc13785a920de48d408a858f012a224c07184a10ad640e42a081c90b6e0ae405f948500a602bc9d48789063a03c2029cea900a6130416181bc817f10ec01e847b03b902be0e4857b015e03243d382b702b20a82057c06b057501de02780b6803f0a9400f86870cfe0e32021c6fd045d00563b78169008616b431c812f14c2027451c826f043608141078095015e19cc0d0807704061afc92d81c7050e061c096804714e602fc00a8287191a048c7aa8f4f1db634bc75690b91326161c2fb85b30b86204440988030eda202c47692850c3a0884169833f01722254113810707cd02fe0648d6f1a3a35ac0668d0e808f011c2634077817e16b4021809d04de02bc03b812f012a177a05fc76f0b5a010c04e826f015e068404a820f017e001c0bb8037016a055c05c40bf8ede16b4021809d04de02bc0d0820f1472061c31c812f017e496c0968059038603cc11782c38dfa0c5a079d0b90aa208ba05fc1a1030e04bc096818300e2075a057c0f300de03cc05781c9041e086c04e827b058243e405f42c184fa0d7a05fc0f3015e072410d809d058602fc160827d24b63f8a05fc6830d0a3f7c6df925b017e35aa161c0f30392083c04e827d1e92496c0238d2e8583370405f8d6e81e702742d6804304de09242d6876f0086027451c826f041e02bc0c3812f034648d401a812d01e61d2c82040af8b5a010c04e826f0376221c12481c9041e01bc13e80af000909f623e874082af060c038815704f90afe08282268577181469542b5809a0722108c211153a275435680008297052c31342b38b8a089a0aac1770391052e0aa814a855f01bc34642a5803e0c1c33e8396839f11fc0e7429f8576212a0a1c1430c4d0a6ea4d81ca853336ec6db86751b71044e089802a852b00dc0e440338066526a149c1d1044d05161b1822681bf0cfc2bd40c18182037c09540d3828a034c313414388fe050a147c3430dbd0a360e4807908fe12740a1428784f61adc0e4428389b613ac0e9427d83ae189c0df8187147109e61b5822684eb1de432e42738a7e1972132c2670ca50986390822e84bf1afc0e4425d8342072212dc6a300fd096619f86988493150407b8558819b17dc066424186ca089a11ac66d0d720722113c235044e19bc348868b046a183418486ef0cd20d1c06c842701ba47cc37b4235884e1a4464a8432846703dc0b9855884571bf42a8866a844f0dc43064209882a0822111c0f50391085e26481c884271ea4001420d813a09ba0eac2f50d9a0a820e4c8dd0c7e08341bd87630392119c1b880d912521b6c3d884ba839307243a4863f0a821d8c1098649042e08341bd871b068e00e40ea8095044a28f439188b101c61d7210bc20d06f61c6c07b855901b6132c39142138c7e08341bd837306da119c3dd892883fb03dc8d841c98c7e0d1c01c84590a821d8c083820d0aa6027404b88d703fa089400181c9009e0dcca4d81730ef10756106837b0b5e1e0c24886da839308341bd86db06821924144826303920752106c63f041a0dac23388dd068e48d406e852509764fc436d420d8c7e0dac01a42098822118a085c10b02cd06164b38184840714bc22a40cd8d0603320ffc351074103ce0798302823b04741c540a38146082a0fac60f0b7506c628a81b081c3146c07040658b9a01920b1c163000504062a3810083cf250c10f41e58bb60cf20a0c03d0281078e2c682be8013003c00441df879e0eda0eec3cf0771075e206846483a7) (q (ReplayFast.packedGroup 6 0x7241b3854d00ea0232029c43d009200ec26f80530c060ccc951408d811a010a03ac1c904d6155403a408d85a2094c0bc405980760da40868059087e012404691cd045e024a046c43f009208bc088405389be014a02cc05d0136012421f803b0e420ccc02c84ab029a1a74951949a8107013ca4d4081809210fc218843d018e0fcc2bb8ac280bb00ec1b3805c80eb3d54037c6170af50176001804d868615ea024c03b0442013414281c9009204bc0a98193122206ac21d843d087e017c037810d00ba047c3c080750ece197439091cc80eb000c210857b0c2e4d8c2898fd513fa3b12037c003044e018e1a0857a80bf020407f405d80760d9c2bd8049021a15340a991cd0e4205cc01d804d087e10ec48882850356072430b80350261012621f8049007601340e48281006a0da4113805106e615ea028c6170921012611c803b80760a2435686b5046e00ec1448087029a1acc35a86ad02a62444001813103e20124028805d07be32e4293405d9842149a028ccc70a4d012678080fd1a3900ee02480510076012606380890091014613b87ed00a2000c0b1805d087609ac0f481f70392017c77f405d887601440b185bd00be017403784aa80bf05341ef84ab0d5e057202ec06b02e5016632e84aa80a3151c04b843f0092014429582d101f2047a028c43f012e01244738059050e01440a6817300dd014604d843f0b1e526c028805500b2017402f8097044a0124473843b0a8e3aa40d68063023e043409f8227098a15ec261854b0682136431b4063812e012407c809700921e0408a843f050e10c42a384f30af6262407a855503921d0c13586170c9a3d4202fc1cb2856526a02ec09b28da013c14d4059812e0124473843f131a057402c845b28d9016621f8097131a163c04d822500b203d40b984830392173c135841b00c5016604b898d087e12ac34e874d0cb9015e01582ab03d607ea029c4e5239901260c280c6802703dc00940439092526a020c9e5053100de34680298d7a0722009c2af0391002e2508057217216fc37d88a70e01002600a8009034e06ec0148013006e0254005858f043e00f42cb80cf0bc1002e0148271001600dc04a85e1068e02040208190806f004c01480090376069c00a80370086091c40340438486175201bc015001206ec0d3803702d2023c005854d0346065c02182eb0635010e00a8009034e06ec01b8807005209140d184e1094e128402f81410ade147a01bc1690016004c0048177039215340dd81a3034e065c00a803702f2012408b4037847e00a2009c009001605cc2d28029002a0efc1058215246a004c7f540298012065c0058541225605dc01480350012002c06d81970a8244ac1a381730082041c04a854d0346116400840298012002c06d817702e607242bd801b8afe1d5c228871c80231d1c3a593a70afa1f12005c01b0ec200a400481a5033e12840dd81a3034e065c00a800b00420c5c008803704fe056409640378932153c0b084ef0eea1be437082a88017002401481a5034e00540dd81c504fe12642a79029038207340cf84a10346065c005852f02120454441832b0f7a0174392815b09de1b140af87008017002401481a5034e00540dd81c504fe12642a79029038202542a281cd0942002c0d18197006e115c02c832b0a66224c05980eb210a193c17b89b8806f002401481a5034e00540dd81c504fe40a40cb81a30a8a04b408f8725206a1e1c0378036805300a4021809d0dc602ac0058009034e11ac00a839d0e8218dc2bd853700a600ac21487dd21be01d425a82c71d2d01d636e857a80a718540e481c70d6a02e4041872900e9010e0a0856b0dc6005402185990236016a021c00b011a029c1458029001206ec0d181a7032e005402980b908ae153c0a08095040215a4059805900ae0704021877708b20872021c10d0b0a04143a8804280a70234029800b011a029c14580290012068c0d38197015200f40a080950ade0dd41538725045502a6005808d014e043400481a302820804114852d213e0c4a053c08d015600240dd81a70876126407981c908b601bc13d408d8052002c00d8009034e00540e38141017216a405480a7011902a605380a90105029e13f88e88053005400481bb001602ac05381410ad2159c0e380cd07da0dac3388028819b006c053827f0ec102fe1708ffc814f029c04e8498814f050408380090ade066405384e1094e05ea053c009033215bc00581a3032e029c6ce80950eaa1f12053c0150012065c0d381a30376002c055806f0b520664053856f020e274434440a78ade15ac22d80a7050e1f1414580bf00b63ff415440bf85da0bec0e040ab815602fc00481c700dd02fe1df82150012073425080ab038e07242a784390b4a002c00d81bb034e00541058545008e033405f832b0212428a05fc1bf0f4e3b6c7a78d2f1cae3ab47ab89b51c5102ae01e81470942002c00a8009032e069c0dd843909321ab4354803d028e011c05c8553099a19cc10580850a8a041c05b93a7002e016485c81bf0d96229437f831b0f0e3acc7cb8e731dd61fdc794400b815609440558009034e005405f81bb0016033e12581be805308bc143400b817e10ec00481a70052126407880ab017e10ec0148499019e002400d81d1007a051c11381bb034e0a1c125800a805302fc06780090036) (ReplayFast.packedGroup 6 0x1c2200cc013038e088c0438285000a00ec31380d3029603040c980ab018e009c6da82310c95004e01d8013000a025c1118019003e259c0a680550052014411740558032004c04b801f029a01644b380eb0102008402a85470152024c64684350229007e00f80198076004c0028223003208d412f874d045d00660098087000a00ec02a8019053a004c02a805d010e088c002803b084201fc20e84f907e2117c0548063068201640df909280c70eec03d82a3072605a415840558026088c2b6805d0026021c002803b00aa0d0c24540558026088c24f805500c6004c01d8087000a0a0c81d405580c6004c11182690ec201c404b8073004a098c3258055016a011428783730195018e01d801300aa018c111870908ea030c6128013044600ec04b85470742308c0fb81e902de36e46c58059086a062a031c04f0136526a02ac2630026088c02a809b0c96020c0a9405d8026088c0b840558076151c0098087082a1884208815d01f202a4283401384d6015423f803b002604a40448005046a0654464804500de3d0a02ac0550026078401d80050026059c1358055025207d423b8f5500ba104414740558026007e01d8005035608d2009c26b000a00ec0bb8443086a006400f80f5181a018c02a87fd00da074c009805103b501b601d826b000a110c00f80d5028e11fc3d98f4705923932031c03b04d6001422180190062007c044817f004a526c00f8601181a03d42218177000a00ec03181d3002601444388209011d018e002803b094e007c07a8601088a05dc2718411014605ec04781c5006d007e01d826b000a110c00c8031088a05fc0bb801f08da052420e84f908be0fc42c5805d030610440ed8745200601f4849405d800a00ec0ee817c803f00ec1358005088600640188435088a05840bf8177032e06642d381b1013e11cc00f81ad020e018a025cf5902461ca47aa4005813a001414281b70396012a002c00500ba012c04e803b296a09ac0b78122800b01d402e806d013a151c046800508fe08ca002c1df04d600ec22f8d9311ce02f4002408d82fa017203ac05d014e01b404e81df02fe023403a40a78a9a154402b408d8076134c26e856303ca128c0e7407580da01742cd809d01c205fc0c08547009600ec0a081010212041c03a86e90796114a03ac0b5009e018c001406d813a0174025803b012e18b40ca81a102250176025803b0a8e01d4036805d013a021c223841715e2069a036c075007601b404680cd014e02740c884aa80db01d401d81bd01e2085c04b819f11ce01b412e8a92819b00ec046809d119212aa03ac075056a033454a816d0139012e04e8547025e012c111803b010e04f402e8447082e2bc407d413d95e201fa097c04b007601d40668a95013a000414040f18392085a025c09d01e211fc23b803b0096077c097813d022606ae12988c8827b00ec09e887102b30824147413d80761884147412f809611fc23b803b050a04f40db8621051e000a025c04b0c5a0a140d581b7026d012e23f847700761114025862104661c22078c03b013a09ac0788c7b18f2056422f8129025e16840b081770359056604e815903bf166c0d14159813a00ec0788af103e503c601d8285035603c40ef82ac81e300ec0e38285036e1e7c0d580f10476056405e81fe83bf071c01d80510385077607b81d2807700ec04e4079830601e20edc673121d004e33980128393096c0e441d98ce612720e8c6730b6d027e339809e839b19cc24c41cb863e084a0e3c673051107163398274838719cc13941c18ce63b820dfc261044d06f60ed81c8837719cc146400180020722073c0e7044d049e339812681970c7c065416f863e05ba070c67301c106b61928226834f0c7c2fc4087810e072203fc07f0391069618f863282db0c7c0b640d58ce603520d1c6730fe9068618f87a8833f0c7c1034007800e07220ccc673118d065e339898e832b0c7c4c84191863e25fa0c4c6730b5d06164868226830319cc4bd417f8ce60eca0bdc349044d05e618f941e82ef19cc4b941738ce60a2a0b0c67312d5057e33983ee82bb256c0e4415b8ce61de20acc673126d055e33990a282a7474c0e4414d863e10b20a3c67315390506339892c827f19cca4341318ce642ca08bc1c90cae089a08ac89d044d04463399368821b19cc9a641058ce64d7207fc67326a503f6339935081f3407c0e440f5863e41da079c31f103903c60ec822681d718940e440cf8eb20722066c6b10391031e35581c881671a7c0e440ab8d2e0722054c6930391029e32a81c8812719640e4408f8ce6199a046c6bb0391020631581c880eb1a9c0e4405d8d46072202cc10d044d00d6339803480af19cc32e4053863e0dda028c369044d01261b08226808b0d9c1134017a6c60652007c017001e526a01dc05900a2026c04b8049087e163c01d8045020e165c1b9868909561974041814c808b014c04d8097009210fc218843d008a25fc48388eb0af20fcc2bb90c5116a34cc2ab4045887e014c3d4802b00b2026c024803b0442031c578815d03ce0a4449d87e70af6161c0b4805709e6185ca5081c9008a526c0a6405980a6084a028c053042605cc04d8097009210fc2c7949b009e0894029843f01ea072411380510af5014e04d8049087e00ec086805d0102239c02c854d01ea05cc241949b00a6)))) (q (q (ReplayFast.packedGroup 6 0x5ac005400d80420cfc15982e11ffa0a842e4800d035e086201ec02b05920b2c74c803f1c4100d60048558801702fc15f4005800a167400581b5274600d2005c575000a167404d86e327462a5c71f8545006a03ac0d78187043e47b4044800b0a9a0c5c07680bd20a5002e01286e3000a16749d180eb030e151401a81af23da026c10f808901f606e46998575008e04b400585530a9e094405c4005863a001482c84b90042026c371803d004a0164082877301e1016607c80ff0822039438381b300e2053c096403d800a1b8c18b80e3013600e44eb801306e2090406f80c100550016084809b0dc61514002894301ae00f402c811e800b1b8c04d8109004a0c740028105036603c42d4908323460404073400581fe002400240e7820a080420f80e6821315342a086e30a16128427f84bf0d8e400c00d8558811b168c04b84a1016500f614281b30395006e004803d01f5000e891808c8003000c000801a80230004008410580020b040014101800209f400140ff8002076400140fd800600040e840fb80021dea07cc0030002073207ac00300020992078c143000503ae0e0800281cb00040dd800281c300040c6800281af049c00140d580021cd2069c4af0005033e0008189000503361888002818f000444640c5a00a000a061c1730005030600085d3000502f60af8002816b056c00140b3800600040ab40aba022000a054c42b0005029e09f8002814700040988002813f000c0008110813b000408680028137000c0008104812f000407f8002812b000407e800281272814001408f8e1e000a046d1550005021e001800124a5020e4148002810343cc001407fa412000a03ec26d000501ee135800280ef190400140758d06000a039c617000501be30a800280db00043ad406980022592032c0010ead018e000875280bf00043a7405d80021d0202bc0010e7101563428002809b11e400140498d0e000a020c681000500ee23e8002806b419c001402988fe000a013c5cf000500960be800280470004367401f8c86000a00cc2670005004e01a8002801f00043294005830e39ba001c001000a1d0400186d30a3a127c0b8853b001e0c8c805883b21ce004c88982788027000c36980050a3a402c41c90ed02e24564220400f800a05c424f851d06e232542204003800a000c37384f702e240fc817883b001e0c8c9f9851c801f001400186e702e212cc0a28005093d000e002856d02e21514009800f00c201ac03481870ec212f412e80030012075c0c1812c80270014187851c801f00140b8800f01ba004c91484f10a3a127c36c82df064647dc1b884408027003c00084b701c603942a284a1000a15b43a08171093e154c0838013002a18c404a81d5057208940528077056d004e000861b06861bd4015400f8a8a0014209849e800f041c2a9889111690016003864509fa003c009800701ee13fc002400f8a82003c2ac4013800e0a5438e400f8002001c3ab8007052a1c7400381550026113c2bf800f0a721914376800709f6001427f864500d615ec29d87d1073a39bc91480dd0da61e2416f8b37009218ea007c00709f6033c007401380261f943e981550782001c29c844d019e48d431b40138fca1f4c40481550782001c27d806b089a4fe431b839d09fe48a436986450f1246fa007d235000b00043ab86370a6e0e7c09d91fd0959000e1a18002800302740098001056a0064002816102fe0a14007807100e606a40d9845307d2038c06b9339141900160098285001e06a400c8001056a001401d8623003e142411e87a102c9007e00c80130c4600ec142800f0352000415a8005021611dc0b7801f0502014402b401f80260064000803b04760562007c0190026000415a80050076189c0cd801f001e08f40d1862302fa059408e87330cf63fb2007c01f003200ec0028627073a003c2218136803f00ec00c80051456189a00cc01300020ad41428005007611fc00c81a9003e08ec11e82110081007e0098285003206a4002803b003e28ac060401f807600040098285003206a44f2801f08860914032401f80260a1400c81a90006000415a847f000a00ec00f812b088611140a181c506e6008a00fc013050a00640d48001056a11fc002803b047627946db40198026000415a847f000a00ec00c8cbb060e32f408c8e8903f23f7c7ed81c30146111407a817a8033004c00082b508fe00ec00f8509088a0ab40e283730032008e000857b0682014200cc03b000200640a88013056a11fc00f8509050a06cc1ce80050f6e00ec0098001056a058485584b0803f004c142803b000200640a881b3073a0ad423f8005047a007c22587b701aa12c200fc013000204cc02f804c8033004c00082b508fe004c0008239001f00ec28484431d063bec0f683a68003004c14280050076071c043800f091606a400080270136008c00c949b07b2013c06283d48033004c0e3800f050a00ec0438005091606a40ce8001004a008c0138097084201c406280190ac2007a012c18f018e0482011c023018e0bc200fc3d1077a031c0f7802a803300ec116837f016e02cc310400f8026071c142803b000200640d981a9001e01c4010809b012e00941f485810c221b8a007c03b0026071c0008285003206a4013800f003d009e15680c70a11007e2a38087044611d40b78059022e) (ReplayFast.packedGroup 5 0xd1c1b9803909fe0052009c541016a004c07e81fc8013002400540038e6e000c01280030052005c02287370a8202d408384db0aaa00640924017800600a400d8023001e02c4035903b09b602c481d80ef09da13ac270810f001e0d1c01c85410aa6005c01780a50a3e274404480cf048e058a017c13502660af40708d3500560c8468d402380521cdc00d836d005e008c0d2402f8f761c4200dc0290e6e014c8c980130033002c39b80030a8202d401480850036029c1a391b1246a03dc07e806b015a00cc6b88d5d00ee0e7c3284003801600a40b88003028a0db4066864a80071cdc014800301960112001c17100160c8c3258019134201dc001402980161cdc32280130052002600481708053002c2a09235225615ec31b80ab01ed008e054800a801f036c124400b8016008a006c0132469002e02e8541001601b403280b508d600340a2836d2326003c05080850032020400d885f0efe20c4068808300c201ac2e680f701b601e405b400d80ba002c032834701ba01b402f80e9134221743c280d5001a03dc012c0132361003627d91ea80170174032806306e2002c184805e8017018c02b834701b20dc406e8069242a017a004c005004a01bc28e803b00120c3c7ce40098a3a0c3c067849f020e154c0128f910012002c2a2808d0019002e28e80250dce025c36b8f9e800b002c0028024802f00c402140159c2e040a002c017000a033c0398014800b13fc00292d10a8200d200bc00b062e004c1b8863709660902005c03d0016033c00ac3430055002e01e8005002a002c04a80168017005401e80050016005e01580af1fed002e002800b002a00dc00b8fd907a20b247434017800a002c00a80370082005c7498e9d009200fc7474017800a002c00a8037002e010403e809d03c600bc09c87930f9600a41d284a900b6046c2cc82a880530264014805b29364504027800d0175005e0058015000a005c020c1231eb20b2472b4017802e00de2d28009010e00da00bc00501e2003406487691ae500560058005002a086c00b4015800a00f410780151bae3fdc0258049012200fe0068768807b002c002860f00e6005c03a804b041e0014005860f002e183c020809100e60024006806f007a0c7406381690fb63a7201ec06f004e018a006d22925a203fc0c3400b800a002c307807300de003402580550122002438c821f00fa03d4149833f09360dfc03383d0801b06d400580c300de0014006833f008a0302006c1750dba01a491a805c801700140058ff702ea027c04e80a30b361804006400b800a00f404f809d0146166c300800d06760c9c6eb82a906fe414416680b30672)) (q (ReplayFast.packedGroup 3 0x16002800780020d1c1b880dd001e001c01080d8800f002c00386d10dca01bc0694007801601ac04986eb06121bbc0624005818215ec32280df000a0c1404d802a8003000c003853900220004028800b002214ec00380030a72191400084fd06de4c9431d40118af6001e00485410a9a041c1a38039002600548d88747002e40ec00384e109d6022c00840178012004c00a91b10e9a1d2c1b9827906e2153400e946d010a036405b90b902f2005c6478c1b073203241908c8501e600b200bc00900260d1c1b9827906e2037400b87170032007c3888731079a1cb200cc00b00de191c8ce8650802f1b7c00f865a802b) (q (ReplayFast.packedGroup 1 0x1429c8535068e0374007802700d601fc0068702800b00040078007000a19140608541048218ec0058027009a13f418486ef018a023c06e807b0309) (ReplayFast.packedGroup 0 0x2400580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31299 : (runProg 6 (evenMask 217) (s31299,get4 s31299 0) p31299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h90 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1124 70),(R Z5429 u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1882,(R Z5871 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7248,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4356,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1242,Z5541,Z1242,Z1242⟩,⟨Z2076,Z6478,Z2076,Z2076⟩,⟨Z2852,(R Z7460 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5217 u15 15) u48 48),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z5696 u126 126),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2270 107),Z6791,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3047 u124 124),(R Z7617 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1001,(R (R Z5300 u15 15) u124 124),Z1001,Z1001⟩,⟨(R u95 Z1652 95),(R (R Z5777 u32 32) u126 126),(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨(R u113 Z2519 113),(R Z7081 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7736,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5460,Z1148,Z1148⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨Z2759,(R Z7289 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z300,(R Z4560 u32 32),Z300,Z300⟩,⟨(R Z1304 u90 90),(R Z5561 u48 48),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6584,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,Z7492,Z2876,Z2876⟩⟩,⟨⟨(R u95 Z764 95),(R Z5250 u15 15),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1471,(R (R Z5714 u32 32) u124 124),Z1471,Z1471⟩,⟨(R u109 Z2319 109),Z6819,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3147 109),Z7647,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1023,(R Z5325 u126 126),Z1023,Z1023⟩,⟨Z1748,(R Z5794 u126 126),Z1748,Z1748⟩,⟨(R u113 Z2552 113),Z7134,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7776,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R Z5485 u124 124),Z1180,Z1180⟩,⟨(R u70 Z1987 70),Z6304,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2796,Z7421,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z360 8),(R Z4638 u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1321 26),(R Z5581 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2204,Z6674,Z2204,Z2204⟩,⟨Z2893,(R Z7551 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5266 u15 15) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1528,(R (R Z5745 u48 48) u126 126),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6843,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3237 u31 31),Z7673,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1039,(R Z5378 u32 32),Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R Z5828 u48 48),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z7169 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,Z7792,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1201,Z5521,Z1201,Z1201⟩,⟨Z2043,Z6414,Z2043,Z2043⟩,⟨Z2827,Z7441,Z2827,Z2827⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z5199 u15 15),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u95 Z1387 95),(R Z5668 u32 32),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2234 107),Z6746,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7584,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z984,(R Z5284 u15 15),Z984,Z984⟩,⟨(R u95 Z1609 95),(R Z5761 u32 32),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u49 Z2490 49),Z6870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7695,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1093,(R Z5400 u124 124),Z1093,Z1093⟩,⟨Z1856,(R Z5852 u126 126),Z1856,Z1856⟩,⟨Z2667,Z7223,Z2667,Z2667⟩,⟨Z3677,Z7837,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1129 70),Z5446,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1886,Z5978,Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7256 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4474 u32 32),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1251 u72 72),(R (R Z5546 u32 32) u48 48),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2081,Z6488,Z2081,Z2081⟩,⟨(R Z2861 u64 64),Z7474,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5221 u15 15),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1423 12),(R Z5701 u48 48),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2299 45),Z6797,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),Z7623,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1005,(R (R (R Z5304 u15 15) u48 48) u124 124),Z1005,Z1005⟩,⟨(R u95 Z1658 95),(R (R (R Z5781 u32 32) u48 48) u126 126),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2524 49),Z7098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R Z7740 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5464 u32 32),Z1154,Z1154⟩,⟨(R Z1966 u6 6),Z6176,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2770,Z7401,Z2770,Z2770⟩⟩,⟨⟨Z342,(R (R Z4572 u32 32) u48 48),Z342,Z342⟩,⟨(R u26 Z1309 26),Z5566,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2155,Z6588,Z2155,Z2155⟩,⟨Z2880,Z7507,Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5254 u15 15),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1496 95),Z5726,(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R Z7651 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1027,Z5332,Z1027,Z1027⟩,⟨Z1768,(R Z5807 u48 48),Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z7139,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7780,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,Z5493,Z1184,Z1184⟩,⟨Z1996,Z6330,Z1996,Z1996⟩,⟨Z2809,Z7425,Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4664 u124 124),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u26 Z1325 26),(R Z5585 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),Z6690,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z7567,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,(R (R Z5270 u15 15) u32 32),Z936,Z936⟩,⟨(R u78 Z1559 78),Z5749,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6849,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3242,(R Z7677 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1044,Z5382,Z1044,Z1044⟩,⟨(R u107 Z1827 107),(R Z5833 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7191,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,(R Z7796 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4216 u15 15) u32 32),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1213 8),(R Z5527 u48 48),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2048,Z6430,Z2048,Z2048⟩,⟨Z2835,Z7447,Z2835,Z2835⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z5203 u15 15) u48 48),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u95 Z1391 95),Z5674,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u107 Z2238 107),Z6760,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7595,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z989,(R Z5288 u15 15),Z989,Z989⟩,⟨(R u95 Z1613 95),(R (R Z5765 u32 32) u124 124),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u113 Z2507 113),Z6874,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3315 u124 124),Z7702,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1097,(R Z5411 u48 48),Z1097,Z1097⟩,⟨Z1863,(R Z5858 u126 126),Z1863,Z1863⟩,⟨(R Z2676 u124 124),Z7228,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3686,Z7843,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R Z5451 u124 124),Z1134,Z1134⟩,⟨Z1890,Z5994,Z1890,Z1890⟩,⟨Z2742,Z7262,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z237 65),(R Z4516 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1258 26),(R Z5550 u32 32),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2089,Z6527,Z2089,Z2089⟩,⟨Z2867,Z7479,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5230 u15 15) u48 48),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u12 Z1433 12),(R (R Z5705 u124 124) u126 126),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2309 45),Z6806,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R Z7629 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1009,(R (R Z5308 u15 15) u126 126),Z1009,Z1009⟩,⟨Z1669,(R Z5785 u32 32),Z1669,Z1669⟩,⟨(R u49 Z2528 49),Z7109,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R Z7758 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1161,(R (R Z5468 u32 32) u48 48),Z1161,Z1161⟩,⟨(R u70 Z1973 70),Z6196,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2779,Z7411,Z2779,Z2779⟩⟩,⟨⟨Z346,(R (R Z4580 u32 32) u124 124),Z346,Z346⟩,⟨(R u26 Z1313 26),Z5573,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2178,(R Z6599 u64 64),Z2178,Z2178⟩,⟨Z2884,Z7526,Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5258 u15 15) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1506 95),Z5731,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2327 109),Z6830,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3182 u64 64),Z7656,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1031,(R Z5358 u48 48),Z1031,Z1031⟩,⟨Z1773,(R (R Z5814 u124 124) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z7143,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3569,Z7784,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u95 Z1188 95),Z5498,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2020,Z6344,Z2020,Z2020⟩,⟨Z2815,Z7430,Z2815,Z2815⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4696 u48 48),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u26 Z1333 26),(R Z5660 u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2225 43),(R Z6710 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z7572,Z2942,Z2942⟩⟩,⟨⟨Z959,(R (R (R Z5274 u15 15) u32 32) u124 124),Z959,Z959⟩,⟨(R u95 Z1601 95),(R Z5753 u32 32),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6853,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u95 Z3250 95),Z7682,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z1070,Z5386,Z1070,Z1070⟩,⟨Z1840,(R Z5837 u126 126),Z1840,Z1840⟩,⟨Z2646,Z7198,Z2646,Z2646⟩,⟨Z3653,Z7823,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4236 u15 15) u48 48),Z177,Z177⟩,⟨Z1228,Z5533,Z1228,Z1228⟩,⟨(R u8 Z2053 8),(R Z6448 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2839,Z7451,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z557 107),(R Z5207 u15 15),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,(R Z5682 u48 48),Z1395,Z1395⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨(R u43 Z3015 43),Z7600,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z993,(R Z5292 u15 15),Z993,Z993⟩,⟨(R u95 Z1617 95),(R (R Z5769 u32 32) u48 48),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u113 Z2511 113),(R Z6882 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,Z7721,Z3321,Z3321⟩⟩,⟨⟨Z1104,Z5419,Z1104,Z1104⟩,⟨Z1870,(R Z5862 u126 126),Z1870,Z1870⟩,⟨(R Z2680 u124 124),Z7236,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3712,(R Z7847 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5456,Z1139,Z1139⟩,⟨(R u109 Z1925 109),Z6014,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2750,Z7281,Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4553 u32 32),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1293,Z5555,Z1293,Z1293⟩,⟨(R Z2099 u72 72),Z6574,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2871,(R Z7485 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5234 u15 15),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5709 u32 32),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2315 109),Z6813,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3117 45),Z7639,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1019,(R (R Z5312 u15 15) u126 126),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z7116,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,Z7763,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u95 Z1176 95),(R Z5472 u32 32),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1981,(R Z6232 u64 64),Z1981,Z1981⟩,⟨(R Z2785 u126 126),Z7417,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4588 u32 32),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1317 26),(R Z5577 u48 48),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R Z6652 u64 64),Z2197,Z2197⟩,⟨Z2889,Z7534,Z2889,Z2889⟩⟩,⟨⟨Z906,(R Z5262 u15 15),Z906,Z906⟩,⟨Z1517,(R Z5741 u126 126),Z1517,Z1517⟩,⟨(R u45 Z2335 45),(R Z6838 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),Z7667,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1035,Z5372,Z1035,Z1035⟩,⟨Z1779,Z5819,Z1779,Z1779⟩,⟨(R u49 Z2591 49),Z7159,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,Z7788,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u95 Z1192 95),Z5505,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨Z2820,Z7434,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R Z4708 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5664 u32 32),Z1369,Z1369⟩,⟨(R u107 Z2229 107),Z6739,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2959 26),Z7576,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z970,(R Z5279 u15 15),Z970,Z970⟩,⟨(R u95 Z1605 95),(R Z5757 u32 32),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2483 u80 80),Z6865,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3298,(R Z7687 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1083,(R Z5392 u48 48),Z1083,Z1083⟩,⟨Z1849,(R Z5847 u124 124),Z1849,Z1849⟩,⟨Z2651,Z7215,Z2651,Z2651⟩,⟨Z3671,(R Z7832 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4252 u15 15),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,(R Z5537 u48 48),Z1234,Z1234⟩,⟨Z2061,Z6470,Z2061,Z2061⟩,⟨Z2844,Z7456,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5213 u15 15),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u95 Z1403 95),(R Z5691 u126 126),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2250 43),Z6786,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),(R Z7604 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z997,(R (R Z5296 u15 15) u126 126),Z997,Z997⟩,⟨(R u95 Z1621 95),(R Z5773 u32 32),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u113 Z2515 113),Z7070,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,Z7728,Z3335,Z3335⟩⟩,⟨⟨Z1113,Z5425,Z1113,Z1113⟩,⟨Z1876,(R (R Z5867 u48 48) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7242,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3718,(R Z7852 u64 64),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1126,Z5430,Z1126,Z1126⟩,⟨Z1883,(R (R Z5872 u124 124) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2718 113),Z7251,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4382 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1245,(R Z5543 u32 32),Z1245,Z1245⟩,⟨Z2077,Z6480,Z2077,Z2077⟩,⟨Z2853,Z7468,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z589 12),(R Z5218 u15 15),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u26 Z1417 26),Z5697,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2273 107),(R Z6792 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3061,Z7618,Z3061,Z3061⟩⟩,⟨⟨Z1002,(R (R Z5301 u15 15) u126 126),Z1002,Z1002⟩,⟨(R u95 Z1653 95),(R Z5778 u32 32),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2521 113),Z7086,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,Z7737,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1149,(R Z5461 u124 124),Z1149,Z1149⟩,⟨Z1955,Z6146,Z1955,Z1955⟩,⟨Z2760,(R Z7292 u64 64),Z2760,Z2760⟩⟩,⟨⟨(R u8 Z310 8),(R Z4564 u32 32),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1305 u90 90),(R Z5563 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6585,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2877,Z7497,Z2877,Z2877⟩⟩,⟨⟨(R u95 Z767 95),(R Z5251 u15 15),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1489 u31 31),(R (R Z5715 u32 32) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2320 109),Z6820,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3150 109),Z7648,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1024,Z5326,Z1024,Z1024⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z7135,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5487,Z1181,Z1181⟩,⟨(R u70 Z1988 70),Z6312,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2797,(R Z7422 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4640 u124 124),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u26 Z1322 26),(R Z5582 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2206,Z6678,Z2206,Z2206⟩,⟨(R u49 Z2902 49),(R Z7560 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z932,(R Z5267 u15 15),Z932,Z932⟩,⟨(R u26 Z1537 26),(R Z5746 u48 48),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2360 109),Z6844,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3238,Z7674,Z3238,Z3238⟩⟩,⟨⟨Z1040,(R (R Z5379 u32 32) u124 124),Z1040,Z1040⟩,⟨(R u107 Z1815 107),(R (R Z5830 u48 48) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z7172 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R Z7793 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3886,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1204 8),Z5524,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,Z6416,Z2044,Z2044⟩,⟨Z2830,Z7442,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z492 78),(R Z5200 u15 15),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R (R Z5669 u32 32) u124 124),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R Z6747 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7586,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z985,(R Z5285 u15 15),Z985,Z985⟩,⟨(R u95 Z1610 95),(R Z5762 u32 32),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u49 Z2495 49),Z6871,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7696 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1094,Z5404,Z1094,Z1094⟩,⟨Z1858,(R (R Z5854 u48 48) u124 124),Z1858,Z1858⟩,⟨Z2670,Z7225,Z2670,Z2670⟩,⟨Z3680,(R Z7839 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1131 70),Z5447,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,Z5982,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z7258,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4476 u32 32),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1252 u72 72),(R Z5547 u32 32),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2083,(R Z6490 u64 64),Z2083,Z2083⟩,⟨(R Z2864 u64 64),Z7475,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5225 u15 15) u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5702 u124 124),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R Z7626 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1006,(R (R (R Z5305 u15 15) u48 48) u126 126),Z1006,Z1006⟩,⟨(R u95 Z1660 95),(R (R Z5782 u32 32) u48 48),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u49 Z2525 49),Z7101,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3439,Z7750,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R Z5465 u32 32),Z1155,Z1155⟩,⟨(R Z1967 u6 6),Z6182,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2772,Z7402,Z2772,Z2772⟩⟩,⟨⟨Z343,(R Z4574 u32 32),Z343,Z343⟩,⟨(R u26 Z1310 26),(R Z5569 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2175,Z6590,Z2175,Z2175⟩,⟨Z2881,Z7508,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5255 u15 15) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1497,(R Z5727 u48 48),Z1497,Z1497⟩,⟨(R u109 Z2324 109),Z6825,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),Z7653,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,Z5333,Z1028,Z1028⟩,⟨Z1769,(R Z5811 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z7140,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R Z7781 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u95 Z1185 95),(R Z5494 u48 48),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,⟨Z2810,Z7427,Z2810,Z2810⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4668 u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u26 Z1326 26),(R Z5586 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2222 43),Z6694,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2930 113),Z7568,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z941,(R (R Z5271 u15 15) u32 32),Z941,Z941⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5750 u124 124) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6850,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u95 Z3244 95),Z7678,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1064,Z5383,Z1064,Z1064⟩,⟨(R u107 Z1828 107),Z5834,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7192,Z2626,Z2626⟩,⟨Z3639,Z7819,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4220 u15 15),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1217 8),(R Z5529 u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2049,Z6434,Z2049,Z2049⟩,⟨Z2836,Z7448,Z2836,Z2836⟩⟩,⟨⟨(R u107 Z551 107),(R Z5204 u15 15),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u95 Z1392 95),(R Z5678 u126 126),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u107 Z2239 107),(R Z6763 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z7596 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z990,(R (R Z5289 u15 15) u124 124),Z990,Z990⟩,⟨(R u95 Z1614 95),(R (R Z5766 u32 32) u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u113 Z2508 113),(R Z6877 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7703,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z1099,(R Z5412 u124 124),Z1099,Z1099⟩,⟨Z1864,Z5859,Z1864,Z1864⟩,⟨Z2677,Z7229,Z2677,Z2677⟩,⟨Z3707,Z7844,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1135 70),(R Z5452 u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u45 Z1892 45),Z5996,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2746,Z7263,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z239 65),Z4528,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1261 26),Z5551,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2092,(R Z6532 u64 64),Z2092,Z2092⟩,⟨Z2868,(R Z7482 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z660 109),(R Z5231 u15 15),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1444,(R Z5706 u124 124),Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z6809,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R Z7632 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1016,(R Z5309 u15 15),Z1016,Z1016⟩,⟨(R Z1677 u80 80),(R (R (R Z5786 u32 32) u124 124) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2529 49),Z7112,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z7759,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R Z5469 u32 32),Z1164,Z1164⟩,⟨(R u70 Z1976 70),Z6218,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2781 u126 126),Z7412,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4582 u32 32) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1314 26),(R Z5574 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2179,(R Z6600 u64 64),Z2179,Z2179⟩,⟨Z2885,(R Z7530 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5259 u15 15),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1507 95),Z5737,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2328 109),Z6833,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7657,Z3183,Z3183⟩⟩,⟨⟨Z1032,(R Z5360 u124 124),Z1032,Z1032⟩,⟨Z1774,(R Z5815 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z7144 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3570,Z7785,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u95 Z1189 95),(R Z5499 u48 48),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2021,(R Z6346 u64 64),Z2021,Z2021⟩,⟨Z2816,Z7431,Z2816,Z2816⟩⟩,⟨⟨Z406,(R (R Z4700 u48 48) u124 124),Z406,Z406⟩,⟨Z1360,(R Z5661 u126 126),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z6733,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,Z7573,Z2946,Z2946⟩⟩,⟨⟨Z960,(R (R (R Z5275 u15 15) u32 32) u126 126),Z960,Z960⟩,⟨(R u95 Z1602 95),(R Z5754 u32 32),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6854,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u95 Z3252 95),Z7683,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z1072,(R Z5387 u124 124),Z1072,Z1072⟩,⟨Z1841,Z5842,Z1841,Z1841⟩,⟨Z2647,Z7200,Z2647,Z2647⟩,⟨Z3654,Z7825,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z183,(R Z4240 u15 15),Z183,Z183⟩,⟨Z1229,Z5534,Z1229,Z1229⟩,⟨Z2055,Z6458,Z2055,Z2055⟩,⟨Z2840,(R Z7452 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),(R Z5208 u15 15),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1397 95),(R Z5684 u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2244 43),Z6782,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z7601,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z994,(R (R Z5293 u15 15) u48 48),Z994,Z994⟩,⟨(R u95 Z1618 95),(R Z5770 u32 32),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u113 Z2512 113),(R Z6883 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R Z7722 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1106,Z5422,Z1106,Z1106⟩,⟨Z1873,(R (R Z5864 u48 48) u126 126),Z1873,Z1873⟩,⟨Z2681,(R Z7237 u64 64),Z2681,Z2681⟩,⟨Z3713,(R Z7848 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1140 70),Z5457,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1930 109),Z6018,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,(R Z7282 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4555 u32 32),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1296,(R Z5557 u126 126),Z1296,Z1296⟩,⟨(R Z2100 u72 72),Z6578,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,(R Z7487 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5247 u15 15),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5711 u32 32),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),Z6814,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3121 45),Z7641,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1020,Z5315,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5791 u48 48),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7117 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,Z7764,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1177,(R Z5478 u124 124),Z1177,Z1177⟩,⟨(R u70 Z1982 70),Z6298,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2786 u126 126),Z7418,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4604 u48 48),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1318 26),(R (R Z5578 u48 48) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2201,Z6654,Z2201,Z2201⟩,⟨Z2890,Z7535,Z2890,Z2890⟩⟩,⟨⟨Z922,(R (R Z5263 u15 15) u48 48),Z922,Z922⟩,⟨Z1519,Z5742,Z1519,Z1519⟩,⟨(R u45 Z2337 45),Z6839,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7668,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1036,(R Z5373 u32 32),Z1036,Z1036⟩,⟨Z1780,Z5822,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7160,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3579,Z7789,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z5506 u124 124) u126 126),Z1193,Z1193⟩,⟨Z2032,Z6404,Z2032,Z2032⟩,⟨Z2821,Z7435,Z2821,Z2821⟩⟩,⟨⟨Z455,(R Z5193 u15 15),Z455,Z455⟩,⟨Z1374,(R Z5665 u32 32),Z1374,Z1374⟩,⟨(R u107 Z2230 107),Z6741,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2962 26),(R Z7577 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z972,(R Z5281 u15 15),Z972,Z972⟩,⟨(R u95 Z1606 95),(R (R Z5758 u32 32) u124 124),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R Z2484 u80 80),Z6867,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3299,Z7688,Z3299,Z3299⟩⟩,⟨⟨Z1089,Z5393,Z1089,Z1089⟩,⟨Z1850,(R Z5848 u126 126),Z1850,Z1850⟩,⟨Z2652,Z7216,Z2652,Z2652⟩,⟨Z3672,Z7833,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4274 u32 32),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1236,Z5538,Z1236,Z1236⟩,⟨(R u8 Z2062 8),Z6472,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,Z7457,Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5214 u15 15),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u95 Z1404 95),Z5692,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6787,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3042 107),Z7612,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z998,(R Z5297 u15 15),Z998,Z998⟩,⟨(R u95 Z1622 95),(R (R Z5774 u32 32) u48 48),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u113 Z2516 113),Z7073,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z1119 u6 6),(R Z5426 u48 48),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1879,(R (R Z5868 u48 48) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z7244,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u70 Z1127 70),(R Z5444 u32 32),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1884,Z5970,Z1884,Z1884⟩,⟨(R u113 Z2719 113),Z7253,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4384 u32 32),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1248 u72 72),(R Z5544 u32 32),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2078,Z6482,Z2078,Z2078⟩,⟨Z2856,Z7469,Z2856,Z2856⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z5219 u15 15) u124 124),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u12 Z1421 12),(R (R Z5699 u48 48) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6794,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3067,Z7619,Z3067,Z3067⟩⟩,⟨⟨Z1003,(R Z5302 u15 15),Z1003,Z1003⟩,⟨(R u95 Z1655 95),(R (R Z5779 u32 32) u48 48),(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨Z2522,Z7092,Z2522,Z2522⟩,⟨Z3434,Z7738,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z5462 u126 126),Z1151,Z1151⟩,⟨Z1964,Z6148,Z1964,Z1964⟩,⟨Z2763,Z7398,Z2763,Z2763⟩⟩,⟨⟨Z340,(R Z4568 u32 32),Z340,Z340⟩,⟨Z1306,(R Z5564 u126 126),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6586,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,Z7502,Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R Z5252 u15 15),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1493 95),(R Z5716 u32 32),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u109 Z2321 109),Z6822,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),Z7649,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1025,(R Z5330 u32 32),Z1025,Z1025⟩,⟨Z1755,(R Z5805 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z7136 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3525,Z7778,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u95 Z1182 95),(R Z5491 u124 124),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R u70 Z1989 70),Z6314,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2807,Z7423,Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4652,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u26 Z1323 26),Z5583,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2211 43),(R Z6686 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2921 113),(R Z7563 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5268 u15 15) u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u78 Z1548 78),(R Z5747 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6846,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3239,Z7675,Z3239,Z3239⟩⟩,⟨⟨Z1041,(R (R Z5380 u32 32) u126 126),Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R Z5831 u48 48),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7189,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z7794,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4212 u15 15),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u8 Z1207 8),Z5525,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2046,Z6422,Z2046,Z2046⟩,⟨Z2833,(R Z7443 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),(R Z5201 u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R (R Z5670 u32 32) u126 126),Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z6755,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7588,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z986,(R Z5286 u15 15),Z986,Z986⟩,⟨(R u95 Z1611 95),(R (R Z5763 u32 32) u48 48),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7700,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1095,(R Z5405 u124 124),Z1095,Z1095⟩,⟨Z1859,(R (R Z5855 u48 48) u126 126),Z1859,Z1859⟩,⟨Z2673,(R Z7226 u64 64),Z2673,Z2673⟩,⟨Z3683,(R Z7841 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,Z5448,Z1132,Z1132⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨Z2731,Z7259,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R Z4496 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),(R (R Z5548 u32 32) u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2086,(R Z6492 u64 64),Z2086,Z2086⟩,⟨(R Z2865 u64 64),Z7477,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5227 u15 15),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1428 26),(R Z5703 u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2301 45),Z6801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,Z7627,Z3076,Z3076⟩⟩,⟨⟨Z1007,(R (R Z5306 u15 15) u48 48),Z1007,Z1007⟩,⟨Z1662,(R (R Z5783 u32 32) u124 124),Z1662,Z1662⟩,⟨(R u49 Z2526 49),Z7103,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7753 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R Z5466 u32 32),Z1158,Z1158⟩,⟨(R Z1969 u6 6),Z6186,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,Z7406,Z2773,Z2773⟩⟩,⟨⟨Z344,(R Z4576 u32 32),Z344,Z344⟩,⟨(R u26 Z1311 26),(R Z5570 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2176,(R Z6597 u64 64),Z2176,Z2176⟩,⟨Z2882,(R Z7511 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5256 u15 15) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1503 95),(R Z5729 u124 124),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2325 109),Z6827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7654,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1029,(R Z5335 u48 48),Z1029,Z1029⟩,⟨Z1771,(R Z5812 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z7141,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3563,Z7782,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5495,Z1186,Z1186⟩,⟨Z2017,Z6334,Z2017,Z2017⟩,⟨Z2811,Z7428,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z372 8),Z4672,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1327 26),(R Z5653 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R Z6698 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),Z7569,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z957,(R (R (R Z5272 u15 15) u32 32) u48 48),Z957,Z957⟩,⟨(R u95 Z1599 95),(R Z5751 u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6851,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u95 Z3246 95),Z7679,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z1065,Z5384,Z1065,Z1065⟩,⟨Z1833,(R (R Z5835 u124 124) u126 126),Z1833,Z1833⟩,⟨Z2628,Z7193,Z2628,Z2628⟩,⟨Z3641,Z7821,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4224 u15 15),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1220 8),(R Z5530 u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2050,Z6442,Z2050,Z2050⟩,⟨Z2837,Z7449,Z2837,Z2837⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z5205 u15 15) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1393 95),Z5679,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u107 Z2240 107),Z6779,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),Z7598,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z991,(R (R Z5290 u15 15) u126 126),Z991,Z991⟩,⟨(R u95 Z1615 95),(R Z5767 u32 32),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u113 Z2509 113),Z6879,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R Z7704 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1100,(R (R Z5415 u124 124) u126 126),Z1100,Z1100⟩,⟨Z1867,(R (R Z5860 u124 124) u126 126),Z1867,Z1867⟩,⟨(R Z2678 u124 124),Z7232,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3708,(R Z7845 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1137 70),Z5453,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1918 109),Z6010,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2748,(R Z7264 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4536 u48 48),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1266,Z5552,Z1266,Z1266⟩,⟨(R Z2097 u72 72),Z6554,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,Z7483,Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5232 u15 15) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5707 u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2313 109),Z6811,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3108 45),Z7633,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1017,(R (R (R Z5310 u15 15) u124 124) u126 126),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5787 u32 32) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7114,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7760,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z5470 u32 32) u124 124),Z1167,Z1167⟩,⟨(R u70 Z1979 70),Z6228,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2782 u126 126),Z7413,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4584 u32 32) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1315 26),(R Z5575 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2180,Z6638,Z2180,Z2180⟩,⟨Z2886,Z7532,Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5260 u15 15),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1509,(R Z5738 u48 48),Z1509,Z1509⟩,⟨Z2329,Z6835,Z2329,Z2329⟩,⟨(R Z3184 u64 64),Z7658,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1033,(R Z5368 u48 48),Z1033,Z1033⟩,⟨Z1775,(R Z5816 u126 126),Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7152,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,(R Z7786 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R Z5502 u48 48),Z1190,Z1190⟩,⟨Z2025,(R Z6348 u64 64),Z2025,Z2025⟩,⟨Z2817,Z7432,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4702 u48 48) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,Z5662,Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z6736,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2956 26),Z7574,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z967,(R (R Z5276 u15 15) u32 32),Z967,Z967⟩,⟨(R u95 Z1603 95),(R Z5755 u32 32),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2478,(R Z6855 u64 64),Z2478,Z2478⟩,⟨(R u95 Z3255 95),(R Z7684 u64 64),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z1077,(R Z5388 u126 126),Z1077,Z1077⟩,⟨Z1843,(R Z5843 u48 48),Z1843,Z1843⟩,⟨Z2648,(R Z7201 u64 64),Z2648,Z2648⟩,⟨Z3656,(R Z7829 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4244 u15 15) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1231,Z5535,Z1231,Z1231⟩,⟨(R u8 Z2056 8),Z6460,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,Z7454,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5210 u15 15),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u95 Z1399 95),(R Z5685 u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2245 43),Z6783,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3019 43),Z7602,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z995,(R Z5294 u15 15),Z995,Z995⟩,⟨(R u95 Z1619 95),(R (R Z5771 u32 32) u124 124),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u113 Z2513 113),(R Z7052 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,(R Z7726 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1108,Z5423,Z1108,Z1108⟩,⟨Z1874,(R Z5865 u48 48),Z1874,Z1874⟩,⟨(R u49 Z2682 49),Z7238,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3715,(R Z7850 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1141 70),Z5458,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 Z1931 109),Z6023,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2756,(R Z7286 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4556 u32 32),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1301 u90 90),Z5558,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u72 72),Z6580,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2874,(R Z7488 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5248 u15 15) u32 32),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R Z5712 u32 32) u48 48),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6817 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3143 109),(R Z7642 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1021,(R Z5317 u32 32),Z1021,Z1021⟩,⟨Z1731,Z5792,Z1731,Z1731⟩,⟨(R u113 Z2550 113),Z7125,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7765 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1178,Z5480,Z1178,Z1178⟩,⟨(R u70 Z1984 70),Z6300,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2787,Z7419,Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4632 u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u26 Z1319 26),(R (R Z5579 u48 48) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2202,Z6656,Z2202,Z2202⟩,⟨Z2891,Z7536,Z2891,Z2891⟩⟩,⟨⟨Z925,(R Z5264 u15 15),Z925,Z925⟩,⟨(R u26 Z1524 26),(R Z5743 u48 48),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2356 109),Z6841,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7669,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1037,(R Z5374 u32 32),Z1037,Z1037⟩,⟨Z1781,(R Z5825 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R Z7162 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,(R Z7790 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u95 Z1194 95),(R Z5507 u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2035,Z6406,Z2035,Z2035⟩,⟨Z2822,Z7438,Z2822,Z2822⟩⟩,⟨⟨Z459,(R Z5197 u15 15),Z459,Z459⟩,⟨(R Z1383 u31 31),(R Z5666 u32 32),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u26 Z2965 26),Z7578,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z979,(R (R Z5282 u15 15) u124 124),Z979,Z979⟩,⟨(R u95 Z1607 95),(R (R Z5759 u32 32) u126 126),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R Z2485 u80 80),(R Z6868 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3300,Z7693,Z3300,Z3300⟩⟩,⟨⟨Z1090,(R Z5394 u124 124),Z1090,Z1090⟩,⟨Z1851,(R (R Z5850 u124 124) u126 126),Z1851,Z1851⟩,⟨Z2661,Z7217,Z2661,Z2661⟩,⟨Z3674,Z7834,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4296 u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1238,(R Z5539 u124 124),Z1238,Z1238⟩,⟨(R u8 Z2065 8),Z6474,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2847,Z7458,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z5215 u15 15),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1410,(R Z5693 u48 48),Z1410,Z1410⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6788,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3044 107),Z7613,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z999,(R (R Z5298 u15 15) u48 48),Z999,Z999⟩,⟨(R u95 Z1623 95),(R Z5775 u32 32),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u113 Z2517 113),Z7076,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z7734,Z3339,Z3339⟩⟩,⟨⟨(R Z1121 u6 6),Z5427,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1880,(R (R Z5869 u124 124) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2712 113),Z7246,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5445,Z1128,Z1128⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨(R u113 Z2720 113),Z7255,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4404 u48 48),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1250 u72 72),(R Z5545 u32 32),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2080,Z6486,Z2080,Z2080⟩,⟨Z2859,(R Z7473 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5220 u15 15) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1422,(R (R Z5700 u48 48) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2297 45),Z6796,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3073 u64 64),(R Z7622 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1004,(R (R Z5303 u15 15) u48 48),Z1004,Z1004⟩,⟨(R u95 Z1656 95),(R (R (R Z5780 u32 32) u48 48) u124 124),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u49 Z2523 49),Z7095,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3436,Z7739,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1152,Z5463,Z1152,Z1152⟩,⟨(R Z1965 u6 6),(R Z6166 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2764,Z7399,Z2764,Z2764⟩⟩,⟨⟨Z341,(R (R Z4570 u32 32) u48 48),Z341,Z341⟩,⟨(R u26 Z1308 26),Z5565,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6587,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,Z7503,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5253 u15 15) u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1494 95),Z5721,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u109 Z2322 109),Z6823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u126 126),Z7650,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1026,Z5331,Z1026,Z1026⟩,⟨Z1756,Z5806,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7138,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7779,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u95 Z1183 95),(R Z5492 u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨Z2808,Z7424,Z2808,Z2808⟩⟩,⟨⟨(R u8 Z363 8),(R Z4656 u48 48),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1324 26),(R (R Z5584 u124 124) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),(R Z6688 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R Z7566 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5269 u15 15) u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u78 Z1553 78),(R Z5748 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6847 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u95 Z3241 95),Z7676,(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨Z1042,(R Z5381 u32 32),Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R Z5832 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z7190,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,(R Z7795 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4214 u15 15) u32 32),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1211 8),Z5526,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,⟨Z2834,Z7444,Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5202 u15 15),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z5671 u32 32),Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z6758,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7593,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z988,(R (R Z5287 u15 15) u48 48),Z988,Z988⟩,⟨(R u95 Z1612 95),(R Z5764 u32 32),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3314 u126 126),Z7701,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1096,(R (R Z5409 u48 48) u124 124),Z1096,Z1096⟩,⟨Z1862,(R Z5857 u124 124),Z1862,Z1862⟩,⟨(R Z2675 u124 124),Z7227,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3684,(R Z7842 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1133 70),(R Z5449 u48 48),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1889,Z5993,Z1889,Z1889⟩,⟨Z2734,Z7261,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R Z4514 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1255 26),(R (R Z5549 u32 32) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2087,Z6522,Z2087,Z2087⟩,⟨(R Z2866 u64 64),(R Z7478 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5229 u15 15),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z5704,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u45 Z2306 45),(R Z6805 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),Z7628,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1008,(R (R Z5307 u15 15) u124 124),Z1008,Z1008⟩,⟨Z1664,(R (R Z5784 u32 32) u126 126),Z1664,Z1664⟩,⟨(R u49 Z2527 49),Z7107,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z7757,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z5467 u32 32),Z1160,Z1160⟩,⟨Z1970,Z6188,Z1970,Z1970⟩,⟨Z2776,(R Z7410 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z345,(R (R Z4578 u32 32) u124 124),Z345,Z345⟩,⟨(R u26 Z1312 26),Z5571,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2177,(R Z6598 u64 64),Z2177,Z2177⟩,⟨Z2883,Z7522,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5257 u15 15),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1505 95),(R Z5730 u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2326 109),(R Z6828 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z7655,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1030,(R Z5337 u124 124),Z1030,Z1030⟩,⟨Z1772,Z5813,Z1772,Z1772⟩,⟨Z2575,Z7142,Z2575,Z2575⟩,⟨Z3564,Z7783,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R Z5496 u124 124),Z1187,Z1187⟩,⟨Z2018,Z6336,Z2018,Z2018⟩,⟨Z2812,Z7429,Z2812,Z2812⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4676 u48 48),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u26 Z1330 26),(R Z5658 u48 48),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2224 43),(R Z6700 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z7571,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z958,(R (R Z5273 u15 15) u32 32),Z958,Z958⟩,⟨(R u95 Z1600 95),(R Z5752 u126 126),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6852,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3248,(R Z7681 u64 64),Z3248,Z3248⟩⟩,⟨⟨Z1068,(R Z5385 u48 48),Z1068,Z1068⟩,⟨Z1837,(R Z5836 u124 124),Z1837,Z1837⟩,⟨Z2645,Z7196,Z2645,Z2645⟩,⟨Z3652,(R Z7822 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4232 u15 15),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1223 u32 32),Z5531,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2052,Z6444,Z2052,Z2052⟩,⟨Z2838,Z7450,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z5206 u15 15) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,Z5681,Z1394,Z1394⟩,⟨(R u107 Z2241 107),Z6780,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),Z7599,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z992,(R Z5291 u15 15),Z992,Z992⟩,⟨(R u95 Z1616 95),(R Z5768 u32 32),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u113 Z2510 113),(R Z6880 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7716,Z3320,Z3320⟩⟩,⟨⟨Z1102,(R Z5416 u124 124),Z1102,Z1102⟩,⟨Z1869,(R Z5861 u124 124),Z1869,Z1869⟩,⟨(R Z2679 u124 124),Z7234,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3710,Z7846,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1138 70),Z5455,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1924 109),Z6012,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2749,(R Z7277 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4544 u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1267,Z5553,Z1267,Z1267⟩,⟨(R Z2098 u72 72),Z6564,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,Z7484,Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z5233 u15 15) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5708 u32 32),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3115 45),Z7634,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1018,(R (R Z5311 u15 15) u124 124),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5788 u32 32) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z7115,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R Z7762 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1175,(R (R Z5471 u32 32) u126 126),Z1175,Z1175⟩,⟨Z1980,(R Z6230 u64 64),Z1980,Z1980⟩,⟨(R Z2784 u126 126),Z7414,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4586 u32 32),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1316 26),Z5576,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2196,(R Z6650 u64 64),Z2196,Z2196⟩,⟨Z2888,Z7533,Z2888,Z2888⟩⟩,⟨⟨(R u26 Z894 26),(R Z5261 u15 15),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1510,(R Z5740 u124 124),Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z6837,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7659 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1034,(R Z5370 u124 124),Z1034,Z1034⟩,⟨Z1778,(R Z5818 u48 48),Z1778,Z1778⟩,⟨(R u49 Z2590 49),Z7158,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,Z7787,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u95 Z1191 95),(R Z5503 u124 124),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2026,Z6350,Z2026,Z2026⟩,⟨Z2819,(R Z7433 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4704 u48 48) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R Z5663 u32 32),Z1368,Z1368⟩,⟨(R u107 Z2228 107),Z6737,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,Z7575,Z2958,Z2958⟩⟩,⟨⟨Z968,(R Z5278 u15 15),Z968,Z968⟩,⟨(R u95 Z1604 95),(R (R Z5756 u32 32) u48 48),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2482,Z6863,Z2482,Z2482⟩,⟨Z3258,(R Z7686 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1082,Z5389,Z1082,Z1082⟩,⟨Z1847,(R (R Z5845 u48 48) u126 126),Z1847,Z1847⟩,⟨Z2650,Z7213,Z2650,Z2650⟩,⟨Z3658,(R Z7831 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4248 u15 15) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1232,Z5536,Z1232,Z1232⟩,⟨(R u8 Z2059 8),Z6466,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,Z7455,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5212 u15 15) u32 32),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1401,Z5686,Z1401,Z1401⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6784,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3037 107),Z7603,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z996,(R (R Z5295 u15 15) u124 124),Z996,Z996⟩,⟨(R u95 Z1620 95),(R (R Z5772 u32 32) u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u113 Z2514 113),Z7069,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z7727,Z3328,Z3328⟩⟩,⟨⟨Z1110,Z5424,Z1110,Z1110⟩,⟨Z1875,(R (R (R Z5866 u48 48) u124 124) u126 126),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7239,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3716,(R Z7851 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,(R Z5459 u48 48),Z1143,Z1143⟩,⟨Z1939,(R Z6026 u64 64),Z1939,Z1939⟩,⟨Z2757,Z7288,Z2757,Z2757⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4558 u32 32),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1302 u90 90),Z5560,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6582,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2875,Z7489,Z2875,Z2875⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5249 u15 15),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1466,(R Z5713 u32 32),Z1466,Z1466⟩,⟨(R u109 Z2318 109),Z6818,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 Z3145 109),Z7643,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1022,(R Z5324 u124 124),Z1022,Z1022⟩,⟨Z1742,(R Z5793 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R Z7127 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,(R Z7768 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 Z1179 95),(R Z5483 u48 48),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u70 Z1985 70),Z6302,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2795,Z7420,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z359 8),Z4636,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1320 26),(R Z5580 u48 48),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2203,Z6658,Z2203,Z2203⟩,⟨Z2892,(R Z7538 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5265 u15 15) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1526 26),(R (R Z5744 u48 48) u124 124),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7672 u64 64),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z1038,(R (R Z5377 u32 32) u48 48),Z1038,Z1038⟩,⟨Z1782,Z5827,Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R Z7166 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3593,Z7791,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1197,(R Z5508 u126 126),Z1197,Z1197⟩,⟨Z2038,Z6410,Z2038,Z2038⟩,⟨Z2823,Z7440,Z2823,Z2823⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z5198 u15 15) u32 32),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1385 u31 31),(R (R Z5667 u32 32) u48 48),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7579,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z983,(R (R Z5283 u15 15) u126 126),Z983,Z983⟩,⟨(R u95 Z1608 95),(R Z5760 u32 32),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R Z2486 u80 80),Z6869,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3310,Z7694,Z3310,Z3310⟩⟩,⟨⟨Z1091,(R Z5398 u48 48),Z1091,Z1091⟩,⟨Z1853,(R Z5851 u124 124),Z1853,Z1853⟩,⟨Z2664,Z7218,Z2664,Z2664⟩,⟨Z3675,(R Z7836 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4340,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1240,(R Z5540 u126 126),Z1240,Z1240⟩,⟨(R u8 Z2068 8),Z6476,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2850,Z7459,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z579 12),(R Z5216 u15 15),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1413,(R Z5695 u124 124),Z1413,Z1413⟩,⟨(R u107 Z2269 107),Z6789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),Z7614,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1000,(R Z5299 u15 15),Z1000,Z1000⟩,⟨(R u95 Z1624 95),(R (R Z5776 u32 32) u124 124),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u113 Z2518 113),Z7078,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,Z7735,Z3395,Z3395⟩⟩,⟨⟨Z1122,(R Z5428 u124 124),Z1122,Z1122⟩,⟨Z1881,(R Z5870 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R Z7247 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31299 ok31299)
