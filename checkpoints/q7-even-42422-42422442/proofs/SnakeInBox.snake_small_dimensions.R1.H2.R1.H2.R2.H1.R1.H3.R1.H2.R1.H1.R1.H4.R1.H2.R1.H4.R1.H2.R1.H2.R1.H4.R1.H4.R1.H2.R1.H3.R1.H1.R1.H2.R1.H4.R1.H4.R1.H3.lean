import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s33164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 8707718980185845383210) (lf 57349)) (node (lf 1035927981128999074) (lf 113260637044794) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503794375) (lf 7822338313941447966760) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 801728703729385480) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899282953) (lf 3342661) (lf 4899282953) (lf 4899282953)) (node (lf 7315218445) (lf 1080987063388209219) (lf 7315218445) (lf 7315218445)) (node (lf 8707854109071898132676) (lf 918834384642506806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150634525732254580904) (lf 7010501415318493364236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 1466533) (lf 918817891968090136) (lf 1466533) (lf 1466533)) (node (lf 1728707) (lf 927851479636181056) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1044923084413141012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 136901614182553) (lf 927828389891883038) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007643) (lf 1117009264142909524) (lf 1007643) (lf 1007643)) (node (lf 136905775554793) (lf 936849888300892216) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597579) (lf 3473695) (lf 8707800048277673082928) (lf 1597579)) (node (lf 26940786647049) (lf 109964249595968) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 100063880069166) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 6494019600652427411464) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3408207) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 7379409281792660979736) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 8265069186607118663734) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 8707655913298387664908) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876947) (lf 3187075) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508531) (lf 8265060162915189489688) (lf 65424767508531) (lf 65424767508531)) (node (lf 974937) (lf 113258019799104) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 828752502127525924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319053) (lf 92369915953192) (lf 1319053) (lf 1319053)) (node (lf 35738356146207) (lf 8265042151815214858270) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 116009483894820) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1098992669026058320) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 1153055658985029712) (lf 11074084997)) (node (lf 128105521160359) (lf 136352529055808) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 136347495432238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1153022668803866632) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472331) (lf 3359067) (lf 13758472331) (lf 13758472331)) (node (lf 7583703087) (lf 756688308603781144) (lf 7583703087) (lf 7583703087)) (node (lf 6510223439) (lf 123151745286202) (lf 6510223439) (lf 6510223439)) (node (lf 1080994218402152652) (lf 765699907113009166) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691241495) (lf 107212584730648) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 9150666008041444212760) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 9150512912042392404040) (lf 1630359) (lf 1630359)) (node (lf 13724936103172250566740) (lf 1062940782262845478) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 855771900802187414) (lf 116561319460910) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 565315) (lf 954849990743326750) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 950363986388828202) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16577847487) (lf 6789194542823244169252) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 1080976073842098252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388872717) (lf 1080987063388209198) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 6493920523659648335884) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113260302033034) (lf 3178857) (lf 113260302033034) (lf 113260302033034)) (node (lf 1450152) (lf 7600878297068635340824) (lf 1450152) (lf 1450152)) (node (lf 132505178595529) (lf 954876376337989690) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943823) (lf 7674701296663068655630) (lf 16040943823) (lf 16040943823))) (node (node (lf 48932092846101) (lf 1116999920173121560) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524816023593) (lf 1008893184392413214) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 954875279510765644) (lf 16711885013) (lf 16711885013)) (node (lf 2023667) (lf 855780696961564720) (lf 2023667) (lf 2023667))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 819747499480105000) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 6789032397843495747592) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 7231916401692590342182) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 7231925414389403238448) (lf 155659)) (node (lf 1384489) (lf 123151745237027) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9150539916047970631720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 1044923083607834632) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315169293) (lf 1117015865977405536) (lf 7315169293) (lf 7315169293)) (node (lf 8707854107422429315212) (lf 1080963973643763766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 8707610877302113878028) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 16443138197) (lf 1080947480969347096) (lf 16443138197) (lf 16443138197)) (node (lf 64327135043605) (lf 1117002666804314176) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644179) (lf 927848736225869854) (lf 3959644179) (lf 3959644179)) (node (lf 11584834533905444192282) (lf 1116979577060016158) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056413) (lf 1117024657305698416) (lf 2056413) (lf 2056413)) (node (lf 141303956185273) (lf 1098979474886524984) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8781713125362212110384) (lf 872488965)) (node (lf 57727112224777) (lf 116559171977280) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 113254932627502) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 9002776794681489833992) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810447) (lf 8264852997332330070040) (lf 61026049810447) (lf 61026049810447)) (node (lf 936862535504150670) (lf 8855392018564662329398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389501035) (lf 8707691942095406694412) (lf 8389501035) (lf 8389501035))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 7822347312344609701912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 116556554731584) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 1044925284241702948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990879889287708812) (lf 1008898681950724136) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638307647519) (lf 7822338308443889827870) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305037) (lf 116011631378500) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756252) (lf 140753327358060) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 13087244352) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302231115) (lf 1080973869248479278) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 8707800026287440527368) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2080497675) (lf 3318163) (lf 2080497675) (lf 2080497675)) (node (lf 62126769446959) (lf 900803493190025240) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 918844280247222330) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 855771899660582926) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 107212584779800) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 756691602709479454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 9150539933640156676168) (lf 6510288981) (lf 6510288981)) (node (lf 16712114389) (lf 801734202898137130) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805829785) (lf 10939760686) (lf 10805829785) (lf 10805829785)) (node (lf 1630403) (lf 9150666011339979096094) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 1062965521945559082) (lf 123709622460577) (lf 123709622460577)) (node (lf 140753999085758) (lf 8707655926492527198244) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 7181131819) (lf 954876383787122766) (lf 7181131819) (lf 7181131819)) (node (lf 100344827885064449117683724) (lf 131949717749806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 792721504743063564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288457229) (lf 3342697) (lf 3288457229) (lf 3288457229)) (node (lf 16107577512) (lf 9150404799263056248856) (lf 16107577512) (lf 16107577512)) (node (lf 132506252353741) (lf 113258019799098) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 8781587005880947834894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988168) (lf 756694358199435294) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511308769138242404392) (lf 819741997492781086) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272217) (lf 1080976069077368908) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 1062946279820984368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026913085091496068) (lf 1116999922186387510) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172896167502018) (lf 1116985074618155048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 720654014831771656) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 9002803832771928522790) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 8707691961886615994416) (lf 1335429)) (node (lf 57727112241189) (lf 131948912001059) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 9150666016837537234984) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3342667) (lf 110512261111941) (lf 110512261111941)) (node (lf 34637904994347) (lf 123158389555296) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 8265042165009354391606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 7231889365801174908940) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443187365) (lf 7600959361861928157208) (lf 16443187365) (lf 16443187365)) (node (lf 134704738771141) (lf 1008918473160097856) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347121) (lf 8707655917696434176020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 11585104749883086422042) (lf 927828389891932190) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 950373879711924232) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812229816) (lf 1071961175657136190) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 8707800052675719594040) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 123151745310784) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 136347495383086) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 7674638242969750470664) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585039) (lf 756688303369289752) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 1008906380411404342) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 1153029266142167052) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295408773) (lf 3539325) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 927825094444171288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 1117024657037197376) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 140748495519780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777399822) (lf 107213659013160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819284126) (lf 918821193724297246) (lf 12819284126) (lf 12819284126)) (node (lf 1810637) (lf 950352990869733412) (lf 1810637) (lf 1810637)) (node (lf 17249034487) (lf 6494019616045590200356) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716705222793) (lf 1008916280780783688) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772262603) (lf 1008918473160097838) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 1153051256106614792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301854223) (lf 3473761) (lf 5301854223) (lf 5301854223)) (node (lf 7583703081) (lf 1008889885857529880) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 1080973869248479290) (lf 6510223433) (lf 6510223433)) (node (lf 61030076637231) (lf 140748226936846) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10671546503) (lf 927848735823216664) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1008916276016054344) (lf 6510288969) (lf 6510288969)) (node (lf 8121147507) (lf 936842191719497770) (lf 8121147507) (lf 8121147507))) (node (node (lf 303139) (lf 100060054896694) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 92362869424168) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 950360688256548912) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 17248952545) (lf 1153022670682914852) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 15704875170) (lf 1008922871206674467) (lf 15704875170) (lf 15704875170)) (node (lf 114912724082885) (lf 918834384642457654) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 936836692819181580) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288440841) (lf 3211631) (lf 3288440841) (lf 3288440841)) (node (lf 63225610002451) (lf 918817891968040984) (lf 63225610002451) (lf 63225610002451)) (node (lf 1080987069898670284) (lf 116556554731578) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 738678309751390228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094446217) (lf 878301993499017246) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 7822239229252087496734) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 9150593980134220103758) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 828760198708920370) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 56628540203047) (lf 10939269178) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 927833887450071080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 7674485120582419595272) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7010555475006696325162) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 8707718983484380266544) (lf 1335431)) (node (lf 31338833174537) (lf 136352529055802) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 954863182198259758) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 1153011673687425032) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3457357) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060967) (lf 6198817661073102192664) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 7822338321638029361206) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 6789194529629104635916) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098979476094877844) (lf 9150485864056349065240) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002018649834406036) (lf 954876376337989696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 747687708834709540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319067) (lf 89620801880094) (lf 1319067) (lf 1319067)) (node (lf 35738356244527) (lf 1116979577060065310) (lf 35738356244527) (lf 35738356244527)) (node (lf 1126020867216195738) (lf 950352989393338382) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2056315) (lf 1062957274937262148) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 8781587032269226901566) (lf 4630683653)) (node (lf 128104447402149) (lf 131948912074816) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 113254932676654) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 7674647250169005228040) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 7527028270378879615000) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 109955995140154) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 1153051256375050252) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080579607) (lf 89620398587928) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 954846692208443416) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 8265060189303468556360) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 828753601639153702) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88521357582479) (lf 13086752814) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926223028280) (lf 927828392979054622) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 792726998475997226) (lf 1843297) (lf 1843297)) (node (lf 17249001663) (lf 8707628904894762926116) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 2617368583) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 109964250021960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 1117005965339246638) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 6493893502061884063756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955783) (lf 3162467) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 819738698957897752) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 1008918473160097850) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 8707655914397899292686) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 819741997224280094) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 7822347340931912024140) (lf 5973286937) (lf 5973286937)) (node (lf 7986798647) (lf 1098971778305130538) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 819747495050919976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 140751649767472) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 6494019617145101828134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677795333) (lf 3195205) (lf 1677795333) (lf 1677795333)) (node (lf 3288686605) (lf 1080980471888609364) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323589) (lf 1080963973643714614) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 140748226920460) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090457404407816) (lf 3408241) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 12282388627) (lf 1080947480969297944) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1117024657037197370) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 801728704534691860) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576596) (lf 89620801388574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297241) (lf 819742001921966110) (lf 136901614297241) (lf 136901614297241)) (node (lf 680011) (lf 8855446078252865290324) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 1062947379332612146) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88859811120682653817520134) (lf 109964249595962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 1116985074618204200) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 738678308946083848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 9002803834970951778346) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548869) (lf 3358995) (lf 1153035865225297962) (lf 548869)) (node (lf 1035920284480454790) (lf 113262784528442) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 8855355982071061905448) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 828750301493657608) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288637453) (lf 1080987068958376032) (lf 3288637453) (lf 3288637453)) (node (lf 8117504253868195217548) (lf 927841584031465526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579047833768) (lf 7674584201973245181964) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3422724115) (lf 3539313) (lf 3422724115) (lf 3422724115)) (node (lf 1466517) (lf 927825091357048856) (lf 1466517) (lf 1466517)) (node (lf 1990867) (lf 954873077803057216) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 1062937482922655764) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595987) (lf 918821190502735902) (lf 2080595987) (lf 2080595987)) (node (lf 1116994424628641944) (lf 954849988058759198) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608356753915930) (lf 9150666047623862812768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283625) (lf 1044936279357980728) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597587) (lf 3490079) (lf 9002947953457562779696) (lf 1597587)) (node (lf 57727649128485) (lf 112161125400640) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 4295442478) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 6789167505832317108232) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3440975) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 7526983234382605828120) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 8855364996966898057270) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 8781442889593360089100) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220755) (lf 3219847) (lf 1220755) (lf 1220755)) (node (lf 34638441930791) (lf 8855355973274968883224) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 1008922871206674496) (lf 729111) (lf 729111)) (node (lf 111830139851395719213236274) (lf 855774099891798052) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1810593) (lf 107213658472488) (lf 1810593) (lf 1810593)) (node (lf 34638576148527) (lf 8855337962174994251806) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 116009886548010) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1062977066146562152) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 1153055660864077932) (lf 13221568645)) (node (lf 128104447402121) (lf 8322023459) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 8322023470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 7674701293364533772296) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3391835) (lf 13758472325) (lf 13758472325)) (node (lf 35737416622121) (lf 819738698689396760) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965263) (lf 131948912050234) (lf 7583965263) (lf 7583965263)) (node (lf 131957302051020) (lf 792721504877281294) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 3691175943) (lf 83567178965016) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322663) (lf 1080947481775046680) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 927851482723237960) (lf 2023575) (lf 2023575)) (node (lf 16712114419) (lf 1098969579281874982) (lf 16712114419) (lf 16712114419))) (node (node (lf 855771900802187406) (lf 123158389325870) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 581699) (lf 8855446048566051340318) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 950367284923760682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140754267586798) (lf 7010555471708161441828) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1117004870861127756) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1117015860944044078) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 738678309214519308) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113260302033030) (lf 3211625) (lf 113260302033030) (lf 113260302033030)) (node (lf 16107577512) (lf 7822239225953552613400) (lf 16107577512) (lf 16107577512)) (node (lf 132506252353743) (lf 1008919572671742010) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 7674728318260832927758) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428896601853558792) (lf 89620399226904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 1080950779504082974) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 9150593979034708475980) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 882802294725836848) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348921001831055364) (lf 1008913531129298998) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 92363272175656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7674476113383164837896) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 8560081975002093977638) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8707664940288851722288) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 123156241842234) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 954855488301465640) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1062937482117349384) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111943) (lf 3424585) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351106279309082636) (lf 123153624596515) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 8707854109071898083468) (lf 1116992771199598646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 6494019602851450667020) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515685) (lf 1116976278525181976) (lf 1515685) (lf 1515685)) (node (lf 102762974726248130400632900) (lf 109959484866624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1153014973027663892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644171) (lf 954870333990141982) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957909034) (lf 86869740568606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810587) (lf 116009886015530) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 140749837697080) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 9003074054247129382960) (lf 1409359877)) (node (lf 31339370061833) (lf 116561319460928) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 116553870164014) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1153014972222357512) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 8855148807692109463576) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656526) (lf 954863184882860086) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727060930637) (lf 1153022669072302092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 8265069170114444247064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 1080987063388209216) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 1062939682751217700) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935570974) (lf 8265060166213724373022) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843421) (lf 129756533358700) (lf 1843421) (lf 1843421)) (node (lf 1711436586065690716) (lf 6494001601647080685604) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 1117002666804314158) (lf 5302214667) (lf 5302214667)) (node (lf 66527500755017) (lf 9002947931467330224136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154239499) (lf 3375457) (lf 3154239499) (lf 3154239499)) (node (lf 7583703087) (lf 918817891967942680) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 927851479636181050) (lf 6510223437) (lf 6510223437)) (node (lf 62129856929839) (lf 936836692953399310) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 756691603112132638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 954873080487510088) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 828755800662409258) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100813471) (lf 13087244334) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 1080950780309930014) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 1071972721200316458) (lf 141302345441441) (lf 141302345441441)) (node (lf 137455464202430) (lf 9002803831672416895012) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 1008919579315667022) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947084) (lf 136347764326446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 801728703997820940) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288457225) (lf 3178861) (lf 3288457225) (lf 3288457225)) (node (lf 1466419) (lf 819738703387082776) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1008922871206674490) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1153035863346249742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560971784) (lf 878294296917508126) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511308765289750265880) (lf 819741997895434270) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885001) (lf 1117004866096398412) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 1071953479075741744) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 100066497888310) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 92367298707496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 6272532570977943535624) (lf 1990887) (lf 1990887)) (node (lf 3490055) (lf 1153018272770555942) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1153022671488221232) (lf 1597573)) (node (lf 31339370061863) (lf 131952334995514) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 1080956277868068904) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 3375437) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 1117024662070427760) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 8855337975369133785142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 7674611223571009454092) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243006692703223812) (lf 3375481) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1351829) (lf 7822320290746845429784) (lf 1351829) (lf 1351829)) (node (lf 134704470204565) (lf 1080976068271767616) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 1153018271562596372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579283) (lf 1080950779503992862) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124557991190806554) (lf 954849988058808350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 950352989259120652) (lf 2056395) (lf 2056395)) (node (lf 9187586568371679461560) (lf 140750240350270) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 9002947957855609290808) (lf 2483134469)) (node (lf 97318121824421) (lf 123158389325888) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 8321974318) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 8560081958509419560968) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 756688304174596120) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 9150666024534118629430) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 8707800028486463782924) (lf 7315693645) (lf 7315693645))) (node (node (lf 1745045) (lf 3383707) (lf 1745045) (lf 1745045)) (node (lf 105015777091751) (lf 8265096191712208519192) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 131949717749824) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 765703206855852070) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10551960982613777367054) (lf 107214597963822) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 7822347315643144585246) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 950356289404665892) (lf 794719) (lf 794719)) (node (lf 17249034479) (lf 6789167521225479897124) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 1080973869248479267) (lf 128105521225897) (lf 128105521225897)) (node (lf 13758980235) (lf 1117004865827602478) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 1153055654153191432) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301985295) (lf 3490145) (lf 5301985295) (lf 5301985295)) (node (lf 532529) (lf 1080947480969199640) (lf 532529) (lf 532529)) (node (lf 7583965257) (lf 1117002666804314170) (lf 7583965257) (lf 7583965257)) (node (lf 61029808201775) (lf 6494001589552452780046) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12282224791) (lf 954870333587488792) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 8855193846986918133790) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 9150666034429723279432) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 1044928582776586282) (lf 8121147495) (lf 8121147495))) (node (node (lf 319523) (lf 107214597996598) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 92363272077352) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214430691488) (lf 950373882396278832) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141303956250849) (lf 8707718976887310499876) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 128654337392778) (lf 1008922875703066708) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082829) (lf 927841584031416374) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 1044923083876270092) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435924489) (lf 3285391) (lf 5435924489) (lf 5435924489)) (node (lf 11289668611578869858322) (lf 927825091356999704) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 1080987063388209210) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 747685509006147604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307817394313) (lf 86865311195166) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622839) (lf 8264961087021922041886) (lf 16711622839) (lf 16711622839)) (node (lf 1007709) (lf 1008919574550937678) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 882803394237464626) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88858040197222780681601030) (lf 4496818234) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 954855485616947240) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1152999579059339272) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 7231916403891613597738) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 8781505959779352690736) (lf 1597575)) (node (lf 57728185999399) (lf 10939760698) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527523827993837576) (lf 1008906378532012078) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 6494001586253917896712) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502150) (lf 3490125) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637904994319) (lf 711652307095502872) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 8265060179407863906358) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 7010555458514021908492) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1499191) (lf 900803496679899160) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1008919572671742016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419117745) (lf 765702107344224292) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269901) (lf 107212987924510) (lf 1269901) (lf 1269901)) (node (lf 35738356244511) (lf 86869740617758) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 140747018493966) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1098986071956291652) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 1153052359242137662) (lf 4630814725)) (node (lf 101716705222823) (lf 131954482479168) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769540) (lf 116553870213166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831))) (node (node (lf 106507) (lf 3424599) (lf 106507) (lf 106507)) (node (lf 3288719401) (lf 7822176175558769311768) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434569) (lf 112155286831162) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 720657313769357326) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 107212584632344) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 8855446045267516456984) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 8855355999663247949896) (lf 2023635) (lf 2023635)) (node (lf 13724936103172250681444) (lf 882796797167697958) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 105014166282383) (lf 109964249595950) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028272) (lf 8265096195010743402526) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 950356289807319082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248936127) (lf 8781415881189735350308) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 954875282128011340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 113258019799086) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 7674485122781442850828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 86871016292486) (lf 3195235) (lf 86871016292486) (lf 86871016292486)) (node (lf 62126769446953) (lf 819738699360550936) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573325) (lf 1080976068271767610) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 1153018271159943182) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759301653) (lf 1080947480969371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 86865311285278) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 8265096220299510841420) (lf 8120901657) (lf 8120901657)) (node (lf 2040055) (lf 140748898172970) (lf 2040055) (lf 2040055))) (node (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 8264961092519480180776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 950373883335802942) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 7010528451209908797478) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 40133852209157) (lf 40133852209157)) (node (lf 7315267627) (lf 1117009268907638868) (lf 7315267627) (lf 7315267627)) (node (lf 114912724033677) (lf 1116992771199549494) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 6272631652368769122316) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1225023082331226124) (lf 3441009) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16308953267) (lf 1116976278525132824) (lf 16308953267) (lf 16308953267)) (node (lf 942163) (lf 131949717749818) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 828750302298963988) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822186296669536392) (lf 107212987432990) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 86865714036766) (lf 12416524441) (lf 12416524441)) (node (lf 679963) (lf 9150593983432754987092) (lf 679963) (lf 679963)) (node (lf 113643491687329514818043960) (lf 1098976176351641650) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 100616656707719) (lf 112155286781987) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912794631) (lf 92367298756648) (lf 6912794631) (lf 6912794631)) (node (lf 1876069) (lf 747685508200841224) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 1153018273038991402) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 1153049059365027882) (lf 90119)) (node (lf 8486322021408760414342) (lf 116559171977274) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 918826691282436136) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 882793497022201864) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315267621) (lf 1117015860944044067) (lf 7315267621) (lf 7315267621)) (node (lf 8707800064226900869260) (lf 954863182198341686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052578913616040) (lf 8707601870102859120652) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (node (lf 2007219) (lf 954846689523925016) (lf 2007219) (lf 2007219)) (node (lf 1728659) (lf 1008916274136809536) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1098966279941685268) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595979) (lf 918823944785068062) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 1008893184392511518) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 1080987064193646688) (lf 1810643) (lf 1810643)) (node (lf 141303956283577) (lf 1062950677867495480) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1153035865627951152) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 112163272884288) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 109955995090990) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7010528434717234380808) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033517067) (lf 3457359) (lf 5033517067) (lf 5033517067)) (node (lf 34637770743823) (lf 7600770210677578252312) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 927841587118587958) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 9002803818478277361676) (lf 1941613) (lf 1941613))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 9150503878454858579992) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 1080980466318344256) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 882795697656070180) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220749) (lf 92369916002344) (lf 1220749) (lf 1220749)) (node (lf 34638576148511) (lf 9150485867354883948574) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 116010289201200) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 1099005863165591656) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222821) (lf 10939760704) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443753096) (lf 954873077803057198) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112159649513604) (lf 3490139) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288719401) (lf 83566776401944) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 136347495432250) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 801728704132038670) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893331) (lf 89620398735384) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1116976278794076184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 8265096218100487585864) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16443662549) (lf 140748629737510) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771900802154638) (lf 131954482479150) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 614467) (lf 9150593953745941037086) (lf 614467) (lf 614467)) (node (lf 141302345474209) (lf 950373881993625642) (lf 141302345474209) (lf 141302345474209)) (node (lf 140754267586750) (lf 7674638258362913259556) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 11208302727) (lf 3162431) (lf 11208302727) (lf 11208302727)) (node (lf 3959808043) (lf 112161125793868) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 123153624596526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 747685508469276684) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3260777) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1966257) (lf 8264961083723387158552) (lf 1966257) (lf 1966257)) (node (lf 123709085556937) (lf 1080977167783411770) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 1153029266276384782) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 83571205759000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 1116979577059917854) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 1008918475039309900) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 936845490254381104) (lf 2023655) (lf 2023655))) (node (node (lf 11342749829) (lf 1080963977066709046) (lf 11342749829) (lf 11342749829)) (node (lf 125908377247941) (lf 918826688061063208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8707655927592038826022) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 9002812845468741419056) (lf 1106053)) (node (lf 31338833174565) (lf 123151745310778) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 8855446054063609479208) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1098966279136378888) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3457353) (lf 92919001325701) (lf 92919001325701)) (node (lf 1351139265060618276) (lf 123156242071648) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1695823) (lf 100063880151094) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 6789167508031340363788) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 1515669) (lf 83571205734424) (lf 1515669) (lf 1515669)) (node (lf 102762089264516544363790356) (lf 927853678659469376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 6567833605142233874452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302683) (lf 1008893184392323102) (lf 1302683) (lf 1302683)) (node (lf 11585104751532957909018) (lf 900806791725056030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728715) (lf 950352988990685192) (lf 1728715) (lf 1728715)) (node (lf 9445854497302812360920) (lf 1044939577892864062) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 1153051258790969392) (lf 2483101701)) (node (lf 57727649128457) (lf 123151745286179) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 123151745237038) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 6789194527430081380360) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585063) (lf 9150296712871999160344) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071971074416623758) (lf 8855446061760190873654) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389533805) (lf 7674728317161321299980) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 8855364980474223640600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 1117015860944044096) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 1071946882005975076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960965571011592206) (lf 1116999921246863400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11732417495893667069982) (lf 8855355976573503766558) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832804045) (lf 134154579869812) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 954873085252239432) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291179273090748661770) (lf 109959484866606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 1153035862943596552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154239495) (lf 3408225) (lf 3154239495) (lf 3154239495)) (node (lf 4362477609) (lf 927825091356901400) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 954873077803057210) (lf 7583965261) (lf 7583965261)) (node (lf 62129856897071) (lf 1062937482520002574) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 918823944382414872) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 8855446071655795523656) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004498644) (lf 855777398426681386) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15100813465) (lf 100059450884131) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1116979577328959518) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1098994318964588586) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249018097) (lf 1153018272636338212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 1117005970372755534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 100059853570102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899593) (lf 828750301762093068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435940873) (lf 3195245) (lf 5435940873) (lf 5435940873)) (node (lf 32439284424723) (lf 83567179153432) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008921229322191048) (lf 1080980466318344250) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 9003056021156922195982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929301) (lf 107212987285534) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511308769138242289688) (lf 7379517371482252951582) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564270233) (lf 8265096221399022469198) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393833) (lf 1098975076840013872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724216359) (lf 107214598537270) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 900812289283194920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 7231979457584931782704) (lf 1138823)) (node (lf 26940786663433) (lf 131954482479162) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 100059450884142) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 7674584199774221926408) (lf 15638241477) (lf 15638241477))) (node (node (lf 756688309476966532) (lf 3391821) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994343) (lf 131954482577520) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 9150485880549023481910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 8707628891700623392780) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2007205) (lf 8265042148516679974936) (lf 2007205) (lf 2007205)) (node (lf 9003002018649834406084) (lf 1117004865827602496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 8707800032884510294036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579275) (lf 1080971123556745246) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1008893184392560670) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 950356287794053132) (lf 1663131) (lf 1663131)) (node (lf 9445854497302006923448) (lf 936856485370658884) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1153035866164822072) (lf 4630618117)) (node (lf 101716168335525) (lf 131948912050211) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 109955995140142) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 8707655911099364409352) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 756688304577249304) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 1080963974449463350) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 1153035863212032012) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295408773) (lf 734173610880778264) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 8855392002071987912728) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 136347764326464) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 792724804620124198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 13086703662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 8855364983772758523934) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 1062965521542905892) (lf 778319) (lf 778319)) (node (lf 17249034431) (lf 7010528450110397169700) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 1117002671837872200) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 112158508154926) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 720654015100207116) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583834161) (lf 1116976278525034520) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 109959484866618) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995278) (lf 7010510423617259749390) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159239) (lf 1008895936929988632) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 9150341752166807830558) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 1080973870054113352) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 1062942981286101034) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 107214598045750) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 1008898681950552104) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430625952) (lf 1062946276331118640) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141303889133792) (lf 1153035864822644772) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 1677795335) (lf 3547567) (lf 1677795335) (lf 1677795335)) (node (lf 128654337392778) (lf 1008922871206674499) (lf 128654337392778) (lf 128654337392778)) (node (lf 112713566560397) (lf 954863182198292534) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1062937482385784844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5436219405) (lf 3342703) (lf 5436219405) (lf 5436219405)) (node (lf 11289920813158002606098) (lf 954846689523875864) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898653896) (lf 1117015860944044090) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 765699907515662356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6789122479188201341064) (lf 89620801339422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107875993) (lf 8855256897381701435422) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 1080977168588996686) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 936846589766008882) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120685952419553314) (lf 13086752826) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302198343) (lf 1008898681950699560) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 720657313366704136) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 8560081977201117233194) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 9002866888664269963312) (lf 1204363)) (node (lf 57727112241161) (lf 13087244346) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1080963973643681838) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652502148) (lf 3539277) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060943) (lf 711652307900809240) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 918834387863830582) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 7231916387398939181068) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678253408260) (lf 3506553) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638441930803) (lf 7600977376260437671960) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 1080977167783411776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014928) (lf 792723705108496420) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805747853) (lf 107213658374184) (lf 10805747853) (lf 10805747853)) (node (lf 35738356211759) (lf 7527172388865490616350) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 116009215361044) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 140750643003460) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1153051260133146692) (lf 9463472261)) (node (lf 97318121824393) (lf 136347495432227) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 123151745286190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047))) (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 4362477615) (lf 8264898033328603856920) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 113254932676666) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218402152652) (lf 738678309348737038) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563219) (lf 878301993096364056) (lf 2080563219) (lf 2080563219)) (node (lf 105015642841255) (lf 9150593950447406153752) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 9150503904843137646664) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 936839992696242214) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014032031887) (lf 112163272884270) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047669808) (lf 8855392005370522796062) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 950357389318963242) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846348479) (lf 9002776810074652622884) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 954875284275494988) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 1008922871206674478) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487591464) (lf 1152999579327774732) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 927828394254614662) (lf 3309923) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703081) (lf 7379517368183718068248) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 1117004865827602490) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 7010564466812788293646) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 31337759301641) (lf 1080971123154092056) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 86865713938462) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 8855392030659290234956) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 801737501433020464) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 8855256902879259574312) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 720652915320127496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 6789194543922755797030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751668233) (lf 3260741) (lf 2751668233) (lf 2751668233)) (node (lf 2885984269) (lf 116559172304980) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323533) (lf 100063880101942) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 6493992581253686394892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1225023082331226120) (lf 3457393) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1089971177395601554) (lf 83571205685272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679955) (lf 136347764326458) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 882793497827508244) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576584) (lf 900806791724818462) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 900806791725006878) (lf 16711622825) (lf 16711622825)) (node (lf 1007691) (lf 1008922873085821012) (lf 1007691) (lf 1007691)) (node (lf 13872496543862660726840) (lf 855785095008075832) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 127005875314855) (lf 112161125400634) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 7527172394363048755240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 765699906710355976) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 8707691958588081111082) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 9003074050948594499626) (lf 155655)) (node (lf 1035927981061849222) (lf 116561319460922) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 8265096200508301541416) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 936836692550746120) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325703) (lf 3375433) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315267597) (lf 1117015860944044099) (lf 7315267597) (lf 7315267597)) (node (lf 8707854109071898132620) (lf 1008906378532094006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 6494001588452941152268) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 3178869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443138213) (lf 1008889885857677336) (lf 16443138213) (lf 16443138213)) (node (lf 1744981) (lf 1080973869248479296) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 6494001592850987663380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 918841536971112478) (lf 3959676955) (lf 3959676955)) (node (lf 67623924949035) (lf 1080950779504181278) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810635) (lf 1117015861212676192) (lf 1810635) (lf 1810635)) (node (lf 141303956185305) (lf 1071957877122252856) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8707908134668730171440) (lf 1089541)) (node (lf 57728185999397) (lf 113262784528448) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 112155286781998) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585067) (lf 7822131139562495524888) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071971074416656582) (lf 8265096208204882935862) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584194667) (lf 1153018271025725452) (lf 7584194667) (lf 7584194667))) (node (node (lf 1253525) (lf 3391869) (lf 1253525) (lf 1253525)) (node (lf 93694038668630720082395158) (lf 918817895189413912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679959) (lf 1117009263874179136) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 936838893184614436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1810573) (lf 107213658521640) (lf 1810573) (lf 1810573)) (node (lf 34638576082975) (lf 900806795214782494) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 116010423418930) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756268) (lf 1099008062188847212) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 8322048064) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 1008916274136809518) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 83567179055128) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 8322023482) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 828750301896310798) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671562903) (lf 83567380529176) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 756691601904173086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 8855392028460266979400) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 792727003643379754) (lf 16712114405) (lf 16712114405))) (node (node (lf 855771350710796430) (lf 136352529055790) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 1008893186271871006) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 1044951123436044330) (lf 141302345441489) (lf 141302345441489)) (node (lf 140754267521214) (lf 8560081973902582349860) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 3154468875) (lf 112163273277516) (lf 3154468875) (lf 3154468875)) (node (lf 100344237589254090412032012) (lf 1117024657037197358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 765699906978791436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739465) (lf 3309929) (lf 1006739465) (lf 1006739465)) (node (lf 16107577512) (lf 8855256894083166552088) (lf 16107577512) (lf 16107577512)) (node (lf 132505178579145) (lf 1117005965339246650) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8707800029585975410702) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988180) (lf 107212585271320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511056563710617518104) (lf 86869740470302) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711950553) (lf 9150666036628746534988) (lf 16711950553) (lf 16711950553)) (node (lf 2023607) (lf 1044931881311469616) (lf 2023607) (lf 2023607))) (node (node (lf 15369314469) (lf 1080971125167358006) (lf 15369314469) (lf 15369314469)) (node (lf 117111747289221) (lf 1008898681950650408) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1152998479547695112) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 8781442903887011250214) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 7674674293757002055728) (lf 1138821)) (node (lf 22542605918217) (lf 123158389325882) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1008898683830009896) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 140748226887688) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3490121) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351139265060618252) (lf 123153624596547) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 61028331806735) (lf 7822320307239519846454) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255266859) (lf 7010528436916257636364) (lf 8255266859) (lf 8255266859))) (node (node (lf 46730922074131) (lf 3342709) (lf 46730922074131) (lf 46730922074131)) (node (lf 2007225) (lf 7527172385566955733016) (lf 2007225) (lf 2007225)) (node (lf 102762974726248130400632852) (lf 954875276826345536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 7010555462912068419604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957843482) (lf 918821190502973470) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056403) (lf 950356287525617672) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360888) (lf 1062953976402378814) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 1153055656837546032) (lf 4630585349)) (node (lf 57728185999369) (lf 123156241842240) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 131948912001070) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 7010555456314998652936) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3391829) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 711652312329994264) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071970524325265550) (lf 9150593966940080570422) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194637) (lf 8707745985290935238668) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 123153624596544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 1098968479770247204) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777399830) (lf 92369916493864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 17181597856) (lf 1810645) (lf 1810645)) (node (lf 1711436585663037532) (lf 1153012775078117412) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1008916274136809539) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 954875276826345518) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 9003056017858387312648) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154370575) (lf 3440993) (lf 3154370575) (lf 3154370575)) (node (lf 401449) (lf 954846689523777560) (lf 401449) (lf 401449)) (node (lf 62128917192777) (lf 1008916274136809530) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 1098966279539032078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282159251) (lf 918841536568459288) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 7527028273677414498334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 9150593976835685220424) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 882798996190953514) (lf 2023543) (lf 2023543))) (node (node (lf 123156108132504) (lf 100066497347638) (lf 123156108132504) (lf 123156108132504)) (node (lf 46734412161093) (lf 819747494782418984) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 140751649718314) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 17249018081) (lf 8707691955289546227748) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 11476942986) (lf 113262784905294) (lf 11476942986) (lf 11476942986)) (node (lf 100344827939109294114897932) (lf 900819985864540214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899561) (lf 882793497290637324) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219407) (lf 3162479) (lf 5436219407) (lf 5436219407)) (node (lf 63225878470707) (lf 900803493190123544) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823360118984) (lf 1117009263874179130) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 1153055654555844622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462601) (lf 819744752982736926) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 7527091324072197799966) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 954876379022393422) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 140749300826160) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724199943) (lf 4295442467) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 918826688061112360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7010402333927667777544) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 6789194546121779052586) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8560145030894435418160) (lf 1204359)) (node (lf 57727649128487) (lf 136350381572154) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 100059853537326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 3440973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 136352529088632) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 900819989354315830) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1153014972490792972) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678253408274) (lf 3424633) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 2007189) (lf 8855337958876459368472) (lf 2007189) (lf 2007189)) (node (lf 8117540287063797563540) (lf 112158508154944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314353) (lf 9002947938064399990804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805797013) (lf 1116999920575774750) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 1080950779504230430) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 1062965519932293132) (lf 2056347) (lf 2056347)) (node (lf 9445854496202495295672) (lf 1044942876427747396) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 1153051259327840312) (lf 2483200005)) (node (lf 92919941079177) (lf 131952334995520) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 112155286831150) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1153018270757289992) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3539285) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 7379454317788934766616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465229) (lf 1116992771468492854) (lf 5436465229) (lf 5436465229)) (node (lf 110016824881924623630630988) (lf 8781713105571002810380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 9150539907251877609496) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777815) (lf 7822338331533634011208) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 801732003874881574) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88521357615247) (lf 10939269166) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 9150512888952648220702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 950352991003951142) (lf 778271) (lf 778271)) (node (lf 17249001711) (lf 8560054952304818077732) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 109962102538312) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 1008919572671741998) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 6272532573176966791180) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 925745) (lf 83571205586968) (lf 925745) (lf 925745)) (node (lf 101553901350691461298487368) (lf 954875276826345530) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13503521126143666995246) (lf 7674611224670521081870) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6715326495144419672198) (lf 1008913529116033048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023607) (lf 756691607138664478) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 1117002667073142856) (lf 8120901705) (lf 8120901705)) (node (lf 7986896951) (lf 1071950180540858410) (lf 7986896951) (lf 7986896951))) (node (node (lf 417827) (lf 900819991971561526) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 92367298609192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 1062965522348212272) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162371) (lf 9003074047650059616292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899020807) (lf 3178821) (lf 4899020807) (lf 4899020807)) (node (lf 3288686629) (lf 1008922877850550356) (lf 3288686629) (lf 3288686629)) (node (lf 130305886871693) (lf 1008906378532044854) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 1098966279404814348) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5436219401) (lf 3375473) (lf 5436219401) (lf 5436219401)) (node (lf 11289920815357025861650) (lf 1008889885857628184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728595) (lf 123153624596538) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 792721505279934484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969714099905612644488) (lf 107212987383838) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136901614297257) (lf 9150404802561591132190) (lf 136901614297257) (lf 136901614297257)) (node (lf 778267) (lf 1117005965608026190) (lf 778267) (lf 778267)) (node (lf 13872496543863466164280) (lf 1044932980823097394) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811084653856798556166) (lf 109955995090979) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528711) (lf 1080956277062369320) (lf 4899528711) (lf 4899528711)) (node (lf 1990851) (lf 7674512142180183867400) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8707655929791062081578) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 1153029268558086192) (lf 1335435)) (node (lf 31339370061861) (lf 109962102112320) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 1116992771199516718) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 34637770743847) (lf 711652308303462424) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 7822347328837284118582) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 7674638245168773726220) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876947) (lf 3539321) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 7822338305145354944536) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1117005965339246656) (lf 729159) (lf 729159)) (node (lf 9445818464107209818288) (lf 801730904363253796) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1319061) (lf 819747502097350696) (lf 1319061) (lf 1319061)) (node (lf 35738356211743) (lf 7822320294045380313118) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 950352989795991572) (lf 8389402717) (lf 8389402717)) (node (lf 8255266875) (lf 1044949473497514064) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 1153051260938453072) (lf 10000343173)) (node (lf 128104984289447) (lf 136347495456832) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 131948912050222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015))) (node (node (lf 630797) (lf 3490135) (lf 630797) (lf 630797)) (node (lf 401455) (lf 8855193843688383250456) (lf 401455) (lf 401455)) (node (lf 62128917192783) (lf 116553870213178) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 747685508603494414) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080563207) (lf 89620398686232) (lf 2080563207) (lf 2080563207)) (node (lf 105015642841239) (lf 1008889887736987672) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 918844283468480584) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798484) (lf 1044926383753330726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720663361889681550) (lf 113262784528430) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926222979120) (lf 9150539910550412492830) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 950360687853895722) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846282943) (lf 1153014974101405732) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 79187223900077411688054791) (lf 3391803) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8560118009301034123400) (lf 1080976068271767587) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 116556554731566) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 720657313635139596) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113259295359110) (lf 3342691) (lf 113259295359110) (lf 113259295359110)) (node (lf 7583834161) (lf 7527091320773662916632) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573321) (lf 112158508154938) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 7010591488410552565774) (lf 16175194319) (lf 16175194319))) (node (node (lf 31337759285257) (lf 1116976278525206552) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 954849988058660894) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 9150539935839179931724) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 828759099197292592) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466531) (lf 954870335600754742) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 9150404808059149271080) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 7010555472807673069606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 4899151881) (lf 4899151881)) (node (lf 7315218469) (lf 116561319788628) (lf 7315218469) (lf 7315218469)) (node (lf 130305886822541) (lf 900819985864589366) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 6789140486433576091660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1225023082331209736) (lf 3482023) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1515699) (lf 900803493190172696) (lf 1515699) (lf 1515699)) (node (lf 1745107) (lf 918844280247222336) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 936836693356052500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161560200) (lf 900809546275553310) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 918821190502924318) (lf 16711622809) (lf 16711622809)) (node (lf 614427) (lf 1080980467123880020) (lf 614427) (lf 614427)) (node (lf 13872496542763149099064) (lf 882806692772347960) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 819747502366670982) (lf 112163272884282) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893181639) (lf 8265042157312772997160) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 792721504474628104) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 1153022671085568042) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p33164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c887c3510f2944363a187470bf1442e3ce87a8a2131b6436d85f8a20f15bc0bc51059266232a881c81b035d43962a784f921c9440682a90ff877243f646990fb91aa21c287cc56b0ce61e5287bc8cb20a904962aa85be823f049408f8024a1eb16ac879c5670f9e174a878c3ff088543be83887a8a1db24a449350eb8b6e0e6c0c381aea1d301fc6ee48af915e439e49488889163246445850e58a1e059c45789291021438e4578929103943860a38178a1bf1ea42df9071a0e2249a86ec75b0cc217e43d186d90f85436e0a58178a1b3034407e50d791aa208a86ac07301f9434e46988d5123943461dc90cf903624cc43450cd82961d9c1a450cb8eb643263a485610f21431e2af85af0a2d43162d683dd0a2d190e1b1855b02d1190632186410a89430e3b387c48fcb076c32187e48beb17d42f480650405430648e90bf91aa205a85ec6110cf9108630a84210d010ab6191862f055942ee00680c4a1731c5c17150b78d3209c285ac70d0c2218ec11f867ca1671d6c3c950b186361dcc1b5433f828e0cfc1d850af8c7608fc46f50a98166128406d80690a89421e2998535210d429638382e2a14306ec1d84e4b8ebe39162b586790f250ab60e8820d055a07d271dc3c108c60f6a71cc1a7208921fe464887e9c4f20c44134df788ea16626c8c3c10a120f62487c55f0a891f9603882048f2f1f94487478f8f1e14d43cb48478d261afa3ebc7d700150cf619e8e3103b2211c19e8e3103b236441898df71c7200c401c8de31c8a38ec724827b1c4d38ee23f90a89c730cf471881d91b2238e4724828704f6378c713ce2704eb02ac0d3819b016e09d435085989c730c4c6fb90a11bc6011c18a83010616392c71c8e3b214a42a422d847f1c8a182c856c7d9214542a66c890a8a157242449188e2a153069c0cd90a78d2e1b12852c5070a1239141f8c3c708fe0fc2851c3c10c1614241ed50a1867a38c413c8e270d32076413848478bc21874724828704f6378c71380ab04e9206649088468fd305a43f48818a13f164c24349118e7e243608d884b8fc2243241dc84b122220ea84ec06d0a89425e1e383f0a12b01c42a24e478f421ca2485c87d0fbb23cc48547d982061c840eb887710fa1f643ee88471012242c17a873d06ba046246fc06b040520c649088308c7b17743f288de894b0f2403684a50c7a1022721c6bd0d2f1a5434b8598901705541a6433d862637dc1858e3b03b2202c11986a31c8a42a484b8e43212a07a4006820303fe18ec18d833d1c8e38e43008103062a392c28487730e42428417a5097901642a4852909ca12b0c4c6fb86211c96202c11986a30c2e10fc84b830b1c76391c3b985fb0bbe429c71390a91c8a00e41e081d90402080c029806b1be2028c85190951c860cf471c81030e42002c39e909f0fad428e18d83131bee1884725880b04661a8c30b843f212e0c2c71d8e470ee617ec854909d1c860cf485150a78466076485350a9846607640ea8e27214f429c0f485e104e1429e006800f040617a413950a58466076484a8e2704e209bc2f0800f03d142561c29094a14738e439082f321431cf4423909f9242241a84ec30b1c76427418e9094a13b0c4c40582330d46391418a83011bee392c28480391c72040c17988470fb2201408d480b90160c5472542f382060bca84dc8471242215a84cc3c7009e188c1f650978a0e14247229093878e013c31183ee9c3b1c44172480ba12638723f0c7e11015424e8499095860238e241cc9211071424e0e983131bee0c2c71d81030e420c7c17a88470fb221dc48390930d4639141e0860b0072142439e83d90ed61dcc2058e471c9a1c5c3415093861638ec18f81d30e420c4c6fb810305ea211c3ec88e10412092472385ff0ee618b432b88498dce0b922c3c8330917248c424444583ae086c18f8445000e0bd2242c48b0b0e1212848c55f211f16bc28c487b922221ea351c1d9009e188c0f440b78d4602dc13a46c78b4e15742e846c38d8617843634e2583aa016415081f69bdf1fdc071c93310350386070801501c537b602b862d03ed37ae2988191052702dc2cc42919bda0a4471282931bdd0a4614d82911bd537b67178ded054a3882846c531015e02cc2cc508b8efa42261de8917123221b2843c5cb0b922d363e18593094d1a163428b4d174a193c5d1508591fe2232841caa11556193455646858d0a2d543268b528d0b19443298bc88d071a142ef8682a1030b7c1638ad2a0ff13fc2ae85449c2f085c1058e16a0fb136c22784a8885f06340df4421885e10842a2507b8d4209ca222c62d03f110fe2228533087d1a7634e869b0b3141e62b6817aa0ef063c0c88024a0eb15b40be5073919a197e49488ae8cbb197c2ec865ca0e324a446644678892119a837c457095d229e0ec81db04b91ec62a287b10b311ef62a287bd0b311f9e3f388a6a0db0dec097817aa0d70ffc22784d9095141a626f84ad87fe12b2833c3ff09be12a2832c4e50b52173a831c44f090141860b4817f903624cc407417582fe14dc0ba505f816a09d282ec6130cf5416e0498440a0b3156c1ae8778a09f0e7c827505786f605ea82ac5b30a92166c2df5053831a0702828c59d09961702827c141035d41362d985b51ae1412e2d984d50aaa170a824c59d0b66132c823c5550b75411605480ad0b31) (ReplayFast.packedGroup 6 0x12562da849483c707440f1486390ea218a448c8d511211fae46a87ea80bf235402f47ff91aa1ffa447c8d5111d22ee49188ba918f248c4844879924621e2403c923100d20a64918828918b248c476489991fe226241fc8ff107d1ff647f87fc900724644014837923220da44ac919122d1c8e4948722910724a444148859252225241ec9291079219e4998884820f24cc083485d92662172420c93310811136433844c9187219c47a48c190ce23a2440c86711010ff646483fc8fe723243f9485b91e6216a404c8f31011177649085dc8faf24843eb48bf924223ba432c92110c91c8e48287228bbb23642ee48bd91ba177245dc8db0bb9160e4638582912323142c148859182160a441c8c30b0514be45e852e900722ec29747eb917e14ba226c89108990ff644283fc8fc7220c1fe41079006041a02fc7eb00bd002e3f1800a8fb71f6c00551f78c5a07e60e981f88b7716cc2dd51f5828206be2db81aea3e715542dec5b30b7944be2af85ad225d46d60c681c9028e070282cc75520b1413e2db904ea2fb15bc8da50c7839a45f2851c4ff218d41ee01c90a29c970ddc72548df83b6237a82fc1dd20f50fa61e383e887df0f1c1f747298a061ca270ac1dd20bd042e282810a83d307640f4420583b60812103c1db040d09be0ee826e8407076c101420183b608020ffc1db03fd147627f851c8a2f13fc28b451b89fe146a22cc3cb08b10fae1e383ea87db0f1c1f6440987921022138c1dd04e109ce0ee8272867b0cf470a42fd83be0bf28d1c5652345391e3b08e46a15f076c85740b783ba02da832c56520c947c62d591ef8fa2457a8f6c10d035144363d187a10db64374886878ea3d71f343ca51e9831a0ebc0a981c68a3315842d784ff026614628f3c4010a8947960d6857f092514663a48518a3c704ec823c5550b6605a48a190468fd315543f49054a3c3113c24347e98fd2235a8efc6730f19477601e8094a3b704ec197441b8ca6106a8ecc3ff0a89475e42f881ca3ab111c05c8486a3a70f343528484a34716a427285d08baf13ac2eb488ba346222a8e6c92f1137235444d50e7913e24ba446c3f508ce106440bd0e7112914563c887950e86437220dc4ff0106156c1b291cd0a5a14a40b48815102e23fc46a888d123a106c3bf83cd0e5614528e8c8ff0a52223420e51b78ab60d940418653236d16fe2d985be924f154c49351cf86b61d543bc51cd89fe156c1b28653239a1df4295891b123a23fc46a888d102e106c0b183cd021a145a8e6c55b06ca020c32991cb82d243043be51c98b52136c2404927924e1ea28e3c9150ee946161b89184a38b16dc09c81aea38745040b451c1821a44c28dfc10d02f1206e291881aa37b246444551bba286058a8dcd19702d1204e409891910da0ee28dbd1ad02d146d63af83790f29449e3529126a35702048d551b38ece0ec28d8c35b235f1d543be50c3875e430a443c16b110d143627c850ca2f716dc8bd481b8b6e0ef4434886d1266246440d8917035e46b6296877ca357465407e888b12321fea8d4c3f50839469e0b587f6a34b1bf448b91a3923223ea8d0c35305b60ef28cfc75b0f211f7e00588c90fbd04962db8124a33b01f40b4519b87fe44d245ac54102ed227e46a88b4900321d4400416b9266227a0b1c16b0a46058a8ccc85110d1465e8a0886ca25f13fc89750c589fe43128cac6530aae02041fa84bd08393f9e46b8fdf90e60efa47ec8ff11f93b4e29b85430f210aa67ec8ed305523f9a717ce2f1fbe083c7e15193a1aa05ea8c8c873077912b627084ac908b23fc422513d8b6e44f28c7c3712199249e3bc8347868e249a8c6c39b02720ee486790eaa25716dc16380cf22560eea8c5d0ed10d546268b98778a30f113c2cc516189fe16bc8b04347925224521a2c3450a860d1a8a6d14d0ee94616094814b2307158c0bc518189f21cd4287517f82a60ebc829517d8ad2452e0a58371229545ee0d79179a19e0ef28bbc49f01c145d683b81a8a2e7197c48a50df8b66154c2cf90dea12313fc84851718ada05e242fc92910bd45be27c83cf0a1545b601e80c490a324cc428516b922a1de28b4c3f5117324cc45c852ea2cf1d843b285f8a2cb0e7c868912ca11f13fc847516389fe458609485630a31457e27585650b9d4576378877c90e721d4439515b858e0ef2452c8ff1149456603f81689bc301fc6f05157889e129a8aac5570c9a1df28a9c0b901f516ee2a884cf0b7519fe31d867ea2a34114012514f80fe37fa8a6c5290839452e0938178a29316a427485cea28f14ac0b2514580fe0592889c55109a216f2469c86910e224cc46a881b11a6444c0d74125824a04e446b81af104b21d441248539232214a8a1c8cf22832464409513f8b5644c289ed0d1035d44ee49489270f5544e643488711266235440d88d3035e15d42df5137889e44d636f84a6a20716cc0c385bd119624cc09c83a722054416882881aa1f71e8c3d085f89c8f140c7234823904643ec1dd513389fe16b428c513189fe1462897c3dd0a2944b60a090eaa25721c486b81b0a253184435f5127888e1222892c4ff0a29448e46a88d2a24305fc0b3511f827243aa88ec0c7223706340e3409d8806151204dc09b001a027286ec66921b944661aa83bca22f1b2437d51158b06124c46189291141444e29185bea223)) (q (ReplayFast.packedGroup 6 0x4ce62ad889522821df42968166a66f01fc7065335879e4b32999c4e30ba949de2a687350b4649da998c4e90ba94cbe31e882ea65b15942e94e55a1da1ea26f4ce551bd203c4761532b89aa1702994c39f02824c9e47783b887c7024c1ba814b20e904c61f1813121454c968829300a6471cd43bc53218ad619cc21d510d8eb61f1488687c8a63f18ec103531da1da207298dc00f012d482e2a5920aa63303449065317859603f298ac63d00ea002a989d24f092d46761b2919ca623137425551dd80ca4772987c3cb0b311dee27c85a306ba1d5403f873502d2203c40890bf1172197c48e850b081a1dea986c44f11b94c2e83690d320a94c2604080fca60f142c982c3cd09054c0e46b880101f94c062cd85bca5ff038c46588daa5fb441482a52fb8e6a48ea97cc0cf01f94bde3ca87c50f921d1c97ac63521f548fe03f864d247d4bce267859b11d94bc61d480cf03654bbe87d87c2a5db4154975c3a5030e232c07191f4a5d3061c973c3a703614b9603e8365208d22f645e887f07ad19c633883df08754b8e03e92df06ca2474970d0bf02d14b7e1b2864f0efd49fe068927f09294b7633c8794a5b703440d652d983d20034101501f8442404a3f4c07d0fd1249e03e89269e27407c2848f12a5af19d43c746e38dc61b842fc41958f861f1436483952592125a06bc19501ae06fa96ac4090a8940f61e7903ca4db00f493652d3924a1e92968c0d124494b3e285920908dd4b362d084672412142a965c79d10cd4b26454882503611fae3f5891ca50b4a140d65241a4822072963c61f07d1218e4318930a58b1f3c8cf52c3904a247a960d077004a4afe06081a8a57b448c2df52bb86f605d295cc14901314ade4008930a26f137489b52b587fe129a959c087029205da958c57d08d54abe44a91bd20a1498e44290ed0d56498c232528b810e052494552ad8a6a150c0bb52ab80920faa954c54302f14a9e2ca8486a54b187c1f752a38ade19d41c08794a5430fbc30d8486a53f01ac103529d8ee63e1294dc3f524a54a662b7837f0a29418e26e9062a29b0204329914ca52f238432b45158eb6145294ac75b0f854a4e24b80eb0df54a46299854102f51136226800aa51f19bc2fc5117835a031c0759117095d48768de889524394a3622784aea51715bc1c0817aa513188c84b5287828e05f2942c52b09254a0e1d2818723e94a0624b84950a5649fe2bf81aca4fb0ffc2785215a42a41e293dc06504b549e61e6872b224911d627f85990a2e06a40248475248949661f99258a4ef4624287527580920fb2939d0e70f4947b6442865f08de143405c91eca4e304e4068816524df4504451526d814e0312915c67506fa48aa935c4eb0b5615942e851f982a647e2934c3f501a2228c933d1bd083949968de8418a28f107c20e8509228d42ce2b586792165498e2be87a4a42b15ac2a08543088248543c951c3a386228a930c1530ece0ebc1a452398ab21cac28e83cd083e48e420c48b18a1622c4451525f83fa1da4322525d8086025a92dc767075e1f2a92cc073088149463cc9250a4af018404b52558272494e06889049db7034c76d52518f8a1f0c1ca86c903661254927c8a510410276034809ca49b14b43bc524b8eb61e52924c53f0f29491e32384408ec711442fc47298ec60bec3945245a08a031248cc55d1231490e3959130a483197c285523fa44e43048d7403f807e025a2f5c61320ba17ac3a6523d883e0be6457850a829f053c17c5229818248a2451c81f1146241291dd2272182416291cc52b0ee605a291bc03d018a005404b52358d4a1be28e0c72b238148ce34e84a308b146be1ae91aea463054c1d7876706993ba636780d31dd148be0608024a45b0f3c90751eb8eb647aa915c7cd0f1d48563959214a453114c241522782760d740b4522587ea124a911c657244322ec471521f80860faa90ec735243719348a652198c321e4a90bc6190d7d48561e6850a922f055448b52138ace1f4c2e7521181c6232c2df520f8b361cd482a9073a0e6142a906c0e30359482e1e7850d08ca482644c88b28fcf1f9c48051758b5645d2903c14d0049481635586f8a40714dc2175201879e3e628ffc073083147f6323879285f30be408551fb8c3e0fb28fcc3af038145ce8b9850aa3cb031c1fa8496a3c71b3c24b50e58a9e1cd42d1850f21ca197c296916aa35716ac2e8519b8afe124a89cc14d0215444e34e86e4a2071f7c45e480b8c2a0fb20fdc1fb101541468288774a1bb193420f50b78fae2012836c73520b138ee0b491411c75414629484169c77233c2e14e1781c637b646585c2926715f43d549298c2a0fa2493c35923c5248e01f80430a2d24860aa80670a8924662d385ce922f053c012490982d6224a28ac7cd0a2924162da91e491ff16cc82848f58b3e249a479c4bd235523be2d9913891a716cc46948ed8aaa440a474c7cd21b92376270919a91b716cc88948d983ba42da46ac6071c75085610a8e1685e7075c17948c9843a37b243ac56320d906c62db81b083e7074c0f945c38b66170a17ac1d705e90bde0eb82f683ef074c0fb41f583a607d2136c1d504d90f5e1e083d687b30f041ec43db87820f6a249c5b50925143e27c850e8a1713e428545c18b6617020dac5b7036906b62db81ac836716dc0d944978b6a125a248c5b50921) (ReplayFast.packedGroup 6 0x14f40bc52a98a6a4aa2a19c5890b2e06a2a18c1df03b60d2a45ac533116950be030803d013150b60938e1b0b5e158ca0f861f07da248ca15c30f02e945b60c8812706f645b40ba5429831e077c17e85f720ed509e27c85a111051dde2ab85a5079e1cd417cc2f9082d14863bb85210efd50962d0854d0c9a0f3c8b9d1730efd4b2e0c392ca9c6715347194971818a06a24b7c96f12e20092a11c149011205daa10c0932575507e094908ea83b049c1bd8178a83712d422486ab0c9a225aa0cc56509be1742a0bc72b2825225e2ab85a50e6a0f3c957889708c9504e2d59412a1cf169439a83cf2216439c28554158a661742a09c55d026644c2a08c2d3076d4d061e693f4a5e316949a6519d8ab6467291dc55b247548b62a8922ca5bf156c96f512b874244aa13ac1dd04e9489e9a19340a41f050497851af8a92483a3f1c55b235d13f62ad9226820f13f4083472389f61c8a1e1c3c30fc50ff61e183fc8717187c1c551dd847a47729bec5a926f94d3e2ad934e816302c413752298b6248a2962c5672589235601a88d48a27157428953a1839a4e82a07c823036150362dd84cf0f8f23443b2c8fd0df91d863b2876121f644243e3490f89fe243aa05c4b907ea1242a04c0e30b6e1e7487581870a4e219aa03c4ff0b5e48ce2cc80b3246543860e490e092132424232531780fe4c5aa02c3c70b5e500e0998516a80314041e4856f0eb615129ffd3fd13720e8c4ea53fd87320e5c4d953fb8aaa153c53b53f9a7f2299c3578a94a7f31ad43568a60a0871aac39a9042a7ef43b43d24e1b8b5e386a8e4c3c7079647229fac55d0b4e4492939c3c71c353eb62a5855714f538ce39a92729c3f19344454221848e07a210ec9610c9a252a10ac21d1c6608547d682211c3d4fce1e383c90ada11029f8c56d078e0f2433b905aa7df14041e493e38ece4f8a70dc5631c354fb674c8ea904f63a3289ac3cb079244d27f1c01300360252719c21d1c663f1c1078fe2a6430f1c1e49320a7d709249e853e98b5e145a9f3c5610a2d4f962b7850107921d7c9f1c14b0a894c9699281aea7c30344762536786c64d9a445c4bb2352222c37e539d8f9a4a52947d39d0d7a1a543e152738b4649cc2875205899a4812289c5a70a2d0e2e28983ee87130e2c2c083888d37199c94746358c6a1a6c2fc52f78ace1f3c3ad92f725891ebe16b93de8f4f1e9c2b987aea7bf1ab437c53a18b564e82882d10503614f762b9858102490fc6024861b07e14f6e5fc8bf30e6a2fea4e4c9c9139617e296cc63b0466185c96c48c983a623229ecc72112214f5e2f48272a7ab077413985f300494f4e055826ea7a3185c9e7c04703d13f9e7f39054a79b18ec10053cb8e420bda9e4c63b066608029e3c18723894f1630b824f008207a29ddc24327754f0e10482e0a6af195c9ab81e2a78317a436053bf84aa1c6417453bd8e1a0ba29ddc63b00ca08128e5c13923954ee631f8200a76f01ac0ff53b580ca080a448c06503fd1a46032863b04051a3e347869111221eb29d4ce2727514ece2a88d02a7631834390873aa75f049c0e753ad80ae07e29d4c059055e4ea29d5c06500494ea631781f6a7130dcc3a49388a603152498053a78cb2230441a53a580c203729d1c63f11bd4e862b485d2865315bc3ca4327865214b41934e1781a2130470b81b0a73f0fd425c8492a73b1a4c35e539b89ea129a36ec6dd080a129a9ccc4330c2a010c1f753898ade04bc89993890a354e5e0e6926aa59f152c96753958c2218643c653938aa212e42de536d8aa24db29c8c5510b854dc60359370a71f147c29585bd220a06ba9c6c5570c9a4aba9c5c66f0f254e263af814b0f2605ec021861508660fb270dc1290a2d384e06888f29c2323f4468421d843a088c10b822d1c21087610e82290422386a10ec21d1c2506de0db80af01b54e1e00c801b22cd4e1640088d6a64b1524992537d89b6173a7ebc2651fb53f2e132937c9f7b3ef47eb827b1f954e0e05b869f1c2a1662869d0d30ef94e0634f8270a6ff09fc781421d843a3eaa9bec2bb1f614a7e31f929ea6f7169c2ae85d2a6f312549bbc5710b79450e2aa84d100fe170c8a19226a6eb239c32c5221a44219629b9c5ed0be61b929b8c2070eca18fc3e5536f8b5e44928e0c89522824702196c1d303ae0cb29b6c59f0b794dae404811aa6d32084452881f0b6e03441fa88030af2124a9b3c55b02cd47062ad91c120b14d961e6841ea38347040b3536390622012862c55f2189011602280490a2d4d868b387c882a309947f8414d8b5e414c0a6818d0a6e05440e181a90a2e029c0248024a6bf029c06f535d85ae3da29a2c4d126894d6e3d280bf25614d662aa85bea6af230441752fd8a6e150422051f5a5fa47d289cc2851f69064e0c99138a6ab1de41a387ae829b053482953538fe6239a9a8c4490929481e0a89206a69f15342ab8b128fd71fac3be51698b6a45a28c4c73523114cc62d49330a69b1aac3ce87aa8baf15942eb534b879e3e729a4c3cf231346242855313a62606d2967c5a1079e4b3a448c891125d4d1e35a87aaa687154c9a15121827244848e2534580fe411a9a1c54d0ab62cca21ac5a10a1d109621a84250a8918e631c86370a894d0659b85551af54cfe442846aa413168423592090a1d4cf609d8166a6771de4869d0d30b79))) (q (q (ReplayFast.packedGroup 6 0x1f4436f84e32666421c2e7489ba916249407193c7074e226c39a8c3a9137522c49280e3278e0e9c497889f0b4a156c61d850b079e30d2236d41328061d2ca83835d08d914962db852488db0f1c395855d09fe16ac23689f118da02fca87813123de05546618cbd099a0b5c068935b0ff203ea236c6b5079a1cac2ae85a5027216ac0c3879d2916249449780e3113606b4063951123de02fc06894a308da133422390671a39544635a83cd0e5602fca5184b1099a13242e787d11a0d541ea0194130e96541aa86c7670f85149622480d1096e515c0d6852511062072a83c3cd078e1cac2ad85ab0d6a543405f950f23de330c266935b241a245465e95070ef1543e2ae845b23f649d465c892300fe13246f18de70b9a3772a86c6b50272156c0c3948b124a24bc07190bf113606b40b480bf01da11a2a85c44920bd05563b385ab23b20ffc26f8155122e173c83b84570b321ecc2535509818e419aa83c5ab0aba137c2e783ff026227c427f874f0eaa41fc6368155122e41dc22b92b50f661662906c5a50272156c06895070a5250fc3bc8581241a244aa83c0d108921694a2b84930b024fdc45050c18ab601fc326816921821482a34ccbf198651a465c5505874e30eaa81c6cf1845540607681ac8fb707f41a54293852609ba02dc05b030606143ed8809022553f63aa83570ef119ee308867aa9e30b6c327881aa9af038ca355493a9e22bdca6b9493167d522e2d2948aa6cf0d8c44a914110a61f8c82c93670c860cac1978721020653f2a7fc2d5057a3182a7ec2f70b0e2322a7dc13329d553e616683bea9ef1cd4a2854f58272538aa79c7350f5153c6a74836302724634a77d4e3185953b643585812275539e2d283b929ce44f2a75c74b211d53a66978cc1030e534c61e948d8f3a1694a4654e790d6160435a913aa9cb0e841cf8c1aa9c70b1ca2d54e18c9a131c37d54df90fe0f62a6ec4b501aa4d42a6dc8a511655366691839b19d5535e583839b15ed534ea6994d587420e6c61654d399820e9c61e54d186c64632a67c5e50bda19f231cc5e50bda19ea08fc3cb08ae047a2f7c6390cf5179e2f385ef03b6076433d825aa99b12bc38284a8a997029ca6354c9848e4f3aa3ac5b7030e1e74a3a54c780c2036aa62c64d079e510e16b9442a987013c94454c180fe383aa5fc07d0136383aa5ec4370d050e4e0ea81d7072552ee0999090a97307fc100806f0c8152de2ae913f23f6144aa5ac42d12460fb2237c6af05ae02fc750446988d215c423752c3a0b24b0c941505d84c2096431d905c90171d94496442b8856202aa59c54d230151de12c947704c1100e201808b088152c60688492a95f21741c654ad8d563e9aa54d4a91f0952ae2f085f10e994f3e31093cea9533c0c0af8e0aa94f0b5c816547184b651c4130549f8c3e012484b5497a93e525aa52c13925b5528e2d2846f239a1e92969c7670f91417e3ce92cb25a502ae05b80ab20be1662a50c6190c361472a4fc5e30be21af2965c5b7259552762a685571a8950fea1f8778a93702ac06254998b5e51be848946ea92f18643a65493830e1e742d2948b124a2174a4954958b5e1662a49c38f04ca2b429bacccf0ca62f9a8b9c3ff121d10d626483f528ad0ff632985a1079e45ca1eac3fd26e90f0e2d7851c80bb13e421a850b1172040c1ea805d0c66044c40383c2a4f749ec1305491874e4f1aa47c07f18dd5236a45948984ca522293dd27b012d522e3ce9346829f063c0a7548990c60e3a9b5d36b0fb5521e06782bf01f5521635a80bf08d5520e0d480a712e152064f289e7004949f6220927d087d51fe9078c3ea8fb031c257547ba78e0e9c61f5475a1da197c2d2854d0e6a142ca3a9426a0e713141e790730b7951e635a87a6a8ef07f482e547588ba1e92a39c73526b551c60328206a6b743b444285a50d6a4d6aa37d0990a3951b6132838ea8d7033c0d854698e6a5092a33c1872255519606784cd05920e841de886f0ffa48ce05f80fa9dc30edc6edd18b0f4d07ee36793510fce1be204ec7670b56159426f85cf013a1eec3d981fb1dc2376c06d81912465027626f856520d24ad42c68457013a036a902c4cd0d9e4d443f39204a6a31b3c9a8534d8b4a4d34a31d18b07755186006800f01b5517e3958735282630aaa2ec56509be43c2a2dc0cf074251668bc81b29037061c1cd881b2899515e22480d1035a493c24951a5a34a1df2a25d44b205951568078f5ea3330ef48cc832aa8a74bc48c583bea8a30e7c09c836324764164489891f01c621cc0d980eb0779513e2d281391226245448e80e3110a43b485f87a50c86160495880e7035951360c3839b22f5512e7b485cd20415126a248f84a56315cc958533f889203440d680fb0aea4cfc3fc500fa01e1734809417f873604e49e3817f0c85512681b85cd2061500e2d5855d280551062ad83630ef94f06357906720d2111c364846b28824f028e5c55b2395511e0c394458736503aa21c4cd017e1abc23786fd2883226c480543f868e1e92331c6630cd643eaa1ec127284150ee43388f6a87303445c9541f879214042a253c18d5e1be28b9c54d22e542f685e86112781401e70d856323f6507a7dec5310a7a05da752cfbd1d4a0a1413b90069d4b40ac13f8ff89cc33a942848e60a86f17842f486808217051408554358a62) (ReplayFast.packedGroup 6 0x226c450873523e22cd416f950515e922863bb841b21ce22849a68af315f2034416f920515892286873889b0eee225c2d2841b11422bd48e88af8a0d342243bc489ba82e41a43bb841b21ce500c1e6889b269b0e6c2938b2d05be4d3244dc5a515e62be422480d1096e1aac23288931132038c0b5892d26821e94295889aa9b70e6c8859459a3160ee2a04c2df077d439e8f8889688cf12dc2335069a82e225c2b29405026213fc3bb85a5083649644509413026653ac3a28565127e2be40aa86e305be2b648348357073e050406394589143061c1cd910b124a038ca0484472a1206c244bc7770836225c4508b132a2616ac577839b28ea21ac1dd94a305be2c5a450d0e729b613242d287351652112496888a1110a5212a6dd34f0b4a4b34a6d5511858e0d5c0a0945aa9b72bd457983cf25a2536c28552cd8b4a544488550e7a69e439c92c92cd0e6a2bd2966d47315f1439ea3390e7159d225e3bb841b259a225ca89cb1115de149e06884490b4a16dc0c3839b0f3a06c4292881d0a4e220a44bc41b0d6a225a484c8952499225e44b85a50992500c1e68af30892242496848978aae169444b9511a22a0e6c0c384c90b4a2494497893101c65024447887321d606c422e83bb0a56541e0758418a59b1ddc20d85ab259a541ca518b16aa0f0b7c577950587364d32966c777259a505ca39c2df09921aac32686fd11f243b43d352cd88364b3492c8af8a59b1ad488a52598b56528a88ac79d073616943d5893121ab21cc6cdc2d3077525164958895124a038c3ba852d21d5225ea0b910a8eef106c5868d9b16121ddc4a28b050e6a15342b284cd017e0b5c88a947311421fe447c86470f5e1b2444b90d516060344966849301f20f3492c494588362c346cd8b090d56251458180d103f62b1a4a2c41b161a366c5848777026213fc2b286ab0b4a25144a4815515b62bb4a82941ba63a4a0a88bc0d101f54356834945d018e435244bc44708922c0c26f92b48eef106c5868d9b16121aac26685a515fe155c3269507160a506c1e787350eee225c581938d247a0fcc295857f088e207c47d9116aa0f106ca838aecaa1f14b40d6550788362c346cd8b0915fe193435584cd0b4a541449688fd0dfa0b2c56354738d56133416b911511f21bf29a0c4b70925366e20d8d9b16194b46264844925a1366e20d8d9b15d9445644280bf0d6a4d6ca3984690e564d045824d9b8b5647bc20d85ab15fe13243ce81870b4a16dc0d58ac7019e1f44a518b0301c211241fa8d9b222954163ce94170f49376e1698ddaa9c3157489f54978aca0ffc26f843c9bb71ad46ed83bea91f132407f545f85a603faa27c0fb100222720fdc4cd059607eaa21c55b247e32129fbc55d008a52da9e0c2e528954d9e05f8eb8a4f3068475c520d8b4253128b7c8852585204644a91bd0efe49e420b441b8272106c1b1881129a222c2509c363027245ba458d4e31865205616f8c689023106c1b18139231a284c4588811102a538ca2f481586c646342d2813908da1aac40a920ca0673e7c7c0836f0d0520464588363231a04e440894e328be40ca8b7c755073e4d9c82ec86d077940ce1b1813929c6137c8c694510ab6116c3b58c2f182a1aac26692e320660dbc5e8481587420b241de917b10d616049fb481191620d8c8c6813929c6417461285a506c601fc3218811102a197c47e916f0e6a33b435582df267f193437e516f8ab643048b78ceca0bb13342648cd091630d8c8c685a5027216ac8f794a320ba22c439a8ccd19c2498e03f80d107ea49bc32148b186c604e4a71855b1161417626484b7199522c66148c251856034425b83cf07ea22c2509c363231a04e427f941328061574395874b0e8a0f1c1e694e320ba04c450992630d564836266920d1851498ea0994030e961d1482e85ab23de11b2509d45106c646342d2813914261aac266944f0a42191ca2e80730c86498c408505d8e5651441b183c708b647ec006800f0022010c82e83630272538c8c68c2f2182309282ec139231a16ac0d587d12946037482e8c73291e03446f9505da2121f443b387c9072a539a509c5ab23de284c0aa8c78913716040d6446d86c6463409c94e3185d10d61d08c2e883704e42d5846d198e061c20d8d29086a342c8f78d3320ba226a961c4cd017e1abc235505d998e04e420d85ab030e34a421a8d0b23de34cc2d0905ca06740cca4b9030a0bb133405f82d72782031c0d688ad9bde03ea21ac5a1027216ac21a83cf1a42528c699864d2885106e09c8187148a29242d584ff2826500c2ae872b2586323420d813123de0554699889b9a4203440d68821114a5374621441b8e564b0c64683cd0aba04e40c3845b0ed6342c84c91fb0836010c5fd836f00fe132421a8d21294634cc82e938d0572207c3fd88fb29c203f49e382b1188511b609c85ab08da226c8f788ad197e330ca828cbd099a1aac05f947305ae207499f550588da16ac44d88ad197e47bc66191d1899a169405f947305ae4f043fc80c701f522b62d591ef0b4a04e40c3879d0a4a22b427c873528ea20749e381ad074e031c61c85a520ce111c82f86ab187d22b68e8881d21da522a44dc5a50272156c2d5889b197e32e439a807f09920f3c285923d115a1934071816b19864a6ca518cbca3a354149e351cb82d2472c8e88814a947)) (q (ReplayFast.packedGroup 6 0x1f44654916519d9287e8f883e1039a16ac863805d2832422c1ab805d07c247c486381cd0b565064845926b287a05041cf805d29ce287a845ccab193e149c63a4d6d8c9a1d548d24d459a9632ac2ab864d0eaa422a5f8ce1b200e04a40218174943f302c67894f11afd243e1a8913c86b70f3c8ec405d87c247c49d087d10b4215342b485ab039a1744258805d1a8a0d6c39a8d33191a243ca628d0a921f50f45fd86af2a2d0d6e6a2805d07c247c49d087d10b4213e42b485ab039a1744258845b121e0d44093817902ea50d42a0814921ce45ac35588a11ada0d6c5f884ef19722fb450f8a210f3a417c04687a5088e41dc49285990f6651f25f8c1cd0b56168427c943d28322f8ca858bf0a2d732241ad8bf7287a02fc35a92cf1a0d439e6998c8d11420d6c8738d0a9adb168427c8c6d18fe417ca0c8449190522862d083cf0c9a2282487cd4500ba0f848f893a10fa216842a684f90ad216ac0e685d10962243c8b594250d5635b4355854d0a0e31b4a349517287a2f8a8b5c54d1912330c3aa947522d5439ea1e8bfa9adb1e7482f943f08921d5464184df18fd243e6a2805d07c247c49d087d10a9a15a42d581cd0ba212c46998c8d284a1d5468587792832244c690816b01a24d44621405d87c247c49d087d1039a01741a8836106ae431c6b68735024e243c0ba4d6da3e20f8402e8361218e0d5c1a893a10fa215a40e6812702ea05e409b890f1ada43aca3a881c9adb47c41f081cd17b231e4a1e947318dd243e283845b196a2f84a1e808d0d860fac64b86af240101761f091f127421f442d08569039a351402e8735121e35b416f881b289a193c09b8141283a2f826b6d1651969243e63e8cfb073e050416f83bd22f621ac2bf916e80bb35141f091f127421f442d0815900ba35b448794db1bb70b7c65a4d6d9bb631f26a2c3e1218e47c245bcd4519d50f8645b91f107c21cac8b08ceb29d23516a338c5c916f53a41f087350eff33dca338c6487fb033c16394a287c30f84a7483fd0eaa0d5c1cf877f0aae1de4459c91f10e60ee23bfc35722ca333a02ec39f06ae1d542a685a1269201721fec3e129d20ff4648855718ee4b3465843fd87c253a48f8845b02960ff41a89523293a1dfc6a28ceb259a35f23bfc3e108b647c40a583fd06a2548ca4e94e921ce47c4a7483e107fa116c0a583512a4652743bf84c9079e476445987fd116e033c91948b7916e30b23bfcc4728ce333a1fed1f107c253a422d83fd1ada0f84a74854d0efe439e1638c2d188e22de9668c648eff243c66783cf23b2534c8c888b687fb0f84a7491f104120b644878ccf26ea13242ab83fd01021dfc9b28cea9adb35b4163952117a935b66b69505293a547462e4d6d97fe2f542ab951c87c353a48f883e11ada0d5c8738d6d06a247c4a74836107c20d5c5ed8093024e41e409b8c7721d620748769340a3b315342d0850a9adb0f84a7491f11ada439c0a094e322ca30b2873c72b22c2329c39a8cb09adb0f84a748d6d0282439ca71890f1859439e16994e880bb05043aa85b70a9a16843bc8913122a038c428865f00ba06ca6b6cc7705a6243a1f0d1f129d20f841b0952928ce35b21f0d4e923e20f84a9480cf058e528c6b6d51317cd0f868f883e10e564584a7482d921ce33aca51881b018e033c068864f1ada54942568d78a1cf53a416c83e10e6a439c06794a319ed439e39a8c6487c347c4a9383e1024e54249a68c0687c353a416c83e1121f547c291944c87c353a416c95270ece47c42b693ef0296282c67584ff1c36243c8ec83e107e6100467190fb01a212dc2248493115221cc1de839521ce1f2aa93d4e923e21534a939529058e5472a94c127269a2f52a93d4e90a9a0b64a8f8c2d2a3b0e84a2dd51d28b5547e1cd951ea1cf534c16c83bd2a4e21b4291851f21cd549e16c83bd20d221b4296852921cf2254a7190e70a42193ca92cc610dbe315aa91c1292a295486a828c5caa3f5134a8ec52d20d1479e3b491e6a1cf034422490e6aa370d841ab8bdaaa330b1c16c8bd4aa2f1d5416e864f06b6469202ec32f0656034402e5509824e542470d547d81c605040c383a5259606d4223947caa2b16bc2b19007124605ea9b2c91b1c3642149b255058b5e158c094900712465412a89c127269954260a5876706e2243c21190789143155c450550582960dd40bd54dd87621f12a49c75526a94d0663b93411961513e0398174a69b052c049837520f14d1e2d29346a683169488551f1813a524a845c39f2115226e2ab85a1079e142c3b98416912f0b7c326881a8eef0344596409d88361ddc44b91f116864d3459c809d1135483626680bf289e4b0a04ec4cd08b64d041a8835706c22bac5608afd0736483458d81ab15ae033c04e534d8eee106c44b91f116864d3444dcb3101a22bf40c3839b03622084452889aa947061c1cd9465a2f206c29a6c55d09fe106c44b91f1168613343bb896312ce4d341ab8aeb2826500c57e946502620552a32c39b030e0f343958b4316364e3440f91d1a3a206c29a6c7770836225c8f88b432683519456b52c98aca137c2e751f18eee225c20d85ab294647bc57e8b311636061c1cd80d125924b428e8c0cf15ad2276439889ca1cf06cc9279340a0a344ac56b48a18a1622cc32f9085122a414244dd4dd15ad225e3bb841b112e) (q (ReplayFast.packedGroup 6 0x43499c418f8ee61e9a0bec46d0ad205642dc817d031e016c4a290c7259a3e120c7c17d08da15a48d584e9121d05f6236856902b216e40c7854d00b6431c4a28f8518f2468c2d4812718de174432684d309b60b7c63983f501a205f4479813717b2228c1bd944f2439251639a85a32216536c492892f06a2038c44f90eb237e52ca0c7c46d0ad2431c48785a90ba2136c50f818722ca063c6498ca8831f459423685690b52174426d84b1234604bc89992730a261cac1e683e708f611e40d4830f0322063c4a28179256604dc83b948121d6275c9c6881e943f243c23685690b52174426d84b12346431c50f8ccd19c24d0463a4a1f921e11b42b485a90ba2136c8d190c7025e49cc28983e708f611e450f8357073e05040d481812279287e2b489cf22ea4acc4a2490f88da15a48d5846d218e16e450f818707364594487805d1931243e2b485a7025e144c898861f296a05dc0ba8137121d287e2dc8e1308da15a42d3812f0a26287c8984f85912e31c2709c89719ad328e3ce838f0776327e13d87aa992731d458e8c9e97bb21cc1dd491385be0eea196c5a909d2174202dc7350b46153427c85b70eaa0d5c1cf814129fa462493b8913078200e407188511172413c0d9832d00b52c464028112928b0ba44a282d50d5a3da24a2cbdd1946324c16c8e128ef70dc486d446d8ef64b3423645eb85a63f7a236c77b23462c449a785eb06c64634236894506c61cd48c68139218204e41b191a329c630924a2c36323461dac666864d247e134c8198c748bd72c448b785a30e6a498c8d185a9128a174429985eb030e0e6c8858f85124a113c25480e3288b031c0d845eb8ed617ac57749458b461cd493191a30962136ca228187128951165778af30c9a0b7c06883f50fce4b8e3678ac4a4c72be4a338ad2a2df2bd4a338acea067498c81984db19c13e167c2873512893e1657a8b1d16512f968cb83be8bd7134c3268fa10bd63e7a588c6c716220d8ca01941308f611e418783151cda3e141448f2096231b1c26d84b10b52468ca01941302660f3423d872b035206048958ad305be2b141cd83bb281e21b40688b10963b0b7c0689444928b44ac4a282df158a2ae61cd94c4928b2cb457c80d10736442c98e81b08ef745bc4a287d10bae4dec55c8b1d269e16dca828139231a31c466b877b19912ae655c836315e2519c5654ab99f1654141b7918d297e2f924a2d16f128a2ae458ec35706c62b7a55cd505231a2ae463894f719ad2ae68c694130e56514463849458b5645bc971835106c20d8c55c8b2315e2061c1cd879d163a2c3c2ab864d28ee2c7c2d18735128951de2d5940328261b1c2ae813329d652d42589476963b506416f949d163951de39583cd16461dac5879099271a51dc43682b907754b8e8b795050272156c8c68cdb2a16335c39a92e2aa17336c2ad94130e564b8e97186c317ca1ab41b78f84aa0b2bc40c3839b21ce44f4436889523e21cac39a9413163d208e03580da835f208c0d74b11a71a2c42a78c55326e922be23d81a88a430f7470d417d8e6a168c1fa855729e214841a8817902fa043403994b3115e1072a78c5a30aae245448d865f210a52cc8d4810d00e605daa74c925125e4b2c983c89f088e4c1a69dc5390b311fae2ab864d07ea13e43f54c038b46442a5fecbfd1a76194c6014bfd8c9e19345fe512186c6448214ec29d0361539e1618653103545961ab9164a98b1e74a3187a8a82b16a426d941522ad25164a287a8a9470b7ca4ec0d1281d4be626882c725f146fe09b91bea8fb43f49ba547389b61742a34c3e527e950e6438912324cb13449c850d7a4ca233a42ac75502822152477cc8f077232ac477916102722baa42ac32b10aa448c86b9438a87f0e7c45994fc92130ee4436890911dd50eea7e8913123a038c8919439a09e15d42df542b8d921b7ca058c28a84b1dac3ea8cf30f8a1e6486f53758b3e16fa9b2c59f2677154c99d534987420e7c61047e78df61f9c24b534181a2155c3aa839f02824da40d952638272498a48fcfdf123d4b363e89330a49b130c2698b10a4032c5c25e8b2ca3e3148c92651d9874230ca8c8c6b5017e4ac49a3516f8b72225a8b5c8fd125924262918908902319342ab8895102214a48aa42db85b60efa450c4c7114144fe1d08ac4a22b0d5c1b18aeaa1cf0e6c1dc508b830e0e6c70b4dd586c20b641de4c8f8aa60f861ab932880bb47c41f08c8f00b935169c6892a991f15a409481cd08b6386c2d585d1227e287e30f94b52855017602e889723e20f840e685ab197e061c8638c85074a05043aa85690ba2116c2db8d29143e340c2ab8c8f1a4a1aac6928d030aae431c6428127145228ac2b485ab039a174425893a109de545c5f9837b283a4acca1a81750a820514046802522ea115c92280a70f6612ba647c4b10356138c68c943926d206d250fc1cd0b5632fc694879d0b4a15a42e884b108b649aca1e94191a4a2fcc68c86ab0c9e0b7422486c305d23754a1d86fc912f47c41f085690b5607342e8845b024e225c70d913f285a10b4a154897a3e20f840e685ab218e01742b485d12742422c44b8357195631d43559114912f47c41f081cd274215a42d585d100ba431c50f908b112e05041cf91f107c2431c02e82df29ce351244bcc8f112e31d2845d0e706ae32a4271908aa1cf) (ReplayFast.packedGroup 6 0x4f1c1d38c42a18317a435f5051830e3e1e3ce8f868d331a6470a4f8d925e448ca784f8ba45200927c3c3a704ca1ab41c788630f55376e35293ed05020a1c7f74c9387ea478a647c13920c206b2092c59f02492f8638b87d494271c4436148ef98fe4a0c65c48a18582503242ad1d7071d206e0308024902b2074410885f108a0e2415982eb03d60d2a3bdc54d2645194e39a88a08baf15342d1873529fa0d1c885432d8d921bda14ec5b1024e0dec0ba8c71010e41dc0d4810b245d027601681e280b7175c14e877b0ad20cb402d839b077621a407190eb026e507202dc09d00b6194c1b0835717c1194e196809d0bae061c14e805b103623bc5f0864f0ca632d49358c96865b0a743bd8569013a016c40a835106c20d5c5f08c71065a376a40ac77b013a175c1cd8187053a016c40a837b1f163df43e887bb1f0e0ee489e886d0a4614b40a0889522ba32d240ac29d0ef6016c9d087d110a91dee04e85d70736016c88a877a8eff4a84241409d853a431c04e43fd858e205204ec3fd06c60a7402d877f15ae02745a183fd06c6016c2eb839b030e0a742dc805d164e468c58d864d019e134c0d8882111fa1bec36486cf282a2cc204ec7d126620274593477f858e2b5a1fec29d218e175c02d877f289a04e41fe8ad68eff175c14e805b0efe0dbc7c587d1231a0b545a1477f90aa1f4499882d91582106c60245d780b61dfc1ab8a1318f90cb63e8832d0bae4dec64e8c9719560fac9a54c71811a04ac0ba4a138efe0d8c14e805b218e2bf2477c39f028245ea42ac2d5059a304a3bfc29d0efe21542b485b900b631f42d5805d0ba2337c25884e509b633549a08ce890ab016c63e8afd0282538c42a48b184a63e3242ac2d314251dfe14e805b218e2bf41f1c13911610a7602d877f053a0f8c42a839b030e154c02d88ef06c20d5c5f0943d192e13442e188cb01c606c4484c0cf184123be02d839b030e154c1dc890911a61cac2cd88ee90ab016c6478c7c87c7016c88a83e307361dee868839b030e413c9e38aea87c7016c88a83e30ef62154071886922b521562a9805b10aa016c88a88d710e6456a42ac5bf0aea47148278aea8ef7016c61943e380b64d2214ec855024e016c14e836107c60e6c0c3837102961d9ca1891850ef605d4299856d00e631c404680871926415446588cf01c646f487581b10a56033c0638553139631340a7802501a2134462d841d20de193436f8c6899270e6c0c38c5f1a96033c16384d1036237bc07e4c71a30a302c5eb905529ae232a1f1c371230a33c45f5812720aa0f8c0ba88d718663354039880125f1275e26880fc853b0dc40a587672862016c3b58f8b0faa275c1cd8f7d0f763e1c093839b030e0dc47c591850aa6016c3bd81750a6615b414e808d010e0ff462f89cb029e41540128e171196316c0718457288a533214ec39b030e31c4649859b20aa234c46583bd01c60a72649cd4b29ce302a638c55318be31345eb90550ca6232c46780e3112a46b487549d7a30a33c482a88d710e6275c1638c32912f034462d4855912e016c42a836315fa2ce40c3839b20aa232c07191d090ab225c02d88550736061c8c68b390b362fc6469941090ab154c02d885493af47641de48978266225a456c8ad0361225e02d889706c62bf445bc18720a1225e2a9805b10aa154c02d839b231a24241dc872b212250e458d485595fa04e48ec9326842f168c0bec7352215016e4eb812710aa085c4eb817d29ca016c1a8836106ae05d44f089e318ee2f6c046808700ba061c3ce9077193616c40d480c105a600941dd810b10d20baca57405b82b2225c45b85a30e6a016ca6d8c76916f329c8b28cea912f539444b818721ce44f44369161112a1cac8f8489798ee225c70d916119b20f743958ccf0aae50fa42ac9d7024e275c1b8814b0ece50c410b817d02ea21541b08c71116e0234043805d029e519c5078bf119b122de1b8814b0ece50c463894d3116e1cd42d18be7030e1e74a44910a98e30dc40ba89c317aa01740a7808d010e31445f8c02520ee462245bd185116d21564eb877b0a8e461410b817d10aa168c39a94db185a534c15e945a90ab33aca6c81870f3a439c434858790ba51b462e421793ae324c5f84183943e154c9ba88d710e6233c44a88cb10a2038c3aa8357073e050442a943b209e0cbc3be83bd03661cb40c180590c5a085c14b82f70b0e07da5f8ca1f024e154c9ba88d71002167c5f890c106a20d841ab817517b2274c4e78c7500e6024c04680870e6a31bc83b907309a231c42d881a90172517a5f8c56321820d441b0835702ea05e45ec89d3139e024c0a28149011a16bc9608bf0a183154c9ba88d710e643028dfc2f3020621343f08117022600e48d74c939926275a8c4c5b1257d45be16380fc9927452c2b68767143e154c9ba88d710e6233487688cb02d6167c0be916f0e6a324c3d487a70afa1ab416983bb072a50941ca83a10f9650ac612516fa30a384c61550db89964642860cc8f07723f7e1d08c1493af275c7ef855b06c64dd42f5c5eb11ad40ce16983be9fbf0d8c8c6813902fa53ba7c2c74b07ca14724ebc17d13ae154c9ba88d710e6287c5628e138742328e16383ba99271e643d44a1f8aa64dd446b8873119a43b4465885d0b3e061c1cd8ca293af2bdc4a2d46715a1243e8e987a688db))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c2d887db20c6237424484850b261f2c490c7050f8923761d080b918520b4c48447db8d4a1e9c619472389b2154c3458723030e287c70b8d6f089e1b7c46e93111a96031c882945a8e4733c49ba86d3a1aa235a345c3a1073630aa26cc14b0ece0dc4a188127024616c427f91610ac6386c29094eb24e605ec1f38921013241dc01284530b320c143ed90fa88970b4c07d43dda0aa170c26a8d7e87a7386c1ee8d0a87a3134426a8d0685bb130468c413fa59632fa09ec55305ba516c09e88cb027e063e0719476827f331c09ec2dd2696032409e85b111ae200409f9127119e46f446580e30aa613449738c3b0ece102c1b8814b024e13fc2b18e1b236205ec1f38921013104fe3ce80b921be1cac39a916109a2521c61d413d85ba48d42cf88cf237a225446690ed0cbe232c0b580e305ba03249a5814b02b20c6c2a984d9198627cc4f784d120b645345f187671846033c8d88cbf031e52cc8d784dd237e0f441e98cbd289e4a6c1fa939f092e1e94296813f027a1a2c22586d30e46440a8d8c4ff0ac6386c43a8545079a01cc1f98418a0b71cac39a9161197d136616e80b911ae2004268948718450b769a581270aa60b749ba90551a16431469442dd81924d2c1b8814b1196235c46880e3100223f482d82dd264646c409385b11a16135416b907909b201cc86c8d20a3630dc40a58127024603040618767286251142b6907927de46c2a22d2e718694c8e46580e306e2049c091932285bb416c46888fd11ae20049a580c9288a0dc40a581270b6232e426a934d20f22f8c03982dd01fa13640688cbca0b7232c07180c926960dc4093812320b6517ca3bd2e71885517e46580e3264716c43ce932328be449c965d2e71875449e3ce859f119a43b446584f90e6a46bc96587a5079a449aa2fd1610e56437a991c79d02960304061876721be50c4395873522c228ac9918d02a0b703249a58cc7119a416ca228cbf198632e4273818ea88b0dc40a581270246030406189f513e24c8c65c4089811241e2991d07923630224012505b824e431465c418fa1da1cd448791ae830751ec58440c9831e05042a981830191061616a83bc8193063c064855326964c8c0c2877589aa170a0c2d323288a049c3aa81410aa616dc46588cf01c6225494191b117c632fc27c88b9030a0fcc2a98735235e1dd41e6840d0c8e32e42b6905aa46b0b5c2cf9234a88b049c2a990c5288a4dd48e98d0aa88b45843958127218a1d5446588cf01c6225494187750c9a32e2991c5531a664dd446580e326454d2e2dc81ab039d4a461b18ad8a3ff41c43d551cf901221f28c0c59b0a153f7e1cd8fdea22f141428182fc831f154c0649117230213542e188d111fa235c43988cd21da0b4c1df83bb073631f4356818f0df9460663c8a1f1969445e2a98ded991a32246368c738b3e4dd44e8c8cd21da27363ce86ad0f55242626091168e8b113c1f0c4dd090d03262a980c90a5a1d541f08c8d269624242e188cb01c64d240d943e18aa64dd41f08a1f0aa64dd446b887305a63f7c1dd43e19196038c3aa9480819306ac2dc81cf024e154c064818507c21d12477c48709ce0fba3a2cc7d1212061c1cd81b101c64d2c6f64185991a331ca2f9283218a038c68588cb28b5060e1ab839f264d03260d585b9039e51dc373845b0aa616dc2cf93751196233446788d701c6197c44a880111de287c0c189d1139a1d1463a9181235e1cd401c87790eea0d843009445027e04f40898805101a1f5c440818501920f5c0d8840f08260ecc07e47458306287c4e989cf024e158c8b094eb0e561d14884855326ea232c46b887305a6437c1dd8799289e0e5463987cb0a7e44da477c55326ea233c8de8895119605ac07181270dce116c2db94890282473c9418cbf1c36458486283cd0e5623bc3bc84d106a24a6c65e913707e647fc94854898aa64dd446580e3290331b4a3fd2e7182d51162a99375119e2254466865f11961cd4a2254778b7206ac0ac81cea8bf323469492ed198d516e26885c2a8a319dc21d5311889e4c428e7c55326ea233c44a88cd0cbe232c39a91cea89f1304068928582d6038c2c0857d2509145e1f38516a39f473ca22d4450ee938ee268807f1c754c162d8810d033a4c1428654458b3e154c27c9181235e22e401c86010c56103432c83d7268321e4471414f81a24a02091c123029d486e03f921aa46b1ab49a044d9889e1364a1c84870d9248d2a1fc0cf262d50ee35682d70df94b9e0c392e6a873113c26c92b4a85701fc07e53779042038c45288cb26ee124aa12d20f184549fe0d6927f0aea05ac46591f2a6f3208407188a511964de29a5c4c109a232949868c96a5cf033c97350d78972435c9c95277899e49da9a0c64d28194ce625f8d0098e30dec63851518a7a05248a851b18c9e46c2090c145024205da991d47f19114be665f83a519094b061ca87ca8ec31d843e252bfa7ba2152950c85f071d49de25c8d1ca4c700b430481e2a47f0d5c1b18ae4871701341c5522f85123da28f1c8d30775474e26785c2a3a3188c1f751c58a2e47ec89851ada57a21c28c4c1df03b60d3a7efc39f1fbd45ee16a82cd1819459607190ea984b0e84612515d80ba345a8adc3f50966106289ec5b900b9445630d861922491f9e36787e6915322a441281aca1cf186c35f50d181c6) (ReplayFast.packedGroup 6 0x5ac89185c10b8615c428f8490a1ef134c98b4ded89a250aa6b7c7670f9522a60e5926a829f13040a788cb1ade22a26a1c1cb20a530a601485fd08c6281620983d691b70e5c1dc44d98eb61f34951440980ca08f410143d3830e0e6c0d842dd82961d7c204413f91b64d2c09f84c109a2135416e83d309b241546a189098736061c6ea44d989824c3c290905519c10f4e09f88db2696130426884d505ba136409f84c126964c8c46d8a0114064a6216eccbd1a023474290867305ba43dc2b780e32506320c1bc91ea827f0f4c09f89090736170c29192cb21d524261e984d9027d10261bc9430827f0f4c09f934b0812232c98093788813038c9738c3887a74d2c20483d3027e1b4c65e43d3827e32f41d08c28827f04fc1e9839b28450f4ea11934b07a6102698085c124ca167c66a852119e10f4e46d8395027e0e7c3ad934b0ade16c446588d7029e316440086c90f9a1f2c2c785930b2e102463e8a1d14360f4c67d44098b62236c9a5813f0eb6232c62c88d710020e540a786c90f96233428c84090a92165c2c9858f0f9a197c0b580e301a215bc2dc859f121228140a5837928624fbc8f3866521f61d1c3c94a05873e274c63c89cf05be049c1bf866501fa01cc90a49098f9a0e542b785b109e64c14484814b289e1ec2484c39f01a215bc6378c7925360b7c1bf8137232510262cb85930b1e1f341cf83950eb615bc5038a0518ea33b41e9c14b06f20d3416f87b10c8201c448490fb081202e433683df2432122209fd423269604fc98085c124ca167c1e98d28827f236c1ca938f074a061c068875b269615bc2d888cb119a038c0b5814f18b2197c0d686c90f9a04dc291852b0f965004249858f0b26165c2b887b10a3204fca2d84011bda0de4a1883490cca43ec3c983df061218640bd84270901516e1ca83a50b7213cc9828ded289f1d6c2b78379069a05ec032864108114e3e9a5944f260232fc2908cc7271e32e2a27c8db0eb6232c0a78c590f9a540c66146658cda199487d53799a321484690938f1a01053e0b580e3029d4c2616c9308a50320849bc88a50a3e125a454c5c10b8615c445452738b3e170262cc0d101c605ac70b83950f921b2494048db91b6061c0648c590982347c6bb839b1bab167c6ea4c5991b603249398d1f28ce3162939d42311b603241cd83a71881236e9a580c9198a339c26080d1288a385c465930119de148466988db24e615d40d85445874230c2a12c4c12847385c91ac8cb2469503603f8ccca6a31a6c3ca44b5896a4d428c0c54923014ebe2b69422a3db16848f651c186ba47028a3c559228d4a4e261929288eb16bc23a468f8d1a1a3a90ec54b24394da625e9368a5f7153497d510d8f9a4432957c557255d4a6e25e929aa47b152c91e488d89662232873d0e709054e3e2cf88daa693167c4e6533985ae03f2994c79d0f5949ce2a884d101a249ca993c67908814c8e26a84c119c94c460708eeaa49314cc924530f89821344665523581a2130491a85c30aea15c428f81b1249e52c2454c523115135be2ba85c09153034445484949a87350c2908d6ea597038c4348d9a9a771b7c69d5277873e0e8460f4bdd97ba235a939c3f526ed350e9328d42a46b13042e08e17119548ce2738486a3b3130470b4905898203442a888db07ea232c9bb816b120946fe33a8794a3631944a06425f812e097a8cdc3cb078e12228a6c3530779449e8919374a1bb15541aa9328a1b7436c93b8d06a1b7133c99c50d58b3e166c6c0506380fa418a493c4d5124d41e6298879280f701ec0888164a0c70d640b4505b803600841e480db0951385e0b580e301a206cc0d8852b233534ee22784dd1a76455a6eac8d31b35309e2b693ee97af52444dc4a1f879e4372064c0c90b7206ac9d7489b874e31b2064c0c90b7206ac0e78e17143e309c2a9889b058e033c83c8cdf25ce418c07190f71ac1226e613855318aa167426585bf1196233446788d701c6197c8de88731866061c1cd81b1271e37545eb9063269a416c44d8c4c984f154c61382c7019e544464e90798b3a132c709c5bf11ae20049194c27a692154c610814106ae4c9a50fce170aa64dd446b88731c26154c9ba88cd21da221450f90db184d385e2a98e171196038c83c8c4325ce331a83cc5531c2e235c40088cb01c6233486a912702960dc4831813f28ea48b46118cb90996033c9a6907917c601cc162c2c501f9449e882928328fd4416a128c6ca1ab30dc9738cba9137226c1e795070779418e1b8814b2a12545270bd3750b7e167468b4723818e4e7a345c39b1b3513661cd86d287bb0b7c1638c2e827b140498740c98e4604f4064934b0d16154c26c8a1f07ba235c4398e16a0b74b9c62f4e1787360ff41dd468b81924d2c26c8723027a154c34583dd11ae21cc8ec8d9a8d171dac064934b09b21c8c2dc87d50ece04f42a9937511ae21cc345873521be1e643e283951b351a2e2a9937511ae21cc3458d9a98b704e41b1944c8fb71d9c89983e50a6e462487d4723827a03242a985b90356073c39190551196038c3ed81870736287c9738e170362031c62d88dd8dbe4c423edc0c9027a06ac2dc81cf0e46415446b88731b36032409e81ab0b72073c39183a10fb61cd461947db819204f40d585b9039e1c8c2a99055119a197c8c083cd07420e5446b880121da)) (q (ReplayFast.packedGroup 6 0x3c7479a860304224ea27f0c427021a07343f2883b27421f44a5e8569007a50bc04c92b90292019c21790c7285a386ca5987d11b4a3d9c7b185450d0a14243dc8f611fbe4be2786c0610b5602648d184df290602bc0c680dc884f07340938ef682df07343f2883b27421f44a5e85690b564f248638e15024e535c0d4942d29b205bc205842723460314a4d945b28be007405694e7286a4aa492287a30f421ed43d982fd112219142fc85fb08e63f847848f0f1e1a52fc7834fe18072537a239cff320124054a5f8fe082df52bc95c8099018a05bc185806708e65392a73c16f061653966d987b0a9bf031404f801d024e0564a1a92450f420bf44488f5d0782075c081929f100a20343eb888100b236447d583151fd1536e13f8ff4a9b3535c2d581cd024e53640d4542d88f610b4a1683eaa9b336947b480ab29b1535e2b481cd274220ec2d587d11c2a165c0cd8e9d29ae534aa6cc27f1e8d534ea698f1ca9af06441374e9d824e07342b481d9061607a40bc85e5093138560938923011e010c020803d0d0650cc0d48f671c2a3c72730c2811f6138562ca859129ae12247b4828904fe3a7474593831c2a3a8ca5586e91cc235fc35a8d5ca9af1a64a6950c18bbe4302a69cf4704fa39a290bd4ab242d12662d581cd029212648ba409d8c1a0272a66cc2316ba0e9460b54bf870a0a7c1928c14a943052ca39c147076150de23e86c2893305148a844598d3a126422c53c9839a3b0a9a0c71b05c94c4e03f817ea4eb1a849c087c2a0c301f42a79061278d48f626483cf24793aee1fa84bd01a24c4a380c7011d7546b60dd80e0a1370dac84d9486a35700ac2ff84130a120f649a0865aa24f052c1a450d78b5251ca85cd127125d42d63ce946ca0af46b41dd46c187320ee2101d3950d8101c603882029e8b159c762c5ab0396174a75dc8e90f424e726d7c59f0aaa46b4a3d490b85920e641dd48bd8702391241dc7cf27411f962b491aa8fc3051c3c5c12706fe441a3a0c0c900b5059e09d835d02cd1c561728ffa8d7714f429890568d031aec2fc46658aa20fd486b463b9246471223fc5a7124652da212c3c1117910863ad87c88677528428e913108fe157c93a43398c161a02198c6650f950c4630a83ee854b117c20883d68483090419d8311054a1d0431d82010e2a1084857863b06620ce476284251eea080c03280ed1c011d0617f8f368d0314246c8890b0e8118de2848d9112161cf2210c63b1b4e0cc410042a584820cec18882a51de642bc75d8d9d0c7620ec101806500e237d42a2878b084a03b477f42a584820cec188830b0c6e1a0415287150c76184c33e871708423d6c13f8f30884318ec101801504dd0a963408715215e18ec08181d7054a36b47978ecf1076108401b86091f360f042128fa108be1a44706805508220f5c43b87d7013e028c1378f58884b1c642128682854b1a0438a90af0c76040c302820104064f2418d8339002a0194a43884d10fe1f8415287e5006e09cc2f094370cfa102c38b8d911b5e10847ce47e59b4237e4210802b2326046a152c72102063d1413f8ebd1e460a943f24f45a1723d6a41dc537067201ba3f2cebd1e463c6c346883a8e2b1e2c3c4863b0402080c19c80711b5e1512340c7e50d0218ec85a87148d034ef434047e58c7617ec30a86130c223e647d387e51e5520ee051838504da20ec17b47e58a1200e4081820104060c6c03294871c16213440c887f0fc2209c1ec94890106520238ac67d0e2e3ea2340cdab0c761c5231bc2411e8a0c4619d82411dee3cd431b93cd06623d7430b863b0fca1a042058da506360ce42108f630072040c1888f6d290e182c28494df10991f9631d8da50e2b1e2c1b9806e8c6f18dc3c48f6e80df1f94102806f0a8918de77b8f1d006e3cd431d8da50676090431b8205070601bc0ac93af08421a0434185fb0c26184438a82ff1eb91c5677b8f631eda14247b481031ede51d438a845f1ec918de31d8da506360ce419884211eba3d8c31b94b3861e3db231bc60f020600dc2848721290e2134427887f0f2e41ec1ec873f08161ad434086111ed10cee120863729660cec10054b5905a1424a6f54b384823cd47a2c2e90e2e3d12120c25304823cd29d4d3a903c552c672f884b1cd552be00a800f0131527600a800f012952260818118a90f1c8417a54818c1a00dc0f153798c06078a81dc31f26f140e610681e29f2340e47c885cd207551fe2cb81c6a8f70d5446d533d86aa4cf28acc55922b151de030935ea57305e495c81749097040c28487210232212c39f54758232473c1ed529f8206044a93ed29f24fa13d2200c4010881517e01080130189516e00f801101894a7e2b5856709e9115622a84ae8dcb4a7c31f80e126e61b9486185e121f52d3e5ab8b530d562d3a869c55321a5513e26580bf285723fc9c7d38501f54de64188819275a176c17a534b9ed61eec7b75323830e05041d281b4a62f17f431684150de61962987c60111920f5c43c8832a60b130493952d580c2025c00780dea5970b7c60e452b8a4614ac20e415d8ab214ac0ae841ca54712c4992529b831a04f2935c5530b8512ae2b385ab0b9d101e25384ab080e036a90cc56f0f21485602c829703ed479e0c681c2a3273cbc77885091e49240632092d48d431a841384115a16e045228fc8f71202) (ReplayFast.packedGroup 6 0x9a681590270d6641747aa81d504ee3cac0d280471e06031418a80a71f4e52641808ecd25123de47cc81030e420f0430585090072046c0758805101a382c40c88810f2e4f1417b8d910e7a3e8c134864b0bb94176142827b1e36011c0d28ef5062a52647ac860506023d2482e86b506163d2c9448f4f0a1200e4856505d9dea52647ac906f109b4a247a746b3a056409c7a38f691b4a09fc78e8047034a069c77b924520c221343598301062a3d747b6949920ba41be284803902064f62426c1a5008e0c04185884d1a2e3d747af831f06aa0d4c79a8b27180a08dc0ba5061834a011c35a8301061621347ae8f5f063a3d843da8f6e909b3bdc18083151eba3db4a4c8103290e213443f907b20bb4a247b1502ba0560a1c1408f46a0573d5413c8f68a04f39a473a827b1ccd407616c914ca03704e42ad83630c9a134c03f91ca8a5714ac8ac50178276470280ac3552201403680383ea8fcb07343f2500b8ad61d7c1bb92dca01316bc0d44ff980f24c5201fc03f012e00f40d44ff3a3f2165c92d4fe9830e06ba094c1290ac605ea7f0c39b06ae45e49414fc7817e1ad42344fbd87ea12f424b4f9188925212788c80110e60ef407e835100e641d2787c35711b53c36217801b0042037a752d1cd0f55059625e922482bb48e4086816302ca1dcc0ae4e9d8ade0dfc0bd4dd58aae1cd499a4cb585860ed2659d38f0b8132b61e7915a99530e84a354c8985ca3dba63cc3b5219e447a3f0c1c90fc101160228cb4983b04cc8474b7586c640ca573c8cd110a132c502d0ed2321279e39587a68d83450482e404598f232243608044827b0d7ca7c4045808a322409e81cb039232b4573859f0aaa1b4e36985be827b04f45ba49e582720d7c830413d830e0114644813d15ce07346ea8cac827b061c644813905a606ba022c045196604f487a8cac827b011465985191952168c64485490b7e235c439813d0d830e6460e413d991204f41dd40458f3a01145738051195a437c3958735140901166448363008a32a439a8c03126221cc3608c88808b32241b1805b16ea27944f38133029a0e540228cad21fe53c2022c18d0b5e04cc0d4814d09fe4dec2ae94030d8e011423d87b5248938be1ca83b68d831b0460e4e158ffe21c26f8d1d72169319e2b5879497fb18543c64a05a2c232a21a2c1df03b60d12004c601140900160048005063e0bd42ed81f897f307242174b5b8a7e14cc1bf879496ab37c42098ee296a7032402e47c789aa1f1a262c4c526012d3e1cc8ca2916b46ec2df47e786fa4b5a342c187225631aa341cf8f0dd23e422f3c14128991656356888a80a301449d084998fa20b9223ec6cf188111ce341825304aa05d20bbc0d30fcd05161638c66827b0b1c965405180a24e843e881cd1076049c09e943305a605120b7c05d1a61051609381cd0ad205bc1bd943d283a31c42f384ef093104f6093805127421f442b481cd107604f49d792b3029205dca17842f02de0b6423982df16a504f62b481cd27421f942d587d100a204f4093883b05520deca1e941d18e243842f38145004a11f4277c2d7147511f623e805b1432519c4e3447d85aa2652239c1cd05be016c608413d827a50f4154c2d302df0b3c16b8bf6827b029c06081910042007c00e800f024e13bc0b7906f0f6611648a8813d1f7905be0938541116a04f6a0e94ae80a34e843e88569039a16ac41d87e500a205bc863812706f650f4a0e8c71024250b4959943521c215040a2813d09b645b422c8971014e41ba09ece1b06f6179c09384ef08fa03049ea80250bca17dc31c874d05fa0c640cd8237027a1ed43d9859508e60aa45ac93ff13e90aa67878e150a1229e20b7c05127421f4441d82a902dd16568068ff91fd252fc80e42a98552024c0468087041216ac0e68159218e049c1bd81a90bce1654a1491750bca17dc2f983c70c721d3435f8319091208dc9fc8fe520563c44813900b2022040c3b982ab863e426a154c093011a021c0e68569280a04a48ba837b0bcd05be02881cd0243049c95d40518ad207342d587e502de049c0bb8149028e0aa40d4819100a2136c155405182de0aa40e68569024e05dc0a385ab035206440a487e50b7220ec9d087d1218e04849568fbd026e05d41a8830b061e458402884df055703749e482159cd2039c6ff40518d861a0c155805107d2177c0378215169e2d52155c68327aa3a743428bfd055652e410a42a9839a05bc09382a9218e15a4a398176969f2d3c5fe8f6696ab2d54155cbf9289a2fa2154c1cd02de15a40938fbd218e52e441d8569039a4e840b7812702ea0c3c8b08b5b1f7a09d43f287d1286e0c2c75293db033605dc0a38149218e16ac10a8e2f0d06468c26f845926be53349e482ab05512d6e0b781cd024e15a40bb8147218e3d845accfdf16b62da41cc8b5896b70e5c1ce8b5a9d3b3f1ca6d9026969f1a145a7902688b31ecc82284590b31385680b901b0dd24062213c18d12f625e483b416f839a1f94213810d1c2a023c78691a327421f44361816e97fb01745fe4e15884e04340e68fe10b5606a40c681911c2a531c7614e15839a109c08685ab1fc206a40c68e15218e0ec270ac427021a07347f09433274220ec3f287d1297a3d9c73480311fe61f2c2d581a90b2215a470a8e9d2706534a7f9c7670f6e4aa47b5830b1122))) (q (q (ReplayFast.packedGroup 6 0x399c03a8dfd03c221340bc882d10fe00f435282550872192c04c942f25720194760856f1e6611cc10693a90e063d5a325c27f00ea37f430481e10d4a102c219843711123d4422f83d6887300f404d949d081610cc06288890813116c1eb4179807a078c81c8209044e3ccc7a993bb00ca47740a58099087205e2120c6270c5a1024799420fa73209542199161013501d60f0820f109a08943528075111200b413f82891cce0a147a3860924c6209c415882d101221fc3f982a51ea209041eb800908163d4c38c809d20f63d6430983051e92040c81d8f33047e19fa120c225005a0694325815f0226047400383cf0109083e35281e100ea222413f8609050a0c3c18682ff0e1e192c1078f4929021424390882b105a1f7443f873f0d6a41ea03ac27f0512399c14286a5048201d40d2864b02be3d2c486830f1eb12436142827f0d4a0a24733824100ea0694325815f1e96243417f8f48921b1a94142827f0512399c12081a50c96520441788c110561f744048827103201d40af8f4b005a3d1c081948702360c6c283890d27621ab47ad8a131ea6094c38b87891821284e024865d081610541f5847b1ea12436352828504fe0a247338241034a192ca40882f11823d1c03a815f1e9605643b5838304a608ec30e8f33262e3d6c9a08f5091ab040c9e54241834a083a03ac27f0512399c04e827f0512399c30486a5009200b403a81e2841f08a4112820f1ea609047a54075905620b440487f3118e102c08e850706220fac30e847b00e9231e0428007022522263628f24909b3c8413f8f4a907321e446083d70d5e1962387cf5904fe3e9a362cf9904fe3d3a325d37f1de918767a9827f1f450fb630a80a180920fb48489096813b069477a4029806200a4325827d014100a601480310c3a1b149e2824704420c54351831306020c2c2fd809d05023d647a786b39dea3d247a58509006a1f6446a409d9f323e9c7818f79013a00d435946c59c160a046fe461d805200c430e82211426383a359c5090e42040c486873c84430104110464b80623c6c14086b2805300c4014864b050209f4359cf2b14263cc2325c02900623c6c050c2891eaa284c7ad4075882a3d42014c0a100ea192c018831300520c2c18a8a130f1e09249de4029862a00a234ac65b26a60212014c2811e06530c7cc80291f4d028618980a11e96192ca618f4f00e63bd40ba815f062a1acc7ac40a18062091417040758c9600c434a807529863d3c3878f5300e60c4c18583151dea05d47a58f590a12057c3b98b3680eb00c434a870f0c96530c039831500ea3e6c7cb831306163bf40ba8f7f02be1dcc050407580621a5432583130e1e530c03980751e0a0c2c77d86c51e02104c3618713087e3bfc2308d3c8e1f1c3412490bc8d8b1dcc780870d0d85028605f8b2480eb00a40798fa10e261b0a014c3c10142075401480730a1202fc83d8881061605d458f807502be002c08183011ee11a5632594c300e60c54189830b02ea1a541408fa729523e6478186b38a1202fc58f469580e605d47aa8ef51eb23d2c7a7815f08c6142458f464b862a04cca4c42f7862651ba04ecfa7253a3e8a018c09d044609b4018804105ee09e40788dfc87f71dcc7a942f7813a088c13682f7062a39da17bc09d044609b4018804f05ee09a2136c26d1cce09dc731426d850609e478d403184d218740f48209013a0c54180830b006239b473b8e6b0e420fec84c92890816141c36186e70cee39cc2ff877304da19721fdce7705ef0c0473583131cbe0c2c7368e6f0072142430587d920f636442648e710d861c3c73c403184d21874189831503d2088c13c8f591dea0bdc3498f570062141c284884c85ef187436240318616088c13c8f4b06023d2413483131dea3d64081872103ae00c430e86c30d8a1a1c17b90991e9e0f0430587d920f6118408d8f51100a1c2c2ee86291ea50bde3738209081619dc7a985ff0c521dcc1368658844702741348f471cd209f478e861d0d861b1437386931ed60c547b6822321321a8c0279289081619dc10485071ece0c0418585ff0c523d747af86590e421dcc136c8e3118e1cf2111c27d1e3a0c4c77b8031062a3db4180830b1ec63d747af85090c16027e3ec80bf20f50276134809f044609b40d3819b013a429a136cda504ee368204ec1a504da186c04e8f2504ee3d8a136cef704ee3bc204ec6190c2217ec01c826d1eda3c747b382f71bfe08a404e841329690bde2848039007a031400a82f729020824a57949d081605646c88387a39e047217bc509007220ac416880910fe04746c881590816025a136c6c304ee09b46fc803d05ed09b607b826c85ef09dc36180c5014e3af4077826d9e4e1c3c7984223813e09a46d18f471e3606940d3819b1dea00dc34b86c50bf6184430c861b1ea63d647a782230a12078c415882d101221fc08e8d9102b2102c20992371bf9027e13486c3013e011c06280a71d823d1c13480ef1ea21c3c7ad409f834a0c54134861d008e031436286950d0e5264944809f1b5238e204fc6a5013e069c1808da72089027e04f8da51c71027e04f82f704da36b471c42f7815a06446ce81a70b3109b6390860b0782075401c810320de142408d8805101a0afc41c87d70bba22043cb826d07f641ec6c8873d070e16942ab80770992192c20e913b1111) (ReplayFast.packedGroup 6 0x52c8b8410785d21c6c798408780960a0403a8087005e00e41c38107050209ec12382aa820f0a0413d824b1bfd021e025827b00ea041c2ed862d010e3c7479a8235046e0c547af81f71bfd021e083862d0bb601d4133808700ea012c13d8281020e0914316826700aa18a410486071cc63c64796823b109a0a7c1528f270e120b9214fc8810fea02140af833e848b18a431682090c0e0a7c13382451cc63af478c8f2d00d64d7c246849f1e4e1bcc22f82a510fe21ec47388ab0cba135c3b585b91e621c1c3ea42458c5a176c043c24504663ce418a80871e850a7e31685db1e3a092c79a82ab046a0c547af81f7810e3db2083c20900960a0413d807503ee041c14f8f1d1cd2092c79a82ab046a0c547af8f6d0ee646ac0d28ef6853f07dc08382090c0e012c140829f046609a47328ebf0cb6011c05388e3018a21e4204429f80ea07dc08382090c0e012c140868d1cc63af478c806b26be0a7c1eb887f11ce212432c429f891a3af4303845f0d5e3c9c32c849f11c23cb445f86d483ef08240fb86070782012c140827b03aa01d40518e25053e238447188e710f21fcc1ec83d708b60bc41338055010a1f5c087830704660e1e731833f834a3bc2183ce65034a3bca178c04b04f6088a14fc2090c0e196c32c86f3053e3c7479a8235062a3d7c3b98f6c853f0cfc134c24504663ce43b983151e85099e1338dfb046637e2133c23d048e3c620fbc607106620e441a41078412041c134860700960a0413d80750556092c123825105e2398c426845b07ae069443b887d10fe3bc4418880911ce07dc0fa865b000e0d74089424b9e3a39a412583151ebe06947b682411ded041e104860700960a04346827b03aa01d413382a105460a7c08382ab060e1964471887907ae116c1788222860f1bcc1838247067f3c9c19cd3411e610c1e9a58f6085e3091c731926d1d790aae6fc8dff1bba09147018315034a38346fa82418ee60902083c6070782015c15588e111c6239c41885dd0fae21e43f993ad09f60a9400483d9010a04ec17887570d5e11742a7810f01f61fdc3fe816b020e12542bb83d50a5d0aae02b86070782196c32c93170d5e0024212887711021d4441887d70fea4eb4042813b05e20d7407d832b10a61fea134c62d082600bc303930f11921abc9d3424d91821962120c0390c0e08b419c863710fe1ab42ed88e70ca9089e10d8c08810f1dcc303802f045e021c1eb86b50d5e1cec855865c810f21f443f87dd11ce1cec356865c8097021c7a786070096102c03a82271e3508b601c8d90844f089c18980391de9021e025840b00ea3c6c31186a3041208b47a580871bfa4f1411082371ea63d1c79985fd0dea18b432c88e1062a0c0441888191eb23d243908444810f08b47a580751e36021c18a8f58845b01d41858f1a810f01d478d86a30412012c20580871e6608cc11c8f471ea61bd43b9865d0626238c4738ef5100e1fcc015815f118d021e03a8f1b0d460824025840b00ae021c77a802b02be02143f6824102f3040c81d408780ea0c4c78d404b80ea3c6c0438dfd02f2012c1048249046609147a98f331e9608b47a78313049a3d643b98ef502be0c047a4810305550936027862307de141c1c583071dea3d24015815f0206522481d8804845b05e403a8f1b009609247a980870bfa37f4209802f044f0c4c18a822d1de9012e0438dfd00ea3c6c3518f4f0c0e00bc1268f530c2e4f440f48e6700960c542318ef51eb2089c83d424d80ea3c6c18980871bfa01d478d86a31e9e104c01786071dea09347338c290d463d3c113c3151eb21424113424d8d463d3c30393cf045b3d642848d91044f0c041858f490fb23d2a0bcc0871bfa01d478d86a520563d1c813817927a21a8c7a98f4f06260c2c209822d1dea3d2c0ba815f156d05e6352902b204e069410480751e361a948159027008e0c547ac8605010e37f477a802b02f23d3c8e8850706020c2c7a48f4b02061c840af8119100a203481d87971e661cf411c83fa82f300ac03a8f1b1e8e0c547ac86050a1205e443f88e7044e3d2c3ec824186023d22113c209046a09347998f530c5a104c37a865882f300ac03a8f1b062a3d643028d9120f6104c35a8f53049a3d2c180815f10963d22043c0751e361a9402093c51ea617f4043902b1e8e409c37a83151eb205e4104823704963ccc7a5862d0ee6195c47088e3106221e490a8ec100c209a404b9161034a116c8e88ef520f63d3a0bcc3151eb21a8c7a7830106260c2c7a48ef51e9600e428480a98fb241ec22d8268810f01d478d93c51ea617f40208221048e18843118f591e9e021c733830106260c2c3594087a95e026c0628159024e116c77a907b007214241c34075850a09fc7a380751bfa021c04ec25105c1021e13f82891cce021c01b809c810f09fc1448e67013a0784426827f00ea37f41448e67050a3d1c30486a5021a05e4413882b105a20bc418880910fe230421c861d044e021c20580a904821962054c40b04fe01d46fe86090d4a1abc37983d71ea210b43624087807a0b8411e8f33010e025c029806100c647dc217831b06460ec47a64087847a3ccc01e8159010e11cc05480a71d8201648fb831b063e0c8c7a48f4d067e06fc1d84473a53e044c7a48101000e077c01291f70bee0c6c17e44398c1209fc1428f470512)) (q (ReplayFast.packedGroup 6 0x3cc200ec76b00920fb47988be12346538418840178ed63c9c34686f30ee63cbc79883050c3e1c943a68f1f0d8e1f5438387b51e5a3c8c314831d070a0a9c17986d71186213a001c04700ea012c13d8f1d0502398c032884d00723c940278f271b42000c78f80171e5217f437981a7033606940208ef100aa3cb4314801d082a057c01581150ca901563d98f30803b18a417082090151005e03a804b00ca011c42680391e4a09ec78e82811cc6000c78f8049034a0c6400b8df9086609549cc809b0a224ae200bcef102060a04731804904f63c74039815f005605d494f8805014625944af86ad0e921e0c3c0895b21f20c42001c04f1e4e01241e38da103be0c0c1828ef100063ca430a81a70336083c0208df902ea1c9c0af86351e5a1bac798871705d22d0433c85190621000e0278f270de60c14797860506063bc40ef8049078e368434681d5034e066c02085930e4e4f0c02a800311c205640af88311bf2477478c862d1c4a3af40538061004a025c084843108461ec479840038de61814778805511c62394462880710b60dac18d82fd002e007408080c50226045c22d800300561adc39888bb0c4e18b413382051e31015632e8657082a189c3168df904ce07dc78c404f8092368423d842b018a3ca40d381a5003a02b405390451de2027475e840b085a37e40af802b045e015404287ef0fe2201c42d811d253e141c78f949f0e4e3cbc85882fc808f019401c804b050209ec0278f631cde3dfc18a8f9b27d63e5c3b980471f2a069477e83011ee6040c0438f9d0e360ba410482472136057c7024087863e3cec11982e0808f0a0473781a504f63d8c1408e6f27d63e5c3798047062a3e6c7bf87730c0a3bf404381e90602177c7b987210206028470281f71e7618b410d8226814308bc1114087850239bc18a827b1ec64fac7cb8209048e08cc7028f3b0602021a027c06500960a0413d8075009e1a8c189831504120c040508e691ebe3db477b8f5d0206041c7b282351ece093c11c8dff1e6a057c015817900ae1fb440280850232102c28391d0846b040c390860504121bcc3b982231bfe08dc79a862d044f0c7c32b82f50916238a111c773044d041e23d82228143188c18086a304120c541898281044209241198107048202846ee8e6d1ce639dc72f8e6b046a3992120cf9f1f023dd47d0833d1dfe3cf411ac31f0ee6057c081909a814311ec05041078d4608cc124862304420c04104831506261a340838f011f4a3ddc7048f831e7e057c01581030c0a05e402b831f11d61fb4402909b010a046426984c90e6a1ada083c6a30466188c110830104120c5418986f3020e099c1348ef31e6e3ce4113c4150cba057c01581158206238c4038112820f1bcc2fe82090c5a021c7018df51c1a38043b980a9822a4a5a043c62d082a015c98b88e111ce20c440c87f3119207e41328087063e3bec46a8f88810f3dc477c815f00560212032c03900960a0413d8075061601942fe8da11e3a398c7928049010e3c9c23d80c5034e066c0d280ad014e3af41138107041208ec78c862d0542232441a88c1013a102c32c86e91e621164796409d87d647eca7091c509ea13b42998709095d021e04e86f30bfa10549e180a91e3208d4796808705c908d6314865911c220c415188c8815308ec17040878e0e3cc2020c0491bee491201cc04b04f601d401c804100cb0c2c78e8f2904a601941714041810e01cc01c804b00ea08d44268f29008205d4778815f04f63c7401783c101520c1478f81031622028e0518ebd215e3c6410c903a81530f348c98ef102be0a0473180a904f63c7459c86ad00ca2cd2020c075046a012c14080408147075405180550fad08d6043803900960a0411a8e73034a0c547d28f83005e3c040af824106023dda120c5090c0e090211ac087005e181c025828104f60c4c1228e6d1cbe057c18a83011cee39ac28494b1020608d2122c313005e181c9e8831504920c047af8ef71eda3d740af85090483040c42582358d6a51d2043c03900960a0413d8075044e021c11a8dff1bba4fac7044235a78a3e0c18a8fa506260c0478082351eed021e03a8df900ea00e4794804b04f63c7412a82e9007201d4794804b04f63c74032c7171e6100e6025828104f601d4043841300ca00e4113c30b1e3a027604e8df880cb0c4c020c1a51cc500e604384130816012c140827b00ea00e47788df51df6397c77b82470082532404d809925720c0478292a900ca05242b78ef90ee63bcc1a5821b063e2f7a08ac81910620824133862d063e07d413282f2807301d40258039010e103c793827b06723c72054c1a70a3900e601c80870826102c1e0804b050209ec0ea8315060202a47b68e0d1ef639dc1238041013250bc081809b00a63b3c0ac80a3216e4a7a054c3010072021c209840b0782012c140827b03aa14240548e031ebe39b47b8824700820264a1781030136014c763815901460452054c509060200e404384130816181c02582810152089c6ee8e6b048e1f6404d83db02b21ad4a5842278ee6142402382351c02091c04c809b257201940a491070ac6089c79b42358a1200e430387d907b61ad483740a98a1200e4303804b04f61a940548f5c810f012c13d8075010e3c7418a831306163db477b82411ebd021e04382e083ef01948ee82050132) (q (ReplayFast.packedGroup 6 0x1fc52c445d830e529222cc3f509724dda222c58927390be617c8fc31f6a09e4740433f828e008400d833e887310e411b81090366111420a897a888b28cc26083a5284510e62b781090a020f249f189d48867024c33c93f2886307b47eb423780a208da1ecc0df037d08de0848237071625ea11bc109036608dc52485b5030e11244a483d9103a2f5a1ecc79d078e509ca018a2a871b04e42924237835604240d980130042006c06880dd144a25243e79065012e288403f8df28213042411b843112cd02be3ad80ae846f08dc1ec838d021206cc21881870736149c4a7812529462572218c83b046d10ae0c38b1c846f042411b895707b20e340d9842b150603442b78187073614041e484d927c626ac4f1835305b25192215c2370212255c1ec838d27ca278c0a08423830e0e6c16f81ae87b308dc08484150716255a1c6c237132204240288936846f06cc1ec8423046e266c1cd81b30846500409b90eb01c648d211bd401026e0f24280856f27c61d6c2cf879d0b6a0f1c00980230042006c215896f072e4c1446588cd11ae21740b590ed10e61eac88583bb07721cac1a88353243225ac3e68237117a26544c589810dda13e42a483f5281622e42bf8321071910ae2cf879d0736061c8758fe9103a217c8768c9f071d108e1ec8109036624dc215859f08624e4c21185c08863061c1cd88cb01c606c406a893a885704244b343d9821206cc20a8967082a1d6c2cf8431127a054c19e83af07b215ac4a9894b0856232c42e816b06e60d241758433073224ea219c79d071a15fc391911a88630e5c2cf84150a32254c21588d710e6328c49d442ba7264c04211c94b096212fc990895c882b051ca0043ef82a63c321c3c3c7079215ac33990f908820df47f1415789d64c82092c5670fa64522084c38707de1e7408481390736447c0c3918d1fd22074092835110be43b41c781570a3229dc2d18c9e82af06cc010801b0f9e16ac87992c501ba1cac3d380d10502068472e41098eb60e1c1f78157036610544c887cf0ace1d6c28c837313164b143ca85a30e56191c601893110e6108c4ca90f92292260408489868847242c4b644158aaa4dd446b8873082a0e644b6441587760b1c4b6415782b2004c01180210036055c1c2841512de36bc4c844158736061c8c6812506aa278a1f7c3870eb60564011801b07de055c05783850ac227b41cb899b152229fc207c18723e90fbe1c3899b02720e6c875882101c61ff4465851914fe415454887cf095612c44f289b1046a402c4e58a95287e29621c3c3ef070e0f544f644098732270a1c3c3ef071606cc1c3854f07aa278c4d9947d169d0fee9fe83d5875e008400d815307a90fbe0d9838706aa0e2c1f78daf0b46153c1e380210036236c435886d21da4504601933d0a12273454187cd01be270c0698ee487df0e5c1aa838b03660e1c8808a908717159c3e78ec4870f0e2c7a2838b070e29fc53b93fb0eb636bc9ba89df1196054c19c90c3075e05ac2b5859725a629340e386c9097247921c5c3870f9a1f3c53f8a7914ee4fec9ba88d710e6242c4e042db86be0b6a1c3c561280906ce0d9838b070e29b43e785670eb6280c1c28137144e0f1c7628989015e43ac40e8a6f21da500c1b98a69233e1cac6014387871606cc4a88a27078e0d8c1f789891406072c537917f13ba1d54a01838687df06cc4a88a2706c6463450143ed81be10ba1edc75f07090f662b0875f283d0e2e5358a0303662544513802100360e2c4c48a6f1b5e27740a983af07ab037c88d438b83662544513818707360494537438794d20c763bd8735122a43b460141b38366014453541b394de06cc53683c71c3629a451387350e8226240e48a270e8226248bf8a0313ba1e743aa835711e906ce1e38e1b14d2289c28083c90ade50049f18137028e27744c4839f20aa232c071831d036508de2b18236870b159ca0f433f81be2fe219ec75f0673054ca0f431d819e26fa183c58f0a890be617c828304fa3fc217cce9b04ee3a3a179ce7f1d1a09fc75442f1a70a37b208ac13902290aae34b9128854f159c3e7878c854b4a4c8d442a381d23772150c5ab0ba90a7e74c8e7f04ee3a32134c0a721764d7a026d2ab009a06a2133c3f5079e11248ad8887092504be097918283a7074c317863c849f087c7f5424b84b24c7c1304245827602a2121c0e105ca3b6a120c07f0c9a134c8aa891b123a421485f852a846b1d7c1bb8234846f04bc28d42358ace1f4c8df4227828e2fe2111c54d0e6a524a107ce27119107de39b872f244106f66f1921f1d5906d69b488030af64b6a0d3c559228904661d792d2822f034425e83f5027249bc8ac40c58272033c06281b4822b156403f92688227425448041098a960f3c25983f505f1041e121869082031d743308794818b37bc87b402fa5fe4b9a004c02f001102be00d802302ae507a056c07f07ea034c25e80fd234e125a054c35501471b048ac40a18eb6108497a87c4813b12940e34087879e2232026c04d07d501d62aa80658276418a02ac5a12479013e03e8187191d012e086933c808f0ed487e93008073184437f86be803b06f4057840701c1005e23d842a800701d40258281008e398c01c8f2500ca213413d8f1d00061dac0278da1034e066c0d280411de2005c7948615003a1c943a686c717c2) (ReplayFast.packedGroup 6 0x13c4ab829106c62a442d183b9231605f222fc21d0872157c53b804f12ae0a441b181b30042006c4c881cf01ba03444f28ec706de26aa21cc04f12ae0a441b181b30042006c3b38339283e26440e780dd0736034476383351d910f0e16c8c2704390b66148821d009e0f0c21c939727e2278ca8d89ab05b20cfc2f38990887302544f18957247e10e21a3c34702f910e62ad8a91084f1d541e38f0f10da2254a7e877b0e5610e453b43c38522013c0d98553084e13042e188cd21da27b43ce859f02fa1ea439583c28873157c9b744279e1e21c489184c124d5103e2d1854d0f3a1cd415243fb8b4e47ba04ac3c700260f2400d8565087213ac04a43ed80e6491a1a3c3470ef50b162b693e2852304240278291151206cc10e82c512c2109c53d90551196038c88f8997152e36bc1ea89e8858b109c53d8a890b3615242b682c515264fc44d682d9098216f446b84c107da422c4cb43ed831a051c8da81c9037e0e540638f10858b2a241e58501079212fc98088cd21da4fbc4f482c5132e06340a391b5152e1ef497885b114c50b161cb840e85230424148805112c10a460278109043a06cc2138a7b152e168c14889251262038c439911f132e072c1f7947b13d10a462d58a970f3a0f1c1e587ab0d4a0a4424984e509010a460e588a923462a4c9788a62843b0b140278109043a01444a58a550ab611cc52c8a4d29a21cd460189811256072c8bf889529fa276210ec291009e16ac010801b043a4a6c06f81cb085e479c29b87b51d89087602880130036025c0848639036617dc01085e501ba11cc7d6874d043a0fb44cb899b132a262c03f864d0e6a393a1f6d11f10421ff409c8187073612f403f80d11d7605fc93480fd0de22a4a10ec5f70bca1d3431c896712c224dc4ae895301a2087439a8eec8523013c08481b30042006c16283fb07da037402887d10bee1794239874d0522259c4b08953126e1cd40688eee852317dc2f284730e9a3eb4009801b00a2025c1e3845f132e0a4425e807f027203442748b5524d1117e009801b00a2025c3e8836308be53444c5807f0e6a394a22fc0130036014404b83c714fe117c08b899b03964b3470283cf14cd124e5318a970a4e265a148c3f514c6265c259829087f70b141fd804e89170e6c0c380d1017e0b4c45643fb821229542dc83ed1302017452584e90fca53444a543ed8042006c0e587d11d8a14dc1f642c5858a29440848a5514b21e741e390df0e561cd41b28a4c87870f1c1b289de858b0b140d984b90aa2013c1c3c5c311ae21cc5a78d9b07360fec4b6436582660f0a162c10903660fd402784bd06ca0b141c3886910ba05ac249857f0afa270c1ecc39928d90e1e0848a890042006c4e180df073250441ab89e30296519c5fc899086cb12f4544895706c601fc4e18399058e034c8b78e1507790b1606989c284bf14041e4856327c5053ea028a76812b025421e404f8212290412f8a330aa606cc260814f134e0e1c2de88d71002013c1628948809f0cfc027425f80a2053c4d3894900fa042452083650036004c04a804f0bda17941ec81cb22fe28ec33e83830c9e38f2027c14f134e042452081b312f60344027894904be0144519425f81a2013c4a4850107921304a11825f074a233c4ea91bd27c646542b68a20809f156c1b2804e884f157ca02425f878e4c0470d8a2a829f04240d9825f1476053c02889490b7229041e380130792008400d8a490f3a16ac2398a2b0b46122c323864d1442159421d84e5144a0174355842712f638cc0e5810d12e1122e5208a4908e628ac39a85a30f3a156c26187a9091624bc4958565111e225490d8a208917156c3d482a5124a1d3c294875501c605aca0f925513aa054c4bd44738aba5012152c7a921da471a0a7c25f147604240d9814f0d9e26e20a7ca3b148228cc0d984c308e628ac98088cb119e23440b591bd11fa0a94510814f1292024c9f9864705ae1bea0a7c1b3148228ec2618a3308e628ac98088cf112a053c4bd8a4920da0f544ea4473948228cc26183c71c362524825851f1196233c0b591bd054a50142af8a20854b130c2ab864d07ea0a9221cc3c7079210e212fc25f07b228ca21cc56509d651421ecc7d10366004c00d93a10b5625248af8a21012e12f403f83d9144a13a472643d983661f442d5915f144212f41fa93a1129229243ce80130042006c2d28427052225ec76281cb0a6e0f62148c1870521109e0c0838d084d0a4609c945684bf04240d984c1070e097c9f88a21149229041e3879d26da23348768e1b29e628aa12fc387036613040848a41078e0f244a491f30522233c039807f112a288433b84410abe28ac524906d04bd0e1e2cf8a48852325240d984c1021229048f988cf228213f412fc9d5129226e447683d512f508de1d790c302a651fa084c1b3002617cc010801b021210e43ad823709822524524859f23e6235c4008473137209cc06f80d311da25ec1c380fd05720b2c51d87cd04be402c1d780970521097e4dc894923e6235c400838701fa0b2c51d85ed00362754103825e870f01fc245856b1441097e33a8949027647cc46b88010026006c82380fd06a20ae41c3825e89170f1c1e4807300fe4c9c5104473929206cc26091f311ae20044d382c580fa26e406982c4846f08dc0848a3288c71524839445f92ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27221c3c17d138e270c23689c513760e1c46b88731002270c4dc83bb072a4ffc1cd93e512da24ec0a9911d1bd905f64e1846d138a135401183c707960f2493588d711a2200447e817d1382120425484a7018e1b2407e86fb00e6191c326843f137505f62f685e50be627142fb89c309aa49ac46690ed0b3605f44e444819372270c258926b11ae21cc23683bb077e4ffc1b1825f127511fe5a9896c88db13bc16f82c71389118e5ac94cc83b7076c37243ef898e0fba1edc2cb07b5059e2ad8166830b16940c2445f8c1641ba21ec55d08fd10ee3b392748873167423142a78eb60a9a01cc693007108b6305822c87170f2c1c54433a26a008a213d1c9004510661e387da8813155c90d41558aca05521f7c54d143d0fb616b920c87b7034c902407b8a9e01ea1ead24d240107ee06981fa87871684905438ba0b6008a1c3c55123a50e0e2d393f687033b0c0588f46868f061c973833f874e37c2192c4cb28550b660c3859f23c50abe144827d1fed02160af8084853315a42b787d485230a141438e6284af16b428b42359e2640ba102d3d3035106ce29e8598830b12dc7c841639d3e3a0c1428eb2829f3ad481f82891fa90396072828505123a1c75182af1cb103960728fe520520abc76c40e585063a2414c8eb6815f3e3c7bc8f55297e3d0204acbbb178e1cd45e240759736013e5c987351731012e06a83a10361008e02789f500ea012c0d580230366008400d80dd012a283c2609423074226d204ac9f5035601444a08363022e27e404a8a150986016c2e685c5015e081203ac04f00ea012c01181b3141e27d49d0805d128227fc1b19065022e27e203ac0230096032402581ab0366008400d814e8097008c03a804f12820394507804b031a16ac0e5929b0f3227d41b191f9143a11cc4e98a070eaa168c39a877b1caa24520abc755027622e2072c04b0046154c02781b3078e0f244fa807512820d8c072815700e6058c2df88cf030a1cac11a8a070abe110428d864708d908d602789f50046061439a8a1c830b008c2a9804f02c616fc467889529fa0f544e9415782ae058e2cf8a1c82af0d8c2a983c70b7e22d4467810d112a45048518643140e14b43bd8a1c81cb27d44a0836313f212e49c888cf228246f444a83f50aa601fc71d841902c647c42848a070b5e057203ac33f0095008e01180750097013c4bb40238046013c4fa40238096061402781b300460f6c9f281371282039450a812502ae08d44ff89f9136a268c1fa84b30ab203541af8083238503963e793e512821d7c06884c305be31643fb80fd00fa01fc4d1900b13f102be1e383cb0be6179435f84808047013c4e98023009e26d2011c01b0bda081c010807501ca0e7c0c2804b0ace013c0d985f70046035417e83b11dba3b5418f81ed1dbe268c1c080ae8097012c12b4075809601d412bc04f141d087605f8eb280eb0e2c0c2404b80ea061402781b3009608744bb84c10eb61f3462c88cb068d03a60749024843b16e4278801b004203740d984c1009e08162f285f30d7a27fc50e8977142a03443558ee68097061403a81b3009e27fc4fa8347119e235c8de914110e6012c5038549040a274c19e93e50ad625044fc807f1959081620a89b512820b1c1ce911880970f1c2b08e1b0b5e0cf44a093e713a615540254075830a013c0d984c10522285416c89f90706233c8a08205128201d44bb8257043901d62aa856b078e0f2419e89d3027601d44d18679088201cc0b4835513e908160d9804f05220b644fc843309820e0c465856b0bee17b40118021003610549f780dd12ee0bf44e9820501a2476409f93e1064a3afa1c1d27314390b662dc81b30982102c279804f142a06cc010801b136a037c9b98ee88523013c0d989f5052227e416983470a32281c2cd82d912820e0c20a89768707241409b9400868f4c1450e42d991ae20046f680d313690a46273932084af1b3c4da421d82720344260928124fd06160278a18829f03740688ed0821307b415d8fd8809f0e1c16c8291043a013c0d9814f021206ac1cd8185184e117a0c2c0d107a620940c3839b0b6a0f1c1e48565030a0734215895d0ece156c0bf8139224201cc086843d0a2612c427285cd14f2298427c85a1089249442c14185a346017453082df00a2316c4a74109829e0b64148821d0212061412b83ef2346261c4ca85f30bee1794239899b0e9a1af44c587352959095e10e81850aca0b64148804f021206cc1e383c9039607344ca893709860b7c1b183470b9a10ec21e94cf04ae0954a2a4347a0ca261c4ca85f30bee1794239899b0e9a1af4821898a830b053c1c383d51321053e16c8291009e06cc0a780d107a6038c434842b1e1e01120a7c38705b20a4410e804f0026008c010801b029e01144b789e303960cfc8d1893d05be276c1b1945313d9053e1c382d90522087402783c70eaa0d5c0a789951506072c8d18a61152a500c2d2834714f1053e084804f043a0a4416c8387072e0d5c3aa81b3030a130c16f886d112a45041e183831522109c3bd8547029d0e0e1ab856503963b1419f91a30b564a6c0e585f30bca1ecc3da86bd1efa3d8434188b107050f0e1e383c91322159402889370fc60fb427e42d985b20e1e02782910366154c260838685b308741e18095009e102410e83c3012a0b6421c855f14ee) (ReplayFast.packedGroup 6 0x1c1c172416d807a140428280a71035047e298859881b7376c9f682791ff902566ed90108127024c141828704f23ee2049c06d1d0a09dc74a406d84f60a1473d401f85060a1c6da401da35a007400f8493037601b40e784df0b961eec277406da35a007400f849303764d042b68093214a13ba00ec01f0f6a007c08f80950b7206ec8d681a3039e00743ad856f01b65284036853902d905ce47f92651a6d05b63dd87cd273501b62a2859900da06da06dc58d215100760dd9461023e02542dc81cf200e068c00f91ad05721ee43dd87b505ca1c6c00e858d08ae128406d80690a8a151c1ca816d019205cc1dd8871224653c482a8bc082e703242dc851709e105b62dc90d50b7e235c43983bb080d0076253801d0935047e0d1801f235a0b943da87bb089e1c6c00e8d3a812b06ec1d881bb02e612a400f87b50f7646cc24980c7023e06c46be85a1012a05b20b9c01f0f6a1eec0d181bb28c246b427f9007039e52dc0cb847f0041047e00f81bb0f6a1eec8d98493095206c404a85a5023d02560e7872b02e64e7404a84be82e70b9c3ea829906ea1e4a08fc39503760ae400f84a90362047c0f38b530d5612fc3e68c6119e6519c695411f837651841f5801f0932007c0dd87b50f7646cc0d18493235a0ae41ca80c7039e06c40a581e716a605cc25f80730f9a15bc1bc82dd0f2649f40bd8309032e0d2c24d806b023e129a0f3cb85298a2e520b9cb5302e64e7425f41b198a20cdc688417382e606c42c081870f4a33cc667892f098e1ffc07e4173903a208487687fd0f4a03f43ce84cd19e505b667b8d7d178e34bc6b28d510a960f4c1e79240803f06ec00f83b0812b2d4c04a402189fe525200fc1bb003e45dca8682e1235a007c24e81bb22ee0084249925f02da07640f390fa8043006c01080da82db46b400f849d092605cc0b6833504ba0d041a1830682db05cc24981bb003e45dc8d6849d24be1e641629461072a17240e783750ada158c12e88a71046008487d816d09ba0b920b6c1cf0ed612c415c900d09ea1c4c312872b06b613c40b680c921be2e6a1adc3bb06b621c4891926b17422d4c69c438b84ca3a421adc3bb10d621c432f912324d60d6c19b8c5086b72d4c1ad8bba866f2eaca338cd882e7007c0dd9461235a018419b8173037646b4a30801f00c20cdc2c7849d27c50cde0e784df012d0b168d6801f093a06ec8bb84b109260e541c587c307620b1427182e4858b163c15c81cf22fa4f8c162856307ca0cdc203c5111a110cde15c833718c6519c67a43e597322f1419bcbdd066d0e2e0dd91b2866f49cc9808d80866b0cd419b8306803f06ec00f84a9039d007e0dd91ad003e1efc24b401fa35a007c29985351699007e0dd849309da073425b838b28c246b427784f109f6135c25384070f86101400f80a70b1243ec28883e5200e05b40648517971e2e4c9168b9a82db33045ca8c3d1a5e4b9c871816c87cb120c1f284e082db401c688816d1a4514466968b99188234d4662802f8b3e00ba27dc1bb235a164c24b44f19a0a34240648b8c89df4ad48788457298d13b625581cf22fa0ec2049c56d012643c2270c5b10efd135e29f87c1094d12de0dd838b092651848d682b9072a031c25481cf092e16243cc85930f7e129c95a84070a6610145ad801f014e43eca7d82e50efe1c7435283bb10d621c48769123096e135c82a94f101922f0226bc4d7178e511c67b44d78f4e1eac39a85a51ab512de1dd8871224621ac87684b7097f2f1467a8c63068e361a25bd05521aa1eac6c04497892e1b7c17244a9a35a4964172449b8a7212842cc449383760b9438b87030926164c24bd50d0761124e0dd82e50e320e2c38191ad003a129c2038539003e124c2cc866305c1124e8d682e50e061c64253853f0e2e16243e1447f88fe115c06d44819e1638ac0af8ffe88ff01a403690870a8a1ee43de849b0b9d109e2e1859f23fd0a7e14f84271f8209e47d94427850609f47f7426d84da534a1f4c37d21650e162d5932c8373033c44b417d87d24b1c5fe401393720f2401183cb00261b7c25780c7037213844dd89cb09ba26f41c289c702fa270c2a984b10b3e16f4466865f02da270446b8801119e45048de8895078e4c244ce84271c3616bc49d815d06c647c432144278026008c0dc84e11376272c26e89bd070a271c0be89c30aa612c42cf85bd119a197c0b689c1084e01cc03f893b028e21d2213c02300260f2c1e483878042006c06d86df095d0e16009802302fa270c1e583c90042006c4e586df0f9a12bc21080db136a0ebc20a89b3137236bc49d41b98866004a0bec02324b2004a0b6c73506b5004e2f985e502fa004c4de86bf084d004e0be83870026271c0e5847e802727144e586ab0bca17cc22d86bd070e05f41e3801300361d6c3e78385037226ec24089c10a2605b449d809700fe39420dcc023078e0f2c0109067292e06e4a63448182fa1f3c4e289cb0d5617942f9845b0d7a0f1c81e438782fa271401189cb070e271c2d584732832270432989ba870f43d40be433d879e3aba0bec9b51386271426a83c702fa271c1c3833d20964c0449d8e1b13810cf62b5846d137227141e383c90042006c46b88731002120406380db01fa0cf403989b327fe11048d086791339120646690ed138a008c2f985f70bda179483589bd25e2)) (q (ReplayFast.packedGroup 6 0x372201dcd8d0076364c00480f11b7500ee0008db11b1a00246dd822b27a20c4c11c83011b3e36dc6de815f02f20c7c42b82d306cd00de27f85390a621104221847b298500260008db1062a00046d88dcd062600046d88009002f0c2c6df4009801236346cf802b000236c427f853d0a620d440af817b002e082411982491b6e371c02b862d0bfe1dcc8d58dc32126102c34a4017801236340af80011b6213fc3518dc30a122aec10c822f1b6e4b646e34009800236c41898d9f001236fc0008db1048e13fc29d853104424f1435185df0c42371c6e18dcd0f2614243b98c0904364ed46db400980020c2c6d8400781de3662000c01705ca00046e780170b0a14c4388871b1b92174414481a11b2500066e78017000236fc0248dc7006e002401d8dc500b237246e780170e0e372c34486f3000236fc0b080070c1a163c29d87cb014e03dc413882f117e230436a84b90cb1029e0008dbf041208441148db71b1a0ccc4484059801237240008dbf002e373c0248dc7007637143798161000e18343ea876b01ea195c471882901ed00ee6e79341002d00260008dbf002e373c0248dc700761c443ea86c30ed603d422d80591b8600046df80171b9e0584003860d001221fc41688e72902196c6cf840b0826029c6c64009a0f600241eb8d9f1b1a102c053c25102e2026a02ccdcf002e1c4407a86c3007600046df8161000e183430d84790d7e37143498dcb0dde4d5a01bc0011b7e005c6e780491b8e0584003860d03a200dc38887d50d861dac07a80a700b2040c30d84790d7e3714343869324461bbc6e54103800236fc00b8dcf006e1c4407a87d5000e13fc6e18103180e14241868d9e820700041be8dbe814f0df44d44037800236fc00b8dcf0092371c0b080071b9200dc05380590d52047408141618c5a18a46db8dcb0476429202cc72100b104760038dcf0c1a07442ee86ad0f9a2a02081c007104e03dc6e787cd01e903dea408289033903d600b820905c5029e6e48007006e00046df80171b9e01246e3860d03a213fc3ea87071b961a2431482ff1b7a1c8407a85dd104e029c1448d9281eb2a1c39a8a74814f001c306801705c2082413c81e2806f37240008dbf002e373c02480371b8d01263c48be0806f2a3c0008dbf000e0bfc6de830d1b3e00dc3908d2f1b9e183400b82b903a2163c2c685390a7601243ea86e70e0e1c6c6e587cb1b8a129c3448629072a35cc2ee88bb076e123c41388f110d24de436b884104220aca024c721151e18340e8876b06fa1f349d88c0f1b0a241c35386490bb9001e0038017009237340008dbf000e13fc6e78785242d02161079378800f3724144800680b30bfc6de403b89fe00ec0198dc307e2364a029c0f51b2500066d181a1002e00046db83510a7614f42988d930066014c6c6822500b2371c9bc882b10b60a546cf817b02be039c6cc8da3003a370404283051b9a1e4c3b9836d06d60e7456a408586a2163c29d853d06924dc202cc0531b1a364c00b80011b6e42bc0738d9880a7364c0008db7002e08f402982891b91014e17480498e22373a00bcda30342364c1418dba800f364c002c1a11b45000600084ff000a183c30486031b8637246e383f12732065c6c94005800a0c7c6de85030636079a002c0051b260974413881910620004106835103c2005c0038d8d00ae4eb40f9862f1b9601246cc8297036d01260db804900a645da024cd8d01ee3712003c0491b7602140fa81f30bb6001c02c82f51b3236f40ef816c810b0a5c6cc94cb00a706ec6d1404984aa0b8200bc1eb0b22163c29d853d0b0a371c31691f7275a014c02c8d8d1b32029c0b680df2862267c12d945b1a760b92002c25d002e370c01d882d1056202441388191062000410681d10092368c03983c110fe362c28184f70a0a067c6cf8005060a0bf46e6831b20f61424230811d0236056c0b0800703f247dc31986310a5e421420e822c800b07ac1a8853b0a7a0d2c6de800502061f7c02c90a11b3101260cb8000802f005c6c98285105e2304000820d09fe01240428d8d273210b490f8dc7254a11e43168dcd1b921dcc32b8dcf0dd21eec6e54085810a000214ac19f1b450a160008043032f3634042c0e701e236646d1801d1b75012600b8d93041a37140428043009102166e28d93105e23042c684ff0b0a02146e3862d032e102c3bf83ea832f196432d86e70de61bbc3b98dc91b96373430c8846810b13fc9cc804981e6363200bc82f118220b43f9820d09fe012400b8dc5050a371c9cc83111b1a102c0168057010a065a00bc04909fe005c23d8dc7293e0fac3168dcd08161dcc32d428589fe0fc46e480490c5a1bcc32c865708161dcc9528dcc84f300dc0cbc1971b3d097612e84ff04f1000627f800104f3183c304860d0c06370c6e48dcd1b8e0fc46c982831b761c3490b87831b9d000600088331052097681c8037006606766cf8d93032f06746d140019b820c8c10684ff032e2064413800123ee07e46e385d9207200ec0168dc327323632000c20d09fe000402b903926f236343078dc72732370a0cbcdc10646083412e81f5052a065c6dd425d9b820ab46e58323041a176c3168dc704ba36f417a800703e60a540dbc1b71b75097629d83510a7a07ac1a6911683cf141417e41b78e060b920cbcdc1055a372c29d858f0f8a) (ReplayFast.packedGroup 6 0x134c20442238b46088a198c75b0661055e2ad8156893712cc6ea42a38736279208ac4bd0229085680d8cd481d737a410a80eb054504be8b1830f025d12668628317225d125e1ca8305219903be07785ee89272d940698bb6891f1d2ca344257861a123a09ac13504ad123e18794e0891b123426080d301c23b2c768871b1d85115e2248456845b1d9c0a983af231208b223fcb4506aa32da231d173176d11868c3911288b30e6c0d7445789664892096c12d04ad111603e8c1288835314395878c88271d7c1b98792880f13fc88a8e4285870d7c16183be87ff0d541af8bda87e31e7421343eb8ebe0dcc86443e58d2e1afa133c54b0966099a1ebcbb7044a2eba1e5c2bd20ad0f26867901c86ef0ddc96b436d85a60db21e1c2cd15810f063af912680e301c41a543bd890a121c1ef876280e31514320807087532abc1af8b5687431b7c2564387925a20fc1474379879e2e921bac0c705650d3e1a78c7b073a30c21b6c54920ad0dae1ce905686cf0e6462941e5897607921adc4db23c10d4e1aa8be5267908fe129823f24610d3e1cc8397183d0d3617f834e86871d9c1d787d50f910b7616e93e525310d0638586ff088a484a06ad2a30865012e06a8459009503d61e580f4866f0dcc3e6878f0cc219a447490fb0e510cd68779374866700640088097114d0c8e87d929486130e5c1844311908a21ba02fc14303de033403b83f700bd0c261ce8c2e860f148c8b242998f4e0a6437b42fd87f2200a17ad0c30b2e47e2179c9cd2316244a126c90b15a103661aa88132679035e06b80d9004907ce163855b06c60e7409d8755048a0ef40f9906910d221b4428889522820cbca20933d00ca07c42ff824d11a90b9e03f84bd01f90b260f89102849b093442742c586de026a158c6cf0986034c37c849501f61a948ea42ad8df223dc47c816b21da24cc24a429ba8720ffc33886e2838b193c8ce852d288105de1fa8176813b0ebc0a9876709ca02748fc8ff3038a16442cb84a52186171c2a2409d875e054c3b384e50b9a172486181190b2e027418342998e5647f214bc52924cd0a563ad9395251d0a468a08064850b0a6c15886f884ff134c99c419581a20fd425e81948207040c3b0427b8d424a520bbc2cb02ed09e69758774820f15bc1bc879302f6041c1a64277a57a218212ec003227508f6132823c81e303c47af42598d46036a12ac3af0206430a127c9cd10c642d2004d0b500122d3a116c66b0cc644246b741e581aa324a046c37b03ca0232115c6b90d010236046825882cf059c68741738b56072c2ea4029805203ea0b3c22b1752063462782c719ae0e640b98d5b00a216ac0e58b1f22fe43cc64c8d5f06aa04ec78780a310da21bc69b91410ffa1594a0c81670ba2356408684b101a6454c0d44173989e335c1cc82c7077621ac43890ed224635840b9859f221653c4995872b1abe065c6ae422b9ac208ac6ad822d1aba313c1d082c905b2335a116c22b1ab608b43a08d5e845b08b458f8a5b14ba4a62116c22b1ab6155411680e311964dd46b0422da23e335a115ca5d14b608ac6ae822d1abe159c3e9824f0eb612ac380910f04a908b6127822d163d093e12790c7193108ae1278c9919ae0e6c115813919ae0b7c7f442558f9a2c7c92c8d59022e34dc27584aa849f093c58f835502820952127c0511ab6093c6af825d1aba13546b092731196038c9078c4e84bb050426c8c0106a60956a718c4e849f5444627422d86c653d4627422ba18e2c7a112c185239a4d1a10fc3410686044a109c6a1052506de0db8ffd05e609f47e7420b8426087c9dd82252026082c7f64225841a093a109cfd11f9a08ac1098e1927763eba10fc2251c82087c71b4225844a407a10dc21b0459092626383cf08d108f60018f5483eb07d41488f2b050639d20facf1d245e39a206dc09303e902d613780b1016a06fa04ac0db012908be1178fcc83eb07d4119c23305123982119ce7d04fe3a2a116c22d1f8508be7fd827d1d4d08b680c827f1fe108860c388552505086e10d8fd304ee400210dc27b2271086622483c284231d6c633420f89aa4c0c825414981a612d2044c149011107e62c987bf095d058626686ab02c107d60498fc91fee09f475041f3858e0e748cc41e7a4ee2ddc1cb8b8883bf0d5c48f877c83a32d6423181d107460ea45bd41d191362daa0b1c09302c60abc7e241b785e60a041448fb2833b061c1cd8bf0832f15ac3ad87cd23bd05e65f2816882e343e42b5830f0f1905b63e587070f8905862bf85811d4a11aa08ed227268615242a78b3c82071e843d1910926c103de0fe834c81eb0f241c3802281df18543099124814f0b744f5409f8aa615246c040599796134c5d34057a8c61eaa029cb8907322d92024c399153500ee1d08399171500de87386c2806b0e646104017873a30ca004c85d10d1001e355880b25e100161be938a800300046d88017278a00146c98da3033e367c0038dc3006a371c30080011b620c5418583011b9a36fc6de8509013d001e0008db1002e00246dd81d909fe424c2168dc5006e05b4003403789fe00046d89093002e10b46e2800900a636ea00bc0011b62005c01d8dc71b1a00046d883510626367c0af85310a7a05ec0048dbb09fe14e429d83151b9a1e4c3b98b370a12370ca619093006e110c6c98479050e))) (q (q (ReplayFast.packedGroup 6 0x52a2239c0410fa21f3c02882d308e614a431a899317920d8c212861904ae2ef2294ccf900b62e1a239c0410fa20b4c36184730d6a11ea1adc44f06b600dc34985290d2d193e2d189cc8c97134c03f86448c93130c929464585ca38c2320cae915c22b7416c8ac28c7f2beca338ad48c3f334c8628cee80b301645a04619a346157c701807f1746016c6a9455f9556016c5a0447f889e435ca0a87b3023d11ee1728f6888e72eb43e7805b1acd0106028855f039611cc020847b0f9e45fc67e8cb7072e05260e5917f08fe0ee4434816b196e16ac16f82451aae468ca0c8d6b1aee0524635447b808211ea2afc473008211ec3e78423979a108c67e453d80fe382a29cc2e50c3114a629c9156884704e4211447b8fa21f3c6c4447380821f3c5a2446b85ca036a018c2e500610166555805d164501063e880590d8614ac2dc83e308ce0d8c23d845f031a010405cc4730aba04cc23a90090f6a516c0a64041a2fe06341b1855b05aa16ac02083bf10d621b48de9141038a34fc64b8d4b099a1abc15783530a1247b2020d17f031a0d8c2ad82d50b561594a0c85d109620efc435886f110a1ff4234875503be0d4c323810d035202e407d80c7037e479c29e92fd0f6a0102234cc9d194a32ac35780bf08921684235445f86c60b545d884cd0d5e02fc1df944910d60bfc187830d110a3de47d38f0308be11a2233c3e305aa16e4593821515fa147c05f917f15d60d5c1cb941110d620f4147826515ad0f8e2d585b9168635a41f18cfb0ab60d8c05f917f05a6011429483bf0eaa04ec1578353072e1594a0c886910d621b46ba8851110a405c1958d7f08be1684233452b8b7217340d081cb042a0f8c1b1847b1762087626686af0439005e1cb801688f701748c68cde87c72f2c02e8d68842b2c9c02e8aae838b0d8c29540598fa207140999403282612641e6872b00b2072c0c686c708f6402202cc2d30c720d8c10a83bf29a221b45e58ba700b24e320e2c5a90fa207140e591a3269e45fc1f183630a520b541df886d237a45042af852b8c9a01fc269852a8abf45fc29482d5031a295c66a8a59192e0d4c08681a90182030c2fc82e5189a031c30f452999f6355402282d30bb50f8e5a18afd16362bac326835709f60e5c45941c58fa207148d1829b85a618e41b18215077e53444368bcb178201645d38895237a450414d41c58b521f442e685cb034218e41b182d3077e21b444a91bd2282071410a94d117962f0402c8ba70537193403f9147081107161b183bf10de23f43fe886d2282225443483e3179626644cd81c516ae14a45dc91e10abe0a6a294cbcb02d614061588b6687c746341f1444387e614a428084428c732bf445b8aae8c6f2d0c57e8aaf08562cc210accfb042a2e2a31ac13908b118ce8ae8b9a8c6309a4217462f997e059c68c948b239a0612043c5a1010d18b61328e208c4b2c346858d2100fe1892313d347057a518a312c4bd1c0d188e16984588c432e946698d3d0a4e350230fc26507010e0e2d58133070606a230ed0ed268d1866169914e8c2f16940b3442586c640cc4369141112a21ac876865f0ab61cd42d190e50ef6182c8f887a728f2142c08887530ea21e6c8ac86b10849177e03f85de8c2b33141a38c408c27103445c461184ca0aca2e2c5c5153d0a962d182a48c1b16ac0e58d430a6e1742305c5a329e5181e2d581cb240617420bcc55b06c604e40bc441b96062e4420d8d0c8bbf000c70540ed8bbe3a4c0768e568bbf039c0798ed68b172c1c1ae8c86802b005498d45898b12427a0ffc58b254d07a610081ff0bbe00340f4460383fe080400a93d68c031a843e142679ad6355c6c082671aed0b3e16982bf059e2f4a2fec75f06e643e22fcd207085d096e12d863f28e100f601e82608bef01fc6a640dd922e0d2a034c0dd00d242722f9c7a321f64d840fe83b08be314cc29a864525dd17b6068826680d301a406e45e78376073a2f2cb5d05962e5a2f1cc87187a07b45fa45dd82ba47c22e4c07d0b9107e636f81f90f85176e1cb82448bb32bec02e8af08b9301fc5ff45c781022c5222cc18708b10de65d78379177d05be0b78d128b8b2c0402e8b0a8b872b2c02e8ad48b8333d41328c628b2f519c630458d95462a9c1e78aa08b0b2e9c1e78bc08b072e7403f8aa2815f000c05742f7862a0bda2bec57d27e9144e289857d88f21b1a2afc5e30be21afa2a2d2af125514ee5828735161514be65f8cc50e6a331a01ec03d24f5149688a83e48a3f147c5a186b51645147e35686af164d147628e86ad0d5e345a28ecd330d6a344a28dd3d30005145e35a8eb88a23038ca87450580fe01f45f64503a2d61eaa07bc76901ed14063239440869b054c1d78767069913ee3aa83570ef913de3648d6e89eb1b3436585dc89e32f3c5a78bd889df0e5c1ce8c2c89db31441328cd882a30e640a844eb8732002226fc7350941135e2d69162898f14cc89b44b78da207da25ac2eb071112ce269881084d71e7c135838e828707bc0a1832e895f2b741e78ade895b0d5c94844a981a60592253c3611969129625d933e89430d5c84494fc869b0d3491842d9898619340bb42af8eaa0d5c48f8778850f1b3c54d423387360b62002c747000901b6119828700d90a0e14182ae825b158c096449d8db61b6436f80230bf105762ab815c8813) (ReplayFast.packedGroup 6 0x1f440428b970fa200c4699825399860d1c61f423b85ca19f2042c0310f9e014404281a1033608ec2d585b91a6a2e6c5868633234619dc23f8624847700c4042819b034201443e787d10b721ab411d81310a26195c2e2423b80621ab416b80850336068402887cf0b561f44331802d0d8650dc8d1847f0c9603ce1558b8c805b06940d094a906160c3c6d58f691c163e9c13a82e90476094c03e852f047a00b2042c7cf00621f4407985cd0b96066402885ab0b720b5c0428d35198e2e6c586863306b61296690845d104222943fe88fd0562310a042c2d7033e066402886ad094a192c04286c30ce219f410e830f05d2345467f94e104a60dbca2e862f04463202042c2d700a20664252864b0b560d6c1728084887f33146938d1f0b46117498e89cc8557342465c8d010f3a117440e90ed0c161e9ca0b8d02810b1ab416b80850cd619f4187852507ca0aac30d843f1a12340468184c30e6a408a252c6ad05ae16ac2dc8b0b15da171454f805d030e0d6c58180d1094a198429d8b050f4e168c2a689250a224d52252c4c30c9a155c25291a511ee14b498c40f38f9e00c43e880510b720b5c07880f31a6a2e6c5868633234619dc3258d0a81e716ac18681a9061e538416b86ad0cc603cc8d186c304db0b949ae40f38d5a0c2c13682e906de03cc34085a30cfe31b41118cc48cff19fc4e646819a4e510c681467f8272249449780e3217e4a0c8ac8c7e84db0b5c1368f688cc716e458585c50a76468c3d38aff125a134c326876481e72e643318b9281e30b9407840859ba6363c0798d94805b000c016401f9bae007c6cb402d9e56382c7d18f41005a021233ed0211d4203cc71a426d8d3209b2073ce031cda039c7634677a346136c68581171a4103c670180f11cd919c68188e3f01e63aa2335ce2d201e03cc74c452589fe1492334c5b50fd5198e1118b6a8cc32c0424c8afe8c93126465c4641960615f616c8ac68a271b0c28983170af9110e03f8ba486930e7c0a0814c86071d548ed41af8e520bec187834882c30c341818348829b1ab416a8913035e15d4a764041964a059c56f8357044500c602087d10f9e00c40a685cd0b9605840cc81cb034201442d585b90d5a103422184af06b614e4552863f8986176455385a300920bca2ecd403282612641e6872b21062a842a287a68a73061ca33839b29462b32257c6c3043a2a8ca3385c28887014420686ad05be16ac2dc8a9d0bb20d6c57984c301a2061457a85a325c60ab20c2d403282612641e6872b15de35143d3416185be192c0cf819903960684356816106c65024434886b10ba43b43d3872b0e6a53840c2879d0c6a27342ba83d916bd06163568363281221ac87687a70e6a21b444a886902d6038c0e585ab0cb62e0c2218b530272059c1ad864919c1058616f864b02c218d45d28185218a08965df85a300a60bca0c2c6c3043a2eba0b0c6ad05be192c2d58b8919a6061467785a302c20d6c67384c301a20ab43678c3082c31b0c0b0418589fe53ec24c8e4302c3087466e414d806201043e887cf030a001e003818d23f20b7c02885ab0d5a05840a68225234611fc098934f249a12bc39a821712562254a7e8640895f4d3c5718b1306ae35b2112c79d031a47e42d580b90a72168c2a68735042e24bc495889f112a142ca7e8adf095e0894a0c8ae08a732b8c0b38357072e5164a4540b9831a02e20a6c18d23f2250449f8ad9095a088c0a68af482c31ab40c691f905be01442d58afb15d20e5c0b08b25234611fc0988b2f249a2cdc2d189cd125a23f437c86cf15a905862d280bf02c2523456a400780a216ac35683d70f3a103402d80071546468c8418aa109a650ec47c90ed0c161e9ca0b8aa6800f1e7416f84cd044a001c55294192105103631f8aac87af2bec02d8a9c830b00c40c2818d00821f443e791f90d5a10348d183d70a72196c3ce866106c65024434886b10ba43b44e6860b0aea0f6462246619a9232542d1865d872e0bca206c2df0d8611ea0c2c03100821f443e7818507ae468c16f840d0c6a14e423ccba5173e25f4212440d8d5a468c16f865b00fe382c860867b242e3824706864d171233bc325807f0ab212c426d84791c0a1034673850924e1196e6668cd313ee10921ebc1330a261ab432b41858b561b0c3568e0b00fe195c1eb8185096213342e8856519910f5e16f879d0c6a0f5c1b1940910d643b4978860b02cd0f5e5d2941907ad06160c2805b12e610945c1418599a62e2466e941919ce061411280d1250a224a32bc13328260c3ca54403180821f443e780510b5616e40188af905a611d42e681a10396066402c8aab06b61ddca23447580a22d044ac895d0abe06348fc804506ae1d5418e8b35029b157409984750f6a0532018c0410fa21f3c2dc80310b9a172c0d081cb03321864169846b0ca6195631a8993179210945de465399f228442128cec88d716ac27f941329f60f9418a8487016e11aa30cc2d308e618d45e48bad0c0f0d8ca45918b206511ce67c8cdb00ba2e1a018c0410fa21f3c239818d23f2011409d83550062468c098903310da45048ac8d531a8e294c21241318b5604cca0188af0d8d00c60c691f9008a0d543618131070612c430380b100610e0e819886b110a43b48c88d6702ce297c21241318b5604cca098383026206a4187949b0006)) (q (ReplayFast.packedGroup 6 0xb403981790a56117a02cc059029201443e7840d0fa200c43e78051029218e400381a10b5617340cc835b05be00b403981c50a722bcc26180d1023e1ab43fb87f9030a4a14876860b15e907163e880310f9e01440a48639000e06842d585cd03320d6c54e8aa50d5a18fa02cc03105be052402887cf0fa216ac016807300b2468c15881c50d5a0c4c11281390c6a51140a64313829201443e787d10b5600b42ae81330a26006c3dc876703ce3e3a112c2251711071602d8363281221b444a91bd2282071432191f1282e11e2158c2df07060b7c1b18179053650245d3855d096621b202cc03105be052402887cf0fa216ac01680730b9a172c0d08199033e0d6c02c82b10d5a0f0448981e70ece006c1f1863519de339c2d1831287c7014c48943c18d5a0b7c435886f21da1ff43d3872b28260f0431a811f19cd0f065c4864f177d0ac616f85ab06c605e4a04886910da21bc0b5889522821ff447e86430a5a47c43bd872b28262ecc1588b5e80b30b7c02c838399fa18d45e6405985be0d8c0bc9409177221a4437816b0ffa23f4280401b9246431400d809680631f440a480510f9e16e4018805908e618641698635179500c61c187d10f9e01440a4855f05a6468c0a487cf0fa2014401680630a52195412b82e500610e0e0cc81a10b9a1f440a480510b560d6c1c18af9165a2aac1c6c18707360344169940e870706640d085cb0b9a1f440a480510f9e11ac0e1c2d300c619541f141498706072c01685ab00a2003416a87d123461b0c05c85650ba212c4a0c838d039645fc0c680510f9e070c0a48b4516722cc45758b270b4211241ab92c3113a50420a4c051039606348bf81c30f9e00b40398913029221ac4368885228213f423441c3872a070c06383ed072e327465283c119550fb66748cdf19e20f0622485a107d90e0e3e881cb22fe01142d5802d00a200342b285d10962468c3e780b907820f8c23a835507050f8e3298af8878301441f18d88860f0c1c492438d8d5a4f02189c0d10986047c3fb87f9250a44ea152c6ad0d6a2eb2136c315278a1e4a11dcbcd1aae35ac6bb85ed1b01088e0d0819906b5019e2d182f280c72f2c31a8cfa80c31874435403f97822e9c5d88bb90a9a02fc043401b80c6019c83f400d831a003400d803e801b063401f8015001a006403085f8839b156c1b18217063a24bc29692e082bf0d8c819919709f904c6172846e823f130c86c41078d5e3aba077c7a70c9a134c2a240eb86fe039e1e08305020d01a649184ff0136025c93d806301dd00c604d84ff0aba123c09a809700c617bc93d831506265382016c02d00621f4469980690396047a016c0690342173401887d1005a1b0c28e80e6805b1f3c03485cd005a00c43e880ea81e71e7427c85a30e6a182c82f9307125d03ae0d081990b560d6c0e581cd05ae04c4325815f0d5a03ac24c80f282bf0b5c66384a5173503ae0e681a1039606642d5835b02620b5c0cf86ad01d6485c11d879d04462e445c98b99098638cc0af86448447067c16b92170476088c21f423b8a5e32f4261864502be3c5a111c6ad05ae1e741a38223098630e2111c64502be38cc61d40eb890e03ac22384c31722347c65e8d1909f2168c39a905e8263116c2d58b0b15da2c3454f8b030d5a130c09884992826500c330872b079a0696326822282632c2c29d8b050f4e13e42a685a329d103ae724815f1e29039e16b823a80d300c401683510262039c03487d101d6344c58480bf06a2147436194a9034a39d20c8c187071904c601880690fa216e40758d13172e01743e78d3081e318cc69a40eb8fa200c403486c30a3a09b2034c7cf00d102162d1850280d31f44042917f0ece03c427f855d0262435c0cd819100d20b9407540f18fa202148bf803101e234cc08fc253172d03c63e88051023e468c042917f006200b40db80f1218219ec90b82e505ae3db43b98f6681e300c43e891a3023e02148bf80f10d5a09b2078cd0b17360b5c326864b022a136c69040858fa200c408f802d01e20ec40424223961a2bfca1d938d11f503c63e88031005a047c02880f1234616ac0c680b908fe4d3c111835d191a31fc64186ad05ae193403f888a84474d3c5868aff15da14ec56d8b050f3a19343aa82a4810b014407891a30446144c23b835d010a1ab46464477961a2bb456d8a9f0d5a0e947c7422380a203c40db822306ba485c6468c8518fe1cd499b40f181e22c22111c1b706ba323463f86ad0a7906de58682d70d5a198a08fc0310fa234c416b91a31a12134c0288d35198a2c2c356879d0c96021426d8d271a3e168c3d5892d11fa11f43d740f186ba0112073c569250d02162898656805b1f3c01887d1010a072c8bf802d1a6634c4022875501ce02e469240e78b461cd43bd891521da442c66140b9831a072c05c402d810a06340e580b900620b5c02880e7161a02140e5917f191a04ec3e78d350eaa06342d587d11a5203c4361851d005903c68d1847f1a1619a469040e7810a06340e580e7017304c405c40e780620b5c3568085039645fc0c680510f9e16ac3e8822301e21b0c016c02d03520c3418980e7016206da078c0310f9e014404281cb22fe1ab411182d70b561f44078802d031a072c2d5943708ee18342e887b5023d088e5858b0504462b6a078c18d03520c3407840858062) (q (ReplayFast.packedGroup 6 0x1fc21f80690c9a3464a1d921d11f503765cc8e1f1721010e2d4800720ca136c22785d5123239340d0848300861382042c00720ca2e34685808b0d5a0aaa028c00701ba0054028807f0dce0b940784051800e3b142b3855d02e600c48328d091a06027463f8cb906ba1d5418e8d0a80630144018801501e61d6c00384ab09b60b7c04281390c6a055408a8351004633a450092f7072a0532042c0070956136c00384ab0962146408b816f0c8e05fc5c08bb30d5a50ec3ce808482ff01fc2ac82df0b2905be3ad8567000e0a9c1878794822f2ee40568b6681e7014400a8031000e12ac26d84b105be419407981390c6a0b7c28c8cd5199a332c356814d0b4603441ca82ad0d921082079c0070956136c0119065174e25fc28c8b7d173e168c1798395072e4bdc1b98b6c80a303cc01880510029045603f855923725022028c05100fe0b7c37385a9000e419404582b10782244c0f38767036e014a028c07f0ab20d8c02840f3806203cc00a4021800e24649bd855d0332067c010847127d103ce16f86e70b52001c83281150c6a06d40cd80f319a5045637385a9000e41945d28ba702de03ce1b184ff26f6123c12b86ad03320f9481b4031802a001c0e582df0dce322200ac00720ca03cc00a80311a0e2e5c0458d1d022e01a408a83511a62191c2b3924a806300540798031000e12ac26d906502fd06fe08b9111022905fe3ad800702fe06fc169863502aa33920dfcbb505a6090c5b1417f974633441698634815304e41cf80a88063005407985a9000e070c27f937b091e095ca0981a103320f9418a803106c63aac81b82891fa103a66bb817f19d1005600391490a6a4cc40d084e9024a03cc83280071232496407481bf038a01fc08f8015197a0d1c61c401581a212f47268eeb002a4e920e2ccb91a1634246808d030f3a117498e860a837f2e4403a8b8d097a410403f8eb51c9a52ac18a801504e63f5413e900281d3246492c80e9036a0b4c0dbc07f0c6a05e4673815581a212f462c8154836b066c0d2c2d30c6a196a0cdcd5729a23352074c91902de01fc0c2819b097a3ad4726809b002a4e9477580e904a240d41b1849283372edc5c081cd1765061648c816f00fe2f345dc8b8b06c60b4c25e85db206a39341628b7882df11e45d341558fee0b9a08fcd351a4201a45cd40f3800e41940e580dd02e613a4762855d0ace14dc0c681bf000e02c47078f5b00fe07546838d531aaa10946a340f185ae38da077c00704ae432a056c2cb0d9e02b205cc3bb10d221bc0b588fd09221bec2b886470881022e003937d0a6641f426d89190b521754227906528c206843bf406987ea12f42da855b0272034408b811511461dc40da405189a65024120864d052e21b2016c119046e076c1a64007811601a400385ab005a16e43e887cf00a22c2458685c51602072c006941916060f6c563408b88b601a400387d10f9e01445858b0901721574a09940309321984045872b079a0f540d240b9800e01a40288b0d0fa22c243568aed0f9e2c2c05c81ab0b562c140db854d0b9a068407940b980d2001c016805101ba2a7a034c0690fa203c400385ab005a01cc2dc86c30a3a03bc27f855d0a3204cca0994031246501421e872b085a02e43d386c7125e24ac3ff819b02de0b5c0c2811f1a2a288c686901702aa32020cdc007172e06145c740ef8f9e03ba0a4c5a30c2d03be07887d1000e01a401685b901de05242dc80070fa201a401680f101de05bc28e86c302b216ac68a843f030a02fca0c92371ce9052602e814599760d1c61b40ef80e605140778d24828b1474361807305ae05145c78075099a02fc9ad87f901fd05160e5847a81df34c45cb92fb039645fc02240698f9e01a2045c14921ad01a600387d101e205642d5802d00e6022c077855d0266504ca0194fb1246095c24c801b0e560c5492e938724ae01a429f87b70ece115415c819b1a6233140a28d1e833748ec6418253028a31b2077c08b01e2001c30a808b01de03c43e88007033632fc1a38c3a8337168c39a8091125e24ac447889504a6102465c8347186903be00387d101e216ac0168073234613940d081490ab603bc6928d19197e0b5c0a240ef8b461cd4048892f0ffe227c28583cd090a1a940798cc3197a0b5c08f4091a2161e9c3568cc28117001c016815901ba1f440788b9717321ab404594132806126439583cd01de2e32045cb990ab625ec4bc807517261e9c2d1892f1256223c44f88950a16102482c92df079a2e345b58b4b09ca048c04580911f1503c63e780f0830b17340d0821c81e3001c0c287d102b216ac01685b901e2072c00694191a4234cc68b851d03f6310a0c2c02d02b203740038b9b000e1f4469985ab005a01cc66382d7028a348426d844f029211fca0a819b03fe1b8401b414989b616ac111414588ba37bc08f40dd8b56072c8d1800c80b350c49d580dc80632f2467c81450c69001e2dc87cf00a2052402c8185038a00c43e880070d8617340d084af043a2bc20e2c215168906160c2805900620b7c0a487cf005a01cc0e282250c6a337426680bf01fe1fe44428a04844b0b7c5c48baf099a4bc405f892f0ffe03fa0e2c2df06c605e4a04886b10da43b444a91410c8614b48f8877b0e56504c0b392f11705061601881490f9e108c3e880590d8600c416f814900a2) (ReplayFast.packedGroup 6 0x49649d080150b9e14d4052812b0086007459c80691b01007622484c90b420f3c00e846518b2224a021cd21166201fc074401d8d4a010c38f87c90e3a007449481b91dc5010e07081b92702010a095c0a50b56001c8af812596a6355a052c5ab000e072c8af925927422abc0c28b9a811f02fc24d404186e2052c095808f02f5006e00a8007003601042d590f3070a4e84052815519fd029602d8d3d02e62c92020c0070b56174c29b90f3070a4e8400a937b02ce02940208cff160232ec5c78d1500fe0bd400680b50e6a320461b835d04ca388c1878e28808316ac2e9853721e60e149d0937b024a059c0208983175e1094551404185ea003405a8e0f00fe000c0204125870a4e845ce8b0f1a7a03161b18028814b345c5d88cdf164e34fc17a82d30bb6327200dc125002a001c0a793a102aa12ac2588015018a05140778015018a05240b785670036253c4a68af1026a0e6c1798b22803703bc00a814902ce152c27c816f0c8e1d6c2b385b7000e04e403f81bf0036061c3ce839b223e207440f885f110646f48a0838f07260f1420e9147034e01ec34780a507ee043c226401b82de159c00a800713fe27f409a82d3052a336c356801a818b05bc2b380151a2e299c5328cdf164e04d40c3839b1ad2031462a4155a74205540a293a102aa16e40b98af1068e170a0b9c13900fe0b4c0bc845919b905566b58d1719be4c4c593414f824a102c00a80072742072c0cf81a115462ec45c78985130e160c5bf82d30bb62dbc0a78baf0ace05bc1b98135258a10ec1728295062a036a0a7c015000e0d8c0e6816704ae10f472041358a2a23a418782ff1c8d049600a813501de059c0b78125000e4e842558567029e28945118cff16021c0433c8437052a14745f782a905d201f471a414f829e12c42b38155161e19cc33c82d30a3e0a54174944a82ab04e40aa8623199105563398679052a0b4c1748635205a1ab466d414f9a2e34fc66f8b270cf20a8c6024135824a0054003814f02ce169c17b8257274206640d085a7026a05545808b0f15e20fec9648539164505560a28139123212c42d3855d0c463374664836307f63aac7e88407051251220a7c507024a005400393a1026a05240a78b2516022bc439a82d31571053e9d085ab026a141c0a792c90272141c0a481ab02aa1e743118d15083653cc98e845c82ab337465d89fb0849053e0d28cfe826b35ac68b8cdf29a22c9a092c015000e04940b780ef03962e3c5ce8985130e19cc3368bb116fe2eb40508149072a0bca092c015000e04940b3855d0b4e095c0e58baf171e2e749d0819907f62a8c5d8840706c60a9481b4125802a001c0e58baf171e260c9d08aa3084a2ec208bc2d70dce02fc2378d950d2e080a079cdef00c103c60688e170fee02a605f844a80ab35546bf807f0152015402240dd997234040c88b8c8117001c2d5915f1a16156403f808a80ab1d7c1b987950f22191c395805481731b0c05c409d817e0b4c04e87131d4d02e628e9366813b02fc28b4063817e0b4c75c86af00c5025e2d581cb031a00340268e04811734a41e780070b56457c00a80871a424ccc27181a10379021603f83cf1bce487c758406180fe523a014c2d31d8a00a429b87fd1a8621bc717402982e63b140e584b10a6e10bc06380b100510086030903280370b948164015800e4e840108015000e006c25584db1606419457f81250ace3b1454f80d116122bb456381e5249e4ba200dc0150042006c042808b1606001c8328aff0afa2c2a042c00720ca00540108aff1616006c0b984db0c81006e0108015000e2c24274817301162c0c54f906500362bfa010c085002a008400385670956136c76284b105be1b9c31b80970a721d6c0118af3127e316443483bf07760d441ca92f6812f1d6c00385670956136c76284b105be41945508aa5153a0fd40248287017102160108015010a10340039065002a0084042808b012e4934373864d0c6e027406e853915e5037616c842b1589027604286e7153a027455386ad0bb1027610b892d11fa50ea04bcaa10a722bba042c00720ca05cc76281cb031a027425884db0a6e151c2ae81c1085e01441ca80c705be02145708b2f1662137c594408585be02145a28b3715aa168c36786ad0559021632682d9158a2b5c5678ac30eaa103a028cb1b16322b7457785d71625010e72d82811dad00c62f985f0804300540039065004212ac2b381250eb612c426d8ec512ba256458b8b2d1556034462c88690fee4c2455f8af9030e0e6c0ca83b90f421e8c1a89350804300540038021011600c40218b2d071a2be2021c0070042022c8328031008613a400d8af328ce2b32021caef28ce2b22018c00720ca2abc5568aa115562a942749331097a24640d08eb5154e1cd48208315029e3f5413e88d9200500860b98ec5013a13a42ae804516862d0457c85d71669006e25e80d1000e4c4200ac007003612ac26d80510062005483280430eb601fc2ac8567000e14640b7864705ae02140df8d191a4232f42d1802122d62732042cb910b2a2e6a021c007095612c45c68d0b1a021d6c62c88f70043001c25584b102de191ca1d401b802a00c4028808500fe134c021811f0ab21b9c2d4800720ca0b5c35680dd01e213fc9bd855d091e04d4099802103320f943d18e5100364e1c04b40f189a6))))) (q (q (q (ReplayFast.packedGroup 6 0x450c61a40c5875e462412a409d8d4a16c43a28c3b1a32099415f84c101a637b468184e7200602c4775405180a2029465d40518f3a167ca78803f21be233c35a872b0e6a46f48a08b0102ce16bc099909100a233fa011c59f000e1f5404e85b1018a2bb4661904b119a233c8768022818b1e74172859f007e437c356872b0e6a30fc6928265057e307400e8ffa813b1b0c28e859f1f5200fc0d0879d1d7202fc65d408f80ea167c00381cf29e2232c46688cf11ae038c8768801011e02740078aed18462dec15f80cf091a37b465e930d1971003e2d894f1119a43b4465885d0b3e1e74885803f0e561a9400180b7270209bc13893d30152122400785e111dd023e00381cf0faa0b947b785e5011e16c405c802315d902e64e68182811f1b0c28e808e814b53c446688850b3e0292011c091198614bc01186488153098c27f8133183a09d4a1981a90a6a06043e58395071d02762cf8007039e53c44668885013a32ec052c6b5017e132c958803e813b53c446690ed1196038c2cf879d2916442c01f860b16022e3c39586a50006059c9e384ff0b5e04cc60e82f7072a09d4a19853502da07d2047c1cf1f5101d603a8007198230f413282bf011634440438b070ab6023c643858b0eaa04ec1d1831d1a4604cc24c8d0500fe456491d880f0e56217489990b50a6615ec89b91691a35023e2d8818d000e30f415f8cc10f3a28cc517917f075e054c1a6819f0342446c0588001011e113c26e8d3b0dba1d1404bc7a10455023e063806b000e28cc5178d1b01be02cc2cc808f1a4600a424c90fb1a0a07f44798bf4811f156c00387350b46182c49787ff113e0b9c2858d05079a139c241408b8d6a522c05f8386810f2c1c042c043172901d60038cc10faa34ac35682d705ca30f4a53826511b23fea034d47701be048403585e305c23f62031c72b09ae01d2030c54d0e6a243c285405da8364d2200ac3a5030e033c00a90b480ab099415d8fcb1fde08347ec405180fe13440ae404f874e42d2026d3490b3e41c49ac4043830e0cfca48403fa3fe53c2014c5ad1f09008e269807f112a46f48a0815d0811007613786a11bd5006e01d8c32802b475c99140078036007401186b5002a1b0c0038fa9017e008c35a80150d86001c93c40238b56001c9d0801500464dec1c290f3005234cc28e8b0d1a52342c69a80bf00fe092440b83ee805316ac01190f3000e0e149bd93a1002a02fc16980291b022d146ab807f079e025c01f4029800e008c1c2937b002a4e8414d93a1018a119a011c015000e068405c8023034206640e580150d8616ac00393a1017e0b4c014803f0ace1d6c0b780ef095605f4021804d009e2ce428f833c809f0b4c05f807f00aa11bc35793bf1bc901365e58585020d010e0988d54807f2f3467e8b451aae03cc88f402985a602fc00a80070aca4b242e784b100521d6c0b784370cf20ba408b8ddf088a2d0a014cbcd19fa122c6bb40238342072c00a86c3000e4e842dc80630429007600385ab003600742e9854721e64dec8af92592742005401185a5005200fc6938d1f1a122c2c1e7807f017e223201fc6b5000e007415084b10b5643cc9bd915f24b24e842dc80bf007e021c02e804f259e2e4a01fc0070b5600742e98547054212c49bd915f24b24e8400a818d001a00fc0d4810d0086379c03f8b0309362c12021cd011a06112439a9208805316ac879915f24b24e8401481ab00b60182014c6b50b4a16ac8af9259008616ac2e9854721e64dec9d080bf00520de45d28aad176e110c4464029817e0a8425885ab21e64dec9d082f5031a003401f81a9021a00a48748b3704322cba014d3a1163232541aa802880870a8425885ab21e64dec8af92592742027491b803f008653042c68aa70e6a01a2021c479154100fe2d585d30a6e18c2011c0070036007415084b126f64e840118b0d017e022a011c007003600742d590f326f6457c92c93a1002a008c01f913d0152355a011c0070b5600742e9853721e64dec8af92592742005417a818d085e02d402680c704d2008c5a28d5700fe099a011d3a1017e031459c805115fa2b5c1e7838a803b49640118007034200742b3816f095604d41a0871903b2077406d401d808600740cf81cb24b2008c00385ab22be4e8400a808512321574a0994fb280652dc258872b079a00440818395014a2d4c030c061011d029635a85a51f8e224c44c8e17125a4ca465e4085808600740d081cb000e16ac8af9259274200545a9808f017e018469380851615018605f82d300c22bec2938b2e80c301843fb80e302d6447c9688ce6811f188468440878b4a32e457f879d01b9010e00e800700862464a09940309621cac1e680698d6a3f1c44c892d0f4d010e00393a10b56457c0e5801d0086068492c8069011e2ab45db8bbf017e110c2ac8086811f02745c9808f172101a600393a10b56457c0e5801d0086068405f84c91d69010e5c68b7d1542181c5d2401d8342067c0e592590046001c2d5915f2742005400e89190aba095ca7d863b296e12c40088103072a01a4092804301e20292034caaf17362e9c5e68363017e378200ec1cb000e16ac8af92592742005400e84b1007e04940218069014902a611d807f1689029608f8b0c80d34b4406891a7015100fe5578ba7179a01fc01f401d8342072c00385ab22be) (ReplayFast.packedGroup 6 0xe540638029007e001c0158c7719d60b4c2a684de807f16bc097402b8056001c62e8ca714e629dc15e826506ae022ca08816710d2210442e80bb071207b4175829d180d00ae3ce80070a9a1cd42d194f3124a24ac498885d112a21cca7e89e318362784169941104ca546c1c4808b05d60a7464d4029828e10bc058800719821e740038c3d04ca28cc517814720a60e540c68127085e0afc0458d110b6204bc0d48d230182030c2d194f300d2249406b885d096a064a00ac01d001a001c00a805b170a2d8413282bd131e2644093808b036200fc10b8029005500fe0038b850732263c4c88925126221744398389094e0bac14e8b50802b001c5ca8c3d1982061c1d3879d216a005442e8c87124a46143058d228053158c8b08521025a0c3c182829d2571007600681c9001a001c0d081a3004200a45c28c2d29aa44ac00e8d9a8053001c010802910d221ac07190ed2916085c0d8802b22c21cac182910b0f4e15d435286ad09d6318401f8b61209e306a01fc12d0ac613fc3b3812302960dc412f9509025201648c7834b08a60f8410f402b98ba519c5dd4029969e1a2c5b04021972a30f41a38cc0803b21ac2ba858121da1ea4305872b22c233aa006c01d00a20034014917f004212b42f594f080431e7400e8051001a00a4003800f00421f5403040298b3e067c0d081a329e2233446b90ed10e600a4819835106c60d8455980a515e212b44a0818d0ece048c1d78153069a46240e380b100d64984182830101ee00ac57a8c1d06ca0f9c20c908d004900ae39a94f30f4e1e64356806d2186496c3838af8805353c446b8873119a43b40d181a1033e167c3ce93492916085c8858b4f1e1e00fc39586a500522dd45614029802606343b383af02a646240e380b100560d8c5658acf15a600a460e836501660952015c3bf0572024c18580948043167c001803e801b014400e8007004245fc91f800d15ee30b463b855b057a13bc09d84a1076e1cac39a886d19d64504099909122b2333a006c79d000e45fc91f818d001a2b444ab895515ca0b1c1cc82650eaa5044045831d10d22c84599885d02d61264099900907b20e2458a80c3018215fc17585f9240e064c06380d702ca2caa006c79d000e45fc91f818d2066023c43584ff0b5e04cc80490ed0156000c3d387ab0e5615d4848833b09d600342ef8c46804301440c6801d000e067c0d081a300562bdc6168a0906c60b1c2129033015233ac436886f0dce22548a087fd03e631dc1d78153069a071c063809d19b200843cc940724b502761b180070932333c8ac91b705ce47c45f38ce30e5607f4068402b8346068400e80070f3a00ac56882c7073213ac5a786270aea15fc434886b16420bcca62816b21da2cec39a87ab16661a9424c8745162a12a4595402b834601440d0819f031a00741b180a9206621a4435886d10de2104876889522821ff4a4582170172023c0038363206621ac876948b10da45048de889510d22174428855b0f3a0b4c062839904ca13ac1c48575031606240eb910b0f561cac39687330d4a1aa484880dd0e8a02743aa80d90286057c12283030056293c16440dd9936091469c40c5800e314460d849909de0914623408f800e0d8c819886b21da085c43488510ab6329c0478a7114ea13bc3aa80d90286057c275802b031606249b540b9831a001c1d78153069a071c0f580c70176068c0cf800705a6031424c80b906c6311c8ac91b705ce47c45ea8c570e560dbc07b80d19a7610641b240c598a213b41cc82b28177317416380b987321842054c0070faa0b94a7f8dd920260c2c109822e813b0d8c6508c9122b201fc25e85dc811f001c1b1903310d643b410b886d112a21a4428855b194e0e5c3aa813b02be036427d832b060601e417688c926c6046a03bd349169e2d8a03ac4eb0aea0bca028c01d000e073c04794f100ee235c4398075001e2dd41eb400f801e0142047c05b000e26345c28b61155210943ce84eb169e2eec0c0857510d616bc09990ed0352146c3d54077a9e2235c43988cd21da0b549a483bf06c60f5a03acb750abd01869c080b50a861802028d4f1119a43b4465885d0b3e1e74a45910b007e182c0b3872b000616bc9c080a8804702e45cb401d80ea023c0118051003a2bb461182bf29e2235c4008061197e126465c91431bda31b406391e880c353c446690ed0cbe167c985860b18da1e648bf90c324b606843828060803b01443ce859f007e1a942d8800f03421d14a7888d71002233c8a091bd119605ac42e90df0e5a1cd439586a90d62116c2a9801d128e250c5818ac70a7613040698265057e19841b280fb01fa4e7c1fa8fbd079a02f405d80770afe15e420b862907221db4881810522d1007635285b103421d140b5819f0e5606342a98007013a031424c8029183a0d9429a801d079a02cc0688265057e0374383871b0b121f2c0dd80ed09fa320c3328c7e81bb036c6dc8f09061602541ae815b0ede320c8b48c7e816714dc29a874523360ebc1a69189038e01ac06f80b3211a121c87d871b03fa0962062c745233630ec5148d1904ca0afc26080d31bda340c2738487090a16242238451016e0f7c24a91671dae1b242f387ca813b16c4352919b013a12640148c1d0a6a14dc00e80c501a2099415f8e971ff60a241708fbf0616091c24040d1982e)) (q (ReplayFast.packedGroup 6 0xfe425b400d857e02fc192800d01a6348200ec0070faa0b946ec8f6f1ff6068c10940018016310c15f8cc704ca001c6978015031a2924522917f075e054c1a681a10346446c05880c70002513c68b802d003a44dc8c38745080a025a00ec0c700d629245228d2101be1304229926b0b32235c3d0880101fa37b403e8d0b17f6139c0fe822b0b1100362ce84cb003a4d14063800c803b167470940158016001c6978b9b0192331c2a98015161a0074646876702960dc46218265074e0afc067881525cd00760038d2f198e061c1d2928304f250948fa80e31a66348469488cb007e23fc2a091371a2d00560038d2f198e061c621826529220e9c95f400f86e22052006c3a11a15002e003800d0016003c00a801d028e46d401f8395006e33d4677859f06d900de3ce800f003a46d41ca800b028e02d400a800d05a600dc2cf800300ad00de0a380b5000e1704631802b847a3d1c70e8f5a803b003c005917f002a0034003801d19ea2bec63d855506aa4dd446b8873069e0ee200ec00f001645fc0c68015001a001c169834f003a167c82b94c50aaa154408e872b29762c6200ec34f05a61e740038caf167a318c2ed8627077600246a78d6310d621b42ba85b1093243b48a0811d0f564cf4001810d04090056006800f001633140038d2d002a051c113803f018e02c4693854918e634c462082bf198a099411e838105c21c4ca1e8f5109a2342200ac00d198a1e74007800b031a001c696859f161615542df88cd21da522c3d58d15000616c405b86a1036602d2007c02b001e003400a812700b60054093802b001e167c005800d003a0b4c8a5823300a6151c82b401d8b3e079c48482d300c61b4ca628baf0a8e152439585b122622efa00ac02b001e167c005800d002a0f5c5c48555288a1b4a00ac02b001e167c0068909155a155402986d2801f00346628b99030e00ac2cf800b002a322c007914b1882151c1d38277216900563ce9283074a088440e826304b9002e00e859f001600540d181a1033e072400682d300a200dc50b8a1915f601642aa88d70da621cc400839520660d441aa835f18f62fa40a9926101ee446c17d80c7005a08ac6f68cd309ce0ef201bc05100160b4c00e859f002a068c0d0819f033207240068007006e0d3c36994c50a8e490c08e40378ece0ebc0a9834d22364624035802d006e113c69d84dd0e8a1e8421986dd045500de063879d0b3e037c2298037119a235c876887310021eac5a786a515aa121c6f684e7189500de9ba93050aaa2cba016c0070faa0d0c01686e1093e128c01b91e080a3002c00e80630b3e00540e4800d19ba2c942aa83670da500760058015034606840e4800d000e2cf467a8a85150e1e74169801d1ac60144657839706aa04ec1228d9b1a9e21a4435886d093243b48a0811d1af64cf40b484f90b46300c3988739021e0bcc3d58d830d4a1aa4273930d090e41346b8844710ce062c7fc875905f901460038cf5075e054c1a6911b03d6031c2e08c6307322d3c18882b2803b001c67a85c10115002e00a81a30342072400680071a5a28f451f8cc51616167c3ce85550b7e31cc46588cd11ae34c4420885d21da2004a4587ab1a2a1a9435886a90e8a347c260801d1916310413283a3057e034c1c7838919660acc15b818b03120bbc05e81ef03a6002a00ec6a50e8a001c69683af02a60d3488d806b1882031c06f82bf1bda114c9198d08802b00340cf8015003a00ac028805b9712018c02d8cdc80c72b9c47f405b80b2235c43994451b35016682a92650c3d0146015859f001a01440f3890905a61b4ca6285490e5645845df4051805600343b3814b05a608cc028892f224641549329305177e118c5d24051846600342cf910b0e5645845df854900a6415a015c00d000e12fa00ec1a30342001c6968b99198a167c00e8d2722c21cac8858925125e038c891928324ca322ca848d08803b1e742cf854920aa31cc4668d3121da522c3d58d150d4a1d1409f4015800e073a007cb99198a2c2c0218c40801b003c02c800d028e414c1ca80150aa6167c3698147085e02c48bf818d024e00fc2a9801d187632fc1328c73057e022c69281670b6206a40158121283a131ca3b402b990a30ec5f993b700530b84084401d828e10bc093818d22fe3e3439a859f0c16442c04887a70f3231b435a8755197616c40d48d3b197a51dc260817506a24d92007c059001e016c00a800d003a154c2cf802929e1007602c800f002a00348c2805b0b3e53c446688d721da21cc00e805117050076a7888cd21da016c39a802b0a361e9a007c059002a167c006800700c653c446588cd03a20ec407190ed1f2600743ea800f2209018e006812700b20dc40ba8073229615b48c280150b3e53c446688d721da200400e80610f3a003c9a494f31a4901866118cb9057e033c4eb4059801a072400a94f111ae21cc46690ed0aa6167c00681a1019200740148371005601445c18d9b092e4582028d10b169e1cac8b08b5e80571d9ca7888d710e623348768735235e300c30587a728f20f346cd8b7f0f321a943568485072a35bc4908b868053235c43988cf112a2334876802b00a24584395910b005101465b88f0f170500ae4678895119a43b439a8c03005353f45b4401d96f6522c8858063171d0056006801d002a051c829842f22fe) (q (ReplayFast.packedGroup 6 0x2e6c694905521a2232a011c5550b3e4dd446588cd01c643b49a48022807b43b44f340378e9215842094027801600cc00e836f0636082400081ab075e054c930830506020fa4209878f245614c42a3818d22fe446c172803d07a2068c058826124f60a7c03680db05f24b5401383690d860f9442b8859230e17ec43288290f321ecc1d583ad03c6109c1328fbb1f6e34cc3788fb08067000400380331a5a34bc33a8d2b006e2e5428c8cc11a46061c2d18f87187900de0038033000234b433a8d2b0cf23414517866f0cce28cc87d8647003a1d9c1d7815324b606bc61e86e31a3612ec0bb40338066002c33a86790c8e146401d8037007f2c3454f8b09158e167c828403b998e330c6118cb90b3e1ab44504037806e34cc5cd8d0b18864bcc6944037809a2e5c0218c3e806700741b78767075e054c930823f02c20d1418282fb0066430c3d1800b06ee0fac34d83c7145611b411a4033803a0dbc93082fb069a08e41d7834502a603dc11f87670002001c01986790cde19d43c3833921f61a6c92d86930dc21a7c86d81130b2247e40d084f302c500ce520822d0fa900b60189294805716c4230401d803a00040038d2d1a5e2c1c643837d027614646608d2309f2153c2d1802b0e561d0c3a3910b124a24bc496889f107e143c2858111021e21744208007145a28c45178209187a0e8c13290b5071215dc0c582ef005a34ac33a87cd093a084413d80371a0900b635682c1051a183c0f188270fae07bc27a82b48057001c69780011a5a146469185a3198248ac69589cd125a20fc497889f124a2174356875b06fa39146828b070a9e28b45188209187a0e8c1608265049e0e24147828d0316062417581e100660c64086850f0e72078c413805f0fad007600e8cc7003a2bb400e800b06fa146465f802b0e561d0c3a3802d13e2167c33a87cd093a4e7410892490f3232e43d48439125e32ec8919137272632f2016c5550b3e42e4048402b98da04ec28c8cbf13de27cc2cf875b06fa39149158cb91986133c35685bb119a233c46b88d121da450440088fd01221eac39c87310f36308c16093df0dfa18a40d3807f04fe01ec08780cb019a440a00ec00b003a3234586802d062a323401687470e861cac62183a304ca1464694859b09f2155409d8a450eb60df42d985bf1196233442e865f0712142c1e6802b0cea1f3487c849d04f6342c01bcfff200a0c84309402b8aaa1464694859b0b7e235c4008c43191a0df4699802b058219e42b5840305ca1354125947100e617a486080ff04e20a0c7d8402d98860e8c13285191a52166c3ad837d1c8a48ac6858d330b76232c42e83890057342c694859b1a6616ec46b88011196210462182c1099e13e42aa813b0b6602b49a2807f04fe348418f832101fe031c15a88b9017e1b241f9928d1a2d00760058519003a2c14015854921710076005859f0002155400e85550a321d6c1be82091c8a48ac0268d25008a4dd40268c3f074609943ce859f11962334467885d21da46f48a0838922161eac17786050d5204ec27c8d07146a28e42aa85b307a24d140d3807f0642142420f88b90c56488a015c59f2692442c584872b24550076395800fa172442a000c76b0001002e000800b000e361c69a800f003a051c0e491b5016a00fc1ca809f0055007600580011a6a33f43428bcc801f00040058cfd000e361c69a8b450aaa31ac1cc800d969e007436940018002002c006800f0aa600b40a381c9236a00fc05a839500570b4c82b859b19e2317c132802a805b154c169802d18662e2c01d912b0aea415a016c55305a600a45b3802d026e1162014c03b005100b606481870736366c01f912b11a600562cd8c5e801f002c00082d3001a001c5468a9118ca049c67b839904ca003c5e38147031a0724113917f018e32c41ab83b710d2210442e816b05660e240f682eb181e042c14e8c712842035c6b28d5108ae35ca007c00719ee0e647f080cf25ce32c43b3814b001d0036000800b001a0b4c00a8afd06c60efc438912320aa41249328cf119be126466a40158aa6005456b839900532d3c82b801d90d215d42b9885d07b100562a98363077e21a4438885d224641542df85750ae616741ec8c5518be499424c8c4c801b0034000818d0016001c59f8cf715162a3c632855b06c60b4c1cc8265169e0074434886d0dce2104428885d22820e2400a8cb10eaa0d4c0ef82af048a019427e830305da0bbc0a185ff00f207c4488865903ee2384135818b0fad00561d78153069a446c0f58374801b000400582d3001a18e42a98363077e21a443880e3224641542df926b209249942ba8015027254040bc401597822ec424c8ba6801b001c59f8cf729a22f1a000c015031a002c6638a49148e290c52280071a5e000458681270392051c11391b522fe00fc05a80c7072a310c6468d2904ca0afc006802d1a2e16c40d480c30052035c89b81930a660bfc8704029988651dc9af812100d600a45fd402d84ca132c05f93011196233446b884110ba20f440082b3056e0e24145828f01f207b40f882ef0c121a249979262801b1f5438a4001801600540c68cc7000e34bc2a985b3148e290c6218265057e0004646875506ba450c09d83a31a160074373800d1a2e4c3424c8d211a52130406984f90b36415499d90d325ca232c4208157056e) (ReplayFast.packedGroup 6 0x167c3ce83990f562b4c624892f0ffe37b2010c001001614643f08019069a06341d78153038e02c41b9926106020c148bf81a105ca1d6c16f80210046018c00e80db03fa1e64361925b005600e483c4023831a0ebc0a981c7018e002c1b99261060a1f8428c8af500c6083c1f4940c8043167c4e8932a803300640228021061242046d78355220233b2010c02115f233b41aa8fe68043167c1cb8daf20ae152459a40198b3e1d6c16a801900422b6463a8c150aaa1ab482a801d20ae233446b8799072a43b443987cb0f4e0efc16186c90e560d445ec80271c8a133c63740218b3e014c60c801f87320bca00cc59f0032007c2a4905520ae235c1ce8873158a0d541df401f8b3e2bd4615855506d500662cf865c802319d4016400586fe1d6c3e68011062e4862001c7cd06fa1f9c28a872b00090006000800300320b7400540198002000c005856f09b20dfc3ad87e10f9a47ac08094dd2432163c18a806f003203d402b83b1253210844d289b70e06015200cc9f113ea4a62008c75b06fe1f3487c84d90ade051c20a817b253200640088098800b151c0074001800e008c00080211a5d000600180050046000400f8d35198e34cc5cd93891a5215242cd84d50b7a063c465401f800600140a583710ece008c093800b0ade4f949c4878b1d3a0684039826d009a00bc17482a9003e1e4c182834b00e24ed42fa8db31b2a43041388282803f0ba432393990076049c091814b06e21d9ca188041011210dc214802524524f8c361851d003d00ee17494af007609bc036403b807e0f441f8803a805f167c9a6803f07a216f446588cd11ae2174876880100c24d240278c3e800b008c0008007005e008c0058519000a32346638d33173634a40a08187074a1354992400580161464001875b06fe0014011804d0ade01ac356805d00d2415432388cd007a1e4a035ccc31a4a4bb402240698d5a01a4168805d0f8e415202eccbf00ba3212034cbe300a62fca026cb7b172e014c5c9403f8a924eca002c0230002001c002802f9a5a34bc6958c87172a14646608d230b46506c4e64005800a002c3ad80230a3231b46638cc316f632fc26a82d7003a009c2c087990d924b048fa400580460ec4005875b000615bc1bd802303a20b940028793062a096ca3887cb21821a8410d400585ca008c0e8800b0a3200fc001812725161d6c2b7800506f6199c33c8207005e023487d80a120ee1f2c3c180392702086c180826d1c8e02bc35d869b03461a7201fca45146e014c514402f9442275451d897b0aa209e2011c0030fc2002a00ec59b0d5a47fc82a4003803a0004003804d000634b46978b071982008c3e6805f010a30f2011c007000634bc01180871879008e026801d00c5000e0268767003a002c1b980230f9a43e402f8003161a2bb454f8ac7005e2bfa001c00b009a008c00e87cd00be03d401f87470e861d9c1b990f90a32000c5f189f1197e32e45bd849d01065434191859300d24c0425884b90dba32f2034c8d710020182032c59f0669000e026800b004600743e6805f01ea00fc3a38743000629145cd8c43093a061c1329491074e543440e87992541000e3e6805f01ea00fc3a387430ece0dcc87c8519000604e40c38043136e30ec61a910d093a0e54a868323264a164c25884b90dba30e2001c79d0b3e1f3402f80f5007e1d1c3a1872b08761d9c1b990f90a322d2c4bc8b9316ba2e34886851511d2127413282bb072a17c40f58003108623341599301098a031c25c8b8f11ba2e42001c00721da1eb40e78002801f167c007403f8f9a0dcc3b383371da650c2011c00b009a0074031802316f6331c5768be313e227d4661859f26b21ab416888cd11a246c487688fd197202443d5856b0e564f7420983950c8e0cb41984023803a0134031803f0aaa00740268063001614640118b9b188634a4a48859b2421018e0058373075e054c1a6917f24c2446c17481a1060202c406d90c111bd017e1a68119274608da026c007009a3304003804d160e00745fa800b0eb6017c3e680331a0a30f4041809b00ae0b8402c405f803a001c0268bf5160e34bc643800b1a56146469185a30a9e273449790bf00c900de01b8f0680b707b413293b91fb501360058519009a2c142a48aed003a2ad43ad805b0f9a00cc57f8ac700ae026c170808100b1016e5868c731611016615d862c80af1f349c0827a809b002c00e804d0eb61f34019850501360b841678e36809b14640268bfb191a34a4699859b124d014605880e51f5501360288045009a31b2028c0510b3e330c4938be280a304ec2aa805706b214642aa87e900a1015e6398bf680a331cc6924037861a3f72019c67302e1009e9808e1127bd007600e80070066002c01b80271a4634bc2d18c3d00a22e540168d2b20a23302027c187009d014600380271a5e0074019800b006e348c2d18b07146628bc1b783af02a649848868cc1060a0fa461e8d2b1a0a446c06389cd256e43da013c01d0066002c013802d006e014465f8cc715da2dec661859b02724d6435688cb119a234407190ed11fa02443d5872b0b024f7472581ad1972133c1428c2280a30074019800b004e00b401b8051161a2c1458480538a9231ca028c01d0066002c013802d00460142016c36f0ece1f343f390f9066647ac3a1874701ea12740164051806e)))) (q (q (ReplayFast.packedGroup 6 0x2d4402d8b60801f136407a8024800b002c00487cd0eb6000c0008007000a015c007803300262b4455e82e10136171c02c4013804200143e6875b0066001ca8c805705c2026c00982650b923882009c0070026306a007c0010006002c00480210a3248ac395800e8027176c623400f800e003c3ce82d30776531443485750b46161a004c00b0006000400a80070012165c5e140098a32001c00b839b030e00240094017800e2eec2d1801f16c100563ce800b0006000400380150a321f845998b3b0d5a168c3d5893110e6093200ac015001614640018001000e005c6bc8c0d22f6018c2a7835f008a0e5c1db829110d9005e00a800100161464001806305aa001c00783bb0d5a1e74003886910d6217487687ab0aea168c85a8c5c802b002c1be85190eb6000c0008007002a0ebc8bf815324c20b940d0911b060a0c0406380b11c8a005c00c8c60802f1e7400b801987320be200bc00718ba311c35685a300fe1eac95b827e802b002c28c80030002001c0078015008a019c653401580160df428c875b00060004003813b06aa0ee4435886d21da450400a8d790a9e300c0b4872b1c8a17da00ac00100161464001800700ea004e0338c5c801f0e5c1cc8c1a801b1944041823080070004005875b0a32000c00687cd001e005450d8cf117162874009854925322fac57e82cd06be04e400d83b510da450400b8168802b00040058003001a003c28c80150736061c00c802b09b2007494c89af0052029a00ed401026e0072015c18707361f343ad896312ce2ce4009854915820f0c0148aeb06e617f428a910d15ae2c6c299853704ca012c59881f9018e20541e9402987360f2489640198002002c001800d001e005428c911f01c621a44658018804f0e6c166835f18f100963e6875b06fa19d400990f90665007606a8a7e8033415409e8a7d14fe004c60540158002002c001800d001e1f3428c875b000e2f044cc899b0a92004c94c83a916ae0b3400a837308762d9c13281cf1e9500565578b5707522de4019839702762e9c008c3b5010646e2007c7cd0a321d6c2cf800f00220dfc90c82dd21f21caca6e879900ca15242a88ccc80230054008893f15ea25042a490550026235c5598873059a415c1df839506a24432008c1590aaa43749ac88d710e6004409e89a317b226841b9910d17a20e541e540118022274c4e78012802b25dc4ba8b8325322a7482a88d710e6004c09e8b4880274a643e6875b06fa004491586750029003e2cf87cd0eb6004c00c819d06a2007490c872b22160c1c007401d804e08ca00cc0130032007416687cd0a321d6c012837f24320ca416e831505c2082a012c0490055007654c896912d64a6200cc7cd0eb60df426c8011245619d449b8935002b53743a391eb02061efc01840138b3e15542df800f1196235c39580e310e648ac88f8b4f027a2d1a006c00300161464000800d002633ec67882d50a92166c00d90568027004c00680030016146400080190736061c22c83bb0a46234c0148014803300340098003001614640008bc10a9200a45b34013801a0ff4000400d8006002c000800d0b3e14641698013170e33b42a4843520ad004e2cf801305a614643ad8019003a049c012802d072a415c291814c805b052c07540258692167c63a85491fbe415a00ecaf50a9244fc82b40198d5a167c3ad8b83153a152400e90550ade0dfc82b8799119a23441ca87cb21da23f436482988027167c2aa9375119a235c46890ed10e623f41ee9057077e0d440098435170d004e1ca859f0eb61ab43d587a70f321cac3e586c90dee1be432384cf0f2615ac6128b7c801b0004001800b05a608cc00685190eb6004c1bf812700320e541cb80250296039a012c04500a62dc200cc2330b3e0bcc82b85491779004e5558053154d00362cf85550b7e232c071911f11ae21cc46690ed00ed000e00585190eb600043f080190f9a0084001800d15fa33c46198c7d0aaa0e7415e813b06aa0ed4023886b10da197c8a0816900262fac00bc03301063352009c7cd0eb60df491590f90e5633542089180801b000400585190fc200640108003002e003459c85490b361b4a006c555001a317c80a8c208007167c01087e10a32000c0098ad915ea2b142a4839d079500863e6837324c2017c182922a802715549ba88d710e6167c1699057077e0e541a8835513a6273c88640038f9a0094013802b0732008400989390006017a015c59f20ae53142a485510e56065c5894027857a0b34009893900062ac2012c7cd0aaa36bc9ba800f11ae1cac439922b00be04f4278401980161f8428c8001003200945a18cfb1afe15542cd8c6907320f2a012c01900020b540c6800b0fc214640128afd19e215542cd905520ae235c1ca887310020efc16d835106aa2fac63e815324c2071c1828c33018e42cc87b8cd4804b006400587e10a3200040138b3915ae15241cc8024804f006400082d5031a002c28c8555004a0e541cc801718be0dcc0a9926100c641540e3830511ae031c85988011bda3132012c2d51226415c43485750ae6166c42e83d918bd005e00b8034804723649e9805080430e5c1cc8ac2803300040c6800b0fc2146400c83af22fe0dcc0a9926105ca06840e383050602031c058802100c60fa417c829f00da0ecc0118af919da334417890548047) (ReplayFast.packedGroup 4 0xa4a002c00b0eb6000c0008007000a00243e685191416283c675929915ee153c006800f170a2f9c09c82cd06be004c2fe94d50021004e0038af717ce0d7c09c8c7700660e7c008c011199d00360038a0f14164a6457b87cd0eb600846168c77057a0e7409d83550066028c66740098002000c002800b000e002428c8cf3170a33ac35685a3185a535489594ed12250026002800b0006001c00487e115ed00260008003000a002c003851919e633ac16a86ad0b4630b400483af06e6054c930806322360c141f480c7199e134c87b87f9100243b448187ab0df21e6427b4009800a000c0038c2d0016146467585a30a9e000467986ad05aa28345048c7702760d542778ee1076e1cc439c886910d621b4428865f21da20dc3d5879b00122f9c17181ed001a0c9c1978ccf0eb215ac31e884f11aa00dc28693cd112208041e68400801300040018005000e33cc16a835509de1ab4770872b0276002c3ad837d1c8a045466740058016000c0008007001200140098057002a0b744a28aa8802b003c3e6875b000e07441d88421277200541bf921906520c5438186ff0435005655e8ae508622b42009c00f0f9a001c0ac805700260dcc2fe801506be009c5d08b610106099404d8e22802b2d440218bd48027001ca8c83ff03a20ec463c842116e6)) (q (ReplayFast.packedGroup 3 0x3542004c003000a001c0008cf700161d6c6c282d500122cfc1bf87e1178e0e6c0c3800d029631941328ca9019e2052006c003000a001c0058009167e1f845e38cb1028200140038003001600040048b3f0fc22f1c6c282d508b233da004c005000e000c0008d8505aa33dc0048635178d00260028007000600046c282d519ee00241d7815305ca446c63280b102a100260028007000600046c282d519ee32c41aa8c6504ca002460782e303da00340f48891279a180c7e58e2104523fd2006cfdd1fb20c2c9c08022801300140038003000233dc6588c6504ca0d540c68d8505aa002c1be82e51fde37443508f5f0346) (q (ReplayFast.packedGroup 1 0x140058a8d1522002494c8b3f000233dc0078bc7004e303a006c00700060014658800b151a2a440049299167e1f340008cf70eb6319415e80330bb6) (ReplayFast.packedGroup 0 0x2c004800100420032000c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33164 : (runProg 6 (evenMask 217) (s33164,get4 s33164 0) p33164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h78 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z7608,(R u1 Z3 1)⟩,⟨(R Z984 u87 87),(R Z4526 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1818 107),Z5391,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6768 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3641,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u22 Z1105 22),Z4695,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1990,(R Z5664 u96 96),Z1990,Z1990⟩,⟨Z2678,Z6938,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5013 u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5754 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7183 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1459,(R Z5261 u93 93),Z1459,Z1459⟩,⟨(R u45 Z2311 45),(R Z5860 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3080,(R Z7356 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7674,(R u65 Z30 65)⟩,⟨Z1001,(R Z4556 u96 96),Z1001,Z1001⟩,⟨Z1866,(R (R Z5530 u87 87) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6806,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z4928,Z1160,Z1160⟩,⟨Z2035,Z5688,Z2035,Z2035⟩,⟨(R u113 Z2725 113),Z6978,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1364,Z5031,Z1364,Z1364⟩,⟨(R u43 Z2213 43),(R (R Z5772 u96 96) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7297 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4270 u93 93),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1580,Z5280,Z1580,Z1580⟩,⟨(R u45 Z2334 45),(R Z6234 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7386 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7842 u64 64),(R u65 Z64 65)⟩,⟨Z1024,(R Z4580 u96 96),Z1024,Z1024⟩,⟨Z1887,(R (R Z5548 u87 87) u96 96),Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3733,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u22 Z1205 22),(R Z4950 u126 126),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u8 Z2058 8),(R (R Z5712 u93 93) u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2783 u86 86),(R Z7055 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4080 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,Z5051,Z1403,Z1403⟩,⟨(R u107 Z2239 107),Z5799,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u26 26),(R Z7316 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4400 u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5301 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6418,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3255 127),Z7424,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z4636,Z1041,Z1041⟩,⟨Z1956,(R Z5577 u87 87),Z1956,Z1956⟩,⟨Z2659,Z6905,Z2659,Z2659⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3793,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),Z4995,(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96)⟩,⟨Z2081,(R Z5732 u93 93),Z2081,Z2081⟩,⟨(R u127 Z2827 127),Z7146,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z581,Z4112,Z581,Z581⟩,⟨Z1431,(R Z5230 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z5826 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7335 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨Z1771,(R Z5361 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6721,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,Z7505,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7636,(R u1 Z12 1)⟩,⟨Z989,(R Z4533 u93 93),Z989,Z989⟩,⟨Z1833,Z5405,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6774 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨(R u22 Z1114 22),Z4700,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1994,(R Z5668 u96 96),Z1994,Z1994⟩,⟨(R u49 Z2682 49),Z6955,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1343 90),(R Z5017 u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2175,(R Z5758 u96 96),Z2175,Z2175⟩,⟨Z2876,Z7215,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z637 45),Z4228,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1487 u30 30),(R Z5265 u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2316 109),(R Z5869 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3096,(R Z7360 u16 16),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7682,(R u1 Z36 1)⟩,⟨Z1005,(R Z4566 u96 96),Z1005,Z1005⟩,⟨Z1873,(R (R Z5535 u87 87) u93 93),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z6816,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨(R Z2044 u111 111),Z5694,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u22 Z2743 22),Z6997,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u78 Z498 78),Z3875,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1382,Z5036,Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R (R Z5777 u96 96) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R Z7302 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z719 78),Z4295,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1589,Z5286,Z1589,Z1589⟩,⟨(R u109 Z2357 109),(R Z6266 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7394 u16 16) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,(R (R Z4584 u96 96) u126 126),Z1028,Z1028⟩,⟨(R u45 Z1892 45),(R Z5555 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2635,Z6870,Z2635,Z2635⟩⟩,⟨⟨(R u8 Z302 8),Z3756,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1210,(R Z4970 u87 87),Z1210,Z1210⟩,⟨(R u8 Z2062 8),(R Z5717 u93 93),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R Z7060 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R Z4084 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R Z5197 u93 93),Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z5804,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2988 90),(R Z7321 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4414 u87 87) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5307,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z6434,Z2479,Z2479⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7430,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1051 22),Z4652,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1966,(R (R Z5582 u87 87) u126 126),Z1966,Z1966⟩,⟨Z2665,(R Z6920 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z356 8),Z3800,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z4999,(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨Z2089,(R (R Z5736 u93 93) u126 126),Z2089,Z2089⟩,⟨Z2841,Z7160,Z2841,Z2841⟩⟩,⟨⟨(R Z590 u16 16),Z4190,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1435 u26 26),(R Z5247 u93 93),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2275 107),(R Z5833 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3045 107),(R Z7339 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z932 u86 86),Z4504,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1778,(R Z5370 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6732 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7510,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7648,(R u65 Z22 65)⟩,⟨Z993,(R Z4537 u93 93),Z993,Z993⟩,⟨Z1850,Z5412,Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3670,Z183,Z183⟩,⟨Z1150,(R Z4704 u126 126),Z1150,Z1150⟩,⟨Z2017,Z5675,Z2017,Z2017⟩,⟨(R u49 Z2700 49),Z6964,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,⟨(R u90 Z1348 90),Z5022,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2195,(R Z5763 u96 96),Z2195,Z2195⟩,⟨Z2881,Z7234,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4236,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1491 u30 30),(R Z5270 u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),Z6006,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3101,(R Z7374 u16 16),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7755,(R u1 Z40 1)⟩,⟨Z1014,(R Z4571 u96 96),Z1014,Z1014⟩,⟨Z1878,(R (R Z5539 u87 87) u93 93),Z1878,Z1878⟩,⟨(R u49 Z2590 49),Z6823,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R Z4938 u87 87),Z1168,Z1168⟩,⟨Z2049,(R Z5700 u126 126),Z2049,Z2049⟩,⟨(R u22 Z2752 22),(R Z7021 u64 64),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u78 Z503 78),Z3879,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1388,(R Z5040 u126 126),Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R Z5783 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,(R (R Z7306 u16 16) u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z748 u16 16),(R Z4308 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5290 u126 126),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6298,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 Z3238 127),Z7411,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z1032,Z4604,Z1032,Z1032⟩,⟨(R u109 Z1924 109),(R Z5561 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z6880 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z309 8),Z3761,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u22 Z1214 22),(R Z4974 u87 87),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u8 Z2067 8),(R Z5721 u93 93),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2803,(R (R Z7067 u16 16) u64 64),Z2803,Z2803⟩⟩,⟨⟨(R u107 Z556 107),Z4096,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R Z5809 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3002 43),(R Z7326 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4471 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z5329 u87 87) u93 93),Z1745,Z1745⟩,⟨(R Z2483 u111 111),Z6454,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R u127 Z3298 127),(R Z7452 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4673,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1970,(R Z5655 u93 93),Z1970,Z1970⟩,⟨Z2670,(R Z6926 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z365 8),Z3820,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1270,(R Z5004 u93 93),Z1270,Z1270⟩,⟨(R Z2099 u72 72),(R (R Z5741 u93 93) u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,(R Z7173 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z605,Z4208,Z605,Z605⟩,⟨(R u90 Z1442 90),Z5252,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2299 45),Z5844,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,(R Z7343 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z954,(R (R Z4514 u93 93) u96 96),Z954,Z954⟩,⟨Z1782,(R Z5375 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6742,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7570,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7663,(R u65 Z26 65)⟩,⟨Z997,(R Z4544 u93 93),Z997,Z997⟩,⟨Z1859,(R Z5526 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6792 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3675,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,Z4921,Z1155,Z1155⟩,⟨Z2025,Z5681,Z2025,Z2025⟩,⟨(R u113 Z2714 113),Z6972,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1357 90),Z5026,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2204,(R Z5768 u96 96),Z2204,Z2204⟩,⟨Z2885,(R Z7293 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4246 u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1574,(R Z5274 u96 96),Z1574,Z1574⟩,⟨(R (R u109 Z2328 109) u111 111),Z6118,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3105,(R Z7379 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7805,(R u1 Z44 1)⟩,⟨Z1019,(R Z4575 u96 96),Z1019,Z1019⟩,⟨Z1883,(R (R Z5544 u87 87) u96 96),Z1883,Z1883⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1201,Z4944,Z1201,Z1201⟩,⟨Z2054,(R (R Z5708 u93 93) u96 96),Z2054,Z2054⟩,⟨Z2763,(R Z7033 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u43 Z519 43),(R Z4066 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1394,(R Z5045 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2232 107),Z5791,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R Z7310 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z755,(R (R Z4384 u87 87) u96 96),Z755,Z755⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5296 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2435,Z6401,Z2435,Z2435⟩,⟨(R u127 Z3244 127),Z7419,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1036,(R Z4616 u126 126),Z1036,Z1036⟩,⟨Z1939,(R Z5569 u87 87),Z1939,Z1939⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨Z344,Z3765,Z344,Z344⟩,⟨(R u8 Z1218 8),(R Z4991 u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2076,(R Z5727 u93 93),Z2076,Z2076⟩,⟨(R u127 Z2815 127),Z7114,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,⟨Z1421,(R Z5223 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2251 43),Z5817,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3019 43),(R Z7330 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z5352 u93 93),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6490 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z7489,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3633,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u22 Z1098 22),Z4680,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1981,(R Z5659 u93 93),Z1981,Z1981⟩,⟨Z2674,(R (R Z6931 u16 16) u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z376 8),Z3827,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u90 Z1283 90),(R Z5008 u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5747 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7177 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z614,(R Z4214 u96 96),Z614,Z614⟩,⟨Z1449,(R Z5256 u126 126),Z1449,Z1449⟩,⟨(R u45 Z2306 45),Z5853,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),(R Z7349 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z960,(R Z4520 u93 93),Z960,Z960⟩,⟨(R u43 Z1801 43),(R Z5379 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R Z6764 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,Z7576,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3401,(R Z7622 u64 64),(R u1 Z7 1)⟩,⟨(R Z985 u87 87),(R Z4528 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1819 107),Z5393,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z6769 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z161,Z3644,Z161,Z161⟩,⟨(R u22 Z1107 22),Z4696,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1991,(R Z5665 u96 96),Z1991,Z1991⟩,⟨Z2679,Z6940,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z414 1),Z3832,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5014 u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5755 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R Z7184 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z631 45),Z4221,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1464 u96 96),(R Z5262 u93 93),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2312 45),Z5863,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3089,(R Z7357 u16 16),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7676,(R u65 Z32 65)⟩,⟨Z1002,(R Z4558 u96 96),Z1002,Z1002⟩,⟨Z1867,(R (R (R Z5532 u87 87) u93 93) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6808,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z4929,Z1161,Z1161⟩,⟨Z2038,Z5689,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z6979,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3868,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1365,Z5032,Z1365,Z1365⟩,⟨(R u43 Z2214 43),(R Z5774 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2916,(R Z7299 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4272 u93 93),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1583,Z5281,Z1583,Z1583⟩,⟨(R u45 Z2335 45),(R Z6242 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7388 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R Z7851 u64 64),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z4581 u96 96) u126 126),Z1025,Z1025⟩,⟨Z1888,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3735,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1206,(R Z4967 u87 87),Z1206,Z1206⟩,⟨(R u8 Z2059 8),(R (R Z5713 u93 93) u96 96),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7056 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4081 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1404,(R Z5052 u126 126),Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z5800 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2976 90),(R Z7318 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4404 u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5303,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6422,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7426,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4640,Z1042,Z1042⟩,⟨Z1962,(R Z5578 u87 87),Z1962,Z1962⟩,⟨Z2661,(R Z6917 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3794,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),Z4996,(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2083,(R Z5733 u93 93),Z2083,Z2083⟩,⟨(R u127 Z2830 127),Z7152,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4114 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1432,(R Z5231 u87 87),Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z5829,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),(R Z7336 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z907 u26 26),Z4496,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1772,(R (R Z5363 u93 93) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7507,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7639,(R u1 Z18 1)⟩,⟨Z990,(R Z4534 u93 93),Z990,Z990⟩,⟨Z1837,(R Z5406 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z6775 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z177,Z3654,Z177,Z177⟩,⟨(R (R u22 Z1116 22) u30 30),(R Z4701 u126 126),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1995,(R Z5669 u96 96),Z1995,Z1995⟩,⟨(R u49 Z2687 49),Z6959,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5018 u96 96),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2176,(R (R Z5759 u96 96) u126 126),Z2176,Z2176⟩,⟨Z2878,(R Z7226 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z638 45),Z4232,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1488 u30 30),(R (R Z5266 u93 93) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2317 109),Z5903,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3098,(R (R Z7361 u16 16) u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7683,(R u1 Z37 1)⟩,⟨Z1006,(R Z4568 u96 96),Z1006,Z1006⟩,⟨Z1875,(R (R Z5536 u87 87) u93 93),Z1875,Z1875⟩,⟨(R u49 Z2578 49),(R Z6817 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,Z4933,Z1165,Z1165⟩,⟨(R Z2046 u111 111),(R Z5696 u126 126),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2748,(R Z7000 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u90 Z499 90),Z3876,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1383,Z5037,Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R Z5779 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R Z7303 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨(R Z1595 u63 63),Z5287,(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6278 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7399,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z4592,Z1029,Z1029⟩,⟨(R u45 Z1905 45),(R Z5556 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2636,Z6872,Z2636,Z2636⟩⟩,⟨⟨(R u8 Z303 8),Z3758,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u8 Z1211 8),(R Z4971 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2064 8),(R Z5718 u93 93),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2791,(R Z7062 u16 16),Z2791,Z2791⟩⟩,⟨⟨(R u107 Z548 107),Z4088,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R Z5198 u96 96),Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R Z5805 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2992 90),(R Z7322 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4416 u87 87) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5308 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,Z6438,Z2480,Z2480⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7432,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,Z4656,Z1057,Z1057⟩,⟨Z1967,(R (R Z5584 u87 87) u126 126),Z1967,Z1967⟩,⟨Z2667,(R Z6921 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z359 8),Z3810,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1254,(R Z5000 u126 126),Z1254,Z1254⟩,⟨Z2092,(R Z5738 u93 93),Z2092,Z2092⟩,⟨Z2843,(R Z7162 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z591 u16 16),Z4192,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1437 u26 26),(R Z5248 u96 96),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2276 107),(R Z5835 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R Z7340 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z936,(R Z4506 u126 126),Z936,Z936⟩,⟨Z1779,(R (R Z5371 u93 93) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6735,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3347,(R Z7511 u64 64),Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R Z7651 u64 64),(R u65 Z23 65)⟩,⟨Z994,(R Z4538 u93 93),Z994,Z994⟩,⟨Z1853,(R Z5413 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3671,Z187,Z187⟩,⟨Z1151,Z4712,Z1151,Z1151⟩,⟨Z2018,Z5676,Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6965,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3858,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5023,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2201,(R Z5764 u96 96),Z2201,Z2201⟩,⟨Z2882,(R Z7237 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z657 109),Z4237,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1492,(R Z5271 u96 96),Z1492,Z1492⟩,⟨(R u109 Z2325 109),Z6050,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3102,(R (R Z7376 u16 16) u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7757,(R u1 Z41 1)⟩,⟨Z1016,(R Z4572 u96 96),Z1016,Z1016⟩,⟨Z1879,(R (R (R Z5540 u87 87) u93 93) u126 126),Z1879,Z1879⟩,⟨(R u49 Z2591 49),Z6824,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1169,(R Z4941 u93 93),Z1169,Z1169⟩,⟨Z2050,Z5702,Z2050,Z2050⟩,⟨(R u22 Z2753 22),Z7023,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3881,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1391,Z5042,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z5784 u96 96) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R Z7307 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R Z749 u16 16),(R Z4376 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,Z5292,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6302,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3239 127),Z7413,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨Z1033,Z4605,Z1033,Z1033⟩,⟨(R u109 Z1925 109),(R Z5563 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R Z6883 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z310 8),Z3762,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z4975 u87 87),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2068 8),(R Z5722 u93 93),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2806,Z7083,Z2806,Z2806⟩⟩,⟨⟨(R u107 Z557 107),Z4100,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,Z5204,Z1418,Z1418⟩,⟨(R u43 Z2248 43),Z5811,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),(R Z7327 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4472 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1746,(R (R Z5330 u87 87) u96 96),Z1746,Z1746⟩,⟨(R Z2484 u111 111),Z6470,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3307,Z7464,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R (R Z1091 u86 86) u87 87),Z4674,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1973,(R Z5656 u93 93),Z1973,Z1973⟩,⟨Z2671,(R Z6927 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z366 8),Z3823,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1275 u26 26),(R Z5005 u93 93),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2100 u72 72),(R Z5743 u93 93),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,(R Z7174 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z609,(R Z4209 u93 93),Z609,Z609⟩,⟨(R u90 Z1443 90),Z5253,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2300 45),(R Z5845 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,(R Z7346 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z957,(R (R Z4515 u93 93) u96 96),Z957,Z957⟩,⟨Z1784,(R Z5376 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6747 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7664,(R u65 Z27 65)⟩,⟨Z998,(R (R Z4546 u93 93) u126 126),Z998,Z998⟩,⟨Z1861,(R Z5527 u87 87),Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6794,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3677,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1156,(R Z4923 u87 87),Z1156,Z1156⟩,⟨Z2026,Z5682,Z2026,Z2026⟩,⟨(R u113 Z2718 113),Z6974,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3862,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,(R Z5027 u126 126),Z1360,Z1360⟩,⟨Z2205,(R Z5769 u96 96),Z2205,Z2205⟩,⟨Z2886,(R Z7294 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4248 u126 126),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1575,(R (R Z5275 u96 96) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R Z6165 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),(R Z7381 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7816 u64 64),(R u1 Z45 1)⟩,⟨Z1020,(R Z4576 u96 96),Z1020,Z1020⟩,⟨Z1884,(R (R Z5545 u87 87) u96 96),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3719,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u22 Z1202 22),Z4946,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2055,(R (R Z5709 u93 93) u96 96),Z2055,Z2055⟩,⟨Z2772,(R Z7037 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),(R Z4068 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,Z5047,Z1395,Z1395⟩,⟨(R u107 Z2233 107),Z5792,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2968 u26 26),(R Z7313 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z758,(R Z4388 u87 87),Z758,Z758⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5298,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6402,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3246 127),Z7420,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,Z4626,Z1037,Z1037⟩,⟨Z1943,(R (R Z5570 u87 87) u126 126),Z1943,Z1943⟩,⟨Z2652,Z6895,Z2652,Z2652⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3767,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1219,(R Z4992 u96 96),Z1219,Z1219⟩,⟨Z2077,(R Z5728 u93 93),Z2077,Z2077⟩,⟨(R u127 Z2818 127),(R Z7117 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,⟨Z1422,(R (R Z5224 u87 87) u93 93),Z1422,Z1422⟩,⟨(R u43 Z2252 43),Z5823,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7331 u16 16) u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5358,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6606,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,Z7493,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3635,Z156,Z156⟩,⟨(R u22 Z1099 22),Z4684,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1982,(R Z5660 u93 93),Z1982,Z1982⟩,⟨Z2675,Z6933,Z2675,Z2675⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3828,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1284 90),(R Z5009 u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5748 u93 93) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7178 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z615,(R Z4216 u96 96),Z615,Z615⟩,⟨(R u90 Z1453 90),(R (R Z5258 u93 93) u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2308 45),Z5854,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3076,(R Z7351 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z970,(R Z4521 u93 93),Z970,Z970⟩,⟨(R u43 Z1804 43),(R (R Z5380 u96 96) u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2522,(R Z6765 u16 16),Z2522,Z2522⟩,⟨Z3394,(R Z7577 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7626 u64 64),(R u1 Z8 1)⟩,⟨Z986,(R Z4530 u93 93),Z986,Z986⟩,⟨(R u107 Z1827 107),(R Z5395 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z6772 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,Z3649,Z165,Z165⟩,⟨(R u22 Z1108 22),Z4697,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1992,(R Z5666 u96 96),Z1992,Z1992⟩,⟨Z2680,Z6942,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z420 1),Z3835,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5015 u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5756 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,(R Z7186 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u45 Z633 45),Z4222,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,(R Z5263 u93 93),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z5864 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3091,(R Z7358 u16 16),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7677 u64 64),(R u65 Z34 65)⟩,⟨Z1003,(R Z4560 u96 96),Z1003,Z1003⟩,⟨Z1869,(R (R Z5533 u87 87) u93 93),Z1869,Z1869⟩,⟨Z2574,Z6810,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1162,Z4930,Z1162,Z1162⟩,⟨Z2041,(R Z5691 u126 126),Z2041,Z2041⟩,⟨Z2734,Z6980,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z496 78),Z3873,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,Z5033,Z1371,Z1371⟩,⟨(R u43 Z2216 43),(R Z5775 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R Z7300 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4274 u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1584,Z5282,Z1584,Z1584⟩,⟨(R u45 Z2337 45),(R Z6246 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z7390 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1026,(R (R Z4582 u96 96) u126 126),Z1026,Z1026⟩,⟨Z1889,(R Z5553 u87 87),Z1889,Z1889⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3739,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u8 Z1207 8),(R (R Z4968 u87 87) u93 93),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2060,(R (R Z5714 u93 93) u96 96),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7057 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4082 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R Z5054 u126 126),Z1407,Z1407⟩,⟨(R (R u107 Z2241 107) u111 111),Z5802,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2982 90),(R (R Z7319 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4408 u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5304,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2477,Z6426,Z2477,Z2477⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7428,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3606,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1044 22),(R Z4642 u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1964,(R (R Z5579 u87 87) u126 126),Z1964,Z1964⟩,⟨Z2662,(R Z6918 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z352 u87 87),Z3797,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),Z4997,(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨Z2086,(R Z5734 u93 93),Z2086,Z2086⟩,⟨(R Z2836 u87 87),(R Z7157 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4115 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1433,(R Z5232 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R Z5830 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7337 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u90 Z923 90),Z4498,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1774,(R Z5365 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6727,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7508,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7641,(R u65 Z19 65)⟩,⟨Z991,(R Z4535 u93 93),Z991,Z991⟩,⟨Z1840,Z5408,Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R Z6777 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3656,Z181,Z181⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z4702 u126 126),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z1996,(R (R Z5670 u96 96) u126 126),Z1996,Z1996⟩,⟨(R u49 Z2688 49),Z6961,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z5019 u96 96) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2177,(R Z5761 u96 96),Z2177,Z2177⟩,⟨Z2879,Z7227,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4233,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1489 u30 30),(R Z5268 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2322 109),Z5978,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3099,(R Z7372 u16 16),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7684 u64 64),(R u1 Z38 1)⟩,⟨Z1008,(R Z4569 u96 96),Z1008,Z1008⟩,⟨Z1876,(R (R Z5537 u87 87) u93 93),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6819,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1166,Z4934,Z1166,Z1166⟩,⟨(R Z2047 u111 111),Z5698,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u22 Z2749 22),Z7016,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,⟨Z1384,Z5038,Z1384,Z1384⟩,⟨(R u43 Z2224 43),(R Z5780 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,(R Z7304 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z746 u16 16),Z4304,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1597 u63 63),Z5288,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 Z2360 109),(R Z6286 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3183 u30 30),Z7406,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1913,(R (R Z5557 u87 87) u126 126),Z1913,Z1913⟩,⟨Z2645,(R Z6873 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z306 8),Z3759,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u22 Z1212 22),(R Z4972 u87 87),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2065 8),(R Z5719 u93 93),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2794,(R Z7064 u16 16),Z2794,Z2794⟩⟩,⟨⟨(R u107 Z551 107),Z4090,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,Z5199,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z5807,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2993 u126 126),(R Z7324 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4469 u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1731,(R Z5310 u126 126),Z1731,Z1731⟩,⟨Z2481,Z6442,Z2481,Z2481⟩,⟨(R u127 Z3295 127),(R Z7433 u64 64),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1068,Z4664,Z1068,Z1068⟩,⟨Z1968,(R (R Z5653 u93 93) u96 96),Z1968,Z1968⟩,⟨Z2668,(R Z6922 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z360 8),Z3811,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1266,(R (R Z5002 u93 93) u96 96),Z1266,Z1266⟩,⟨(R Z2097 u72 72),(R Z5739 u93 93),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,Z7165,Z2844,Z2844⟩⟩,⟨⟨Z592,(R Z4200 u87 87),Z592,Z592⟩,⟨(R Z1439 u26 26),Z5249,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2277 107),Z5838,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3054,(R Z7341 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z941,(R Z4508 u126 126),Z941,Z941⟩,⟨Z1780,(R Z5373 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7530 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z7660,(R u65 Z24 65)⟩,⟨Z995,(R Z4540 u93 93),Z995,Z995⟩,⟨Z1856,(R (R Z5521 u87 87) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6787,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3672,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1153,(R Z4716 u126 126),Z1153,Z1153⟩,⟨Z2020,Z5677,Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6967,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3859,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5024,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2202,(R Z5765 u96 96),Z2202,Z2202⟩,⟨Z2883,Z7279,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z659 109),Z4240,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5272 u96 96),Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6054,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3103,(R Z7377 u16 16),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7758 u64 64),(R u1 Z42 1)⟩,⟨Z1017,(R Z4573 u96 96),Z1017,Z1017⟩,⟨Z1880,(R (R Z5542 u87 87) u96 96),Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z6825,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1170,(R Z4942 u96 96),Z1170,Z1170⟩,⟨Z2052,(R Z5703 u126 126),Z2052,Z2052⟩,⟨(R u22 Z2754 22),(R Z7026 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u90 Z505 90),Z4054,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1392,Z5043,Z1392,Z1392⟩,⟨(R u107 Z2229 107),(R (R Z5786 u96 96) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R Z7308 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z750,(R (R Z4380 u87 87) u93 93),Z750,Z750⟩,⟨(R (R Z1646 u16 16) u30 30),Z5294,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6334,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3241 127),Z7415,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z4612,Z1034,Z1034⟩,⟨(R u109 Z1930 109),(R (R Z5564 u87 87) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,(R Z6885 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z320,Z3763,Z320,Z320⟩,⟨(R u22 Z1216 22),(R Z4976 u87 87),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2069 8),(R (R Z5723 u93 93) u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2808 u63 63),Z7087,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4102,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1419,Z5205,Z1419,Z1419⟩,⟨(R u43 Z2249 43),(R Z5812 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),(R Z7328 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4476 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z5335 u87 87),Z1749,Z1749⟩,⟨(R Z2485 u111 111),Z6477,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7478 u64 64),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3620,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4675,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1976,(R Z5657 u93 93),Z1976,Z1976⟩,⟨Z2672,(R Z6928 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u8 Z369 8),Z3825,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1278 u26 26),(R Z5006 u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2101 u72 72),(R Z5744 u93 93),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2853,(R Z7175 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z612,(R Z4210 u93 93),Z612,Z612⟩,⟨Z1447,Z5254,Z1447,Z1447⟩,⟨(R u45 Z2301 45),(R Z5848 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R Z7347 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z958,(R (R Z4516 u93 93) u96 96),Z958,Z958⟩,⟨(R u43 Z1789 43),(R Z5377 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6748 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,Z7573,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7665,(R u65 Z28 65)⟩,⟨Z999,(R (R Z4548 u93 93) u126 126),Z999,Z999⟩,⟨Z1862,(R Z5528 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3679,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1158,(R Z4926 u93 93),Z1158,Z1158⟩,⟨Z2029,(R Z5685 u126 126),Z2029,Z2029⟩,⟨(R u113 Z2719 113),Z6975,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3863,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1361,Z5029,Z1361,Z1361⟩,⟨Z2206,(R Z5770 u96 96),Z2206,Z2206⟩,⟨Z2887,(R Z7295 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z708 78),(R Z4260 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1577,Z5277,Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z6170 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3115 45),(R (R Z7382 u16 16) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7829 u64 64),(R u65 Z62 65)⟩,⟨Z1021,(R Z4577 u96 96),Z1021,Z1021⟩,⟨Z1885,(R (R Z5546 u87 87) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),Z3721,(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u22 Z1203 22),Z4947,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u8 Z2056 8),(R (R Z5710 u93 93) u96 96),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2781 u126 126),(R Z7053 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4076,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1397,Z5048,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z5793,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R Z7314 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z764,(R Z4392 u87 87),Z764,Z764⟩,⟨(R (R Z1650 u16 16) u64 64),Z5299,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6406,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 Z3250 127),Z7421,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,Z4628,Z1039,Z1039⟩,⟨Z1949,(R Z5572 u87 87),Z1949,Z1949⟩,⟨Z2653,(R Z6900 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R Z348 u72 72),Z3773,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1220 8),Z4993,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2078,(R Z5729 u93 93),Z2078,Z2078⟩,⟨Z2819,Z7120,Z2819,Z2819⟩⟩,⟨⟨Z573,Z4108,Z573,Z573⟩,⟨Z1423,(R (R Z5225 u87 87) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2269 107),Z5824,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),(R Z7332 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z5359,Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R Z6715 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,Z7502,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3637,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1101 22),(R Z4686 u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1985,(R (R Z5661 u93 93) u126 126),Z1985,Z1985⟩,⟨Z2676,Z6934,Z2676,Z2676⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3829,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1306 u93 93),(R (R Z5010 u93 93) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5750 u93 93) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7181 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z616,Z4217,Z616,Z616⟩,⟨(R u90 Z1454 90),(R Z5259 u93 93),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2309 45),(R Z5855 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3077 u64 64),(R Z7354 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z971,(R Z4522 u93 93),Z971,Z971⟩,⟨Z1807,Z5382,Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R Z6766 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,Z7593,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7628,(R u1 Z9 1)⟩,⟨(R Z988 u87 87),(R Z4532 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),Z5403,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z6773 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z175,Z3652,Z175,Z175⟩,⟨(R u22 Z1111 22),Z4699,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1993,(R Z5667 u96 96),Z1993,Z1993⟩,⟨Z2681,Z6947,Z2681,Z2681⟩⟩,⟨⟨Z429,Z3842,Z429,Z429⟩,⟨(R u90 Z1342 90),(R Z5016 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2155,(R Z5757 u96 96),Z2155,Z2155⟩,⟨Z2875,Z7203,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),Z4224,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1484,(R Z5264 u93 93),Z1484,Z1484⟩,⟨(R u109 Z2315 109),(R Z5866 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3095,(R Z7359 u16 16),Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7678,Z35⟩,⟨Z1004,(R Z4564 u96 96),Z1004,Z1004⟩,⟨Z1870,(R (R Z5534 u87 87) u93 93),Z1870,Z1870⟩,⟨Z2575,Z6812,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1163,Z4931,Z1163,Z1163⟩,⟨(R Z2043 u111 111),Z5693,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u22 Z2738 22),(R Z6981 u64 64),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3874,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1381,(R Z5034 u126 126),Z1381,Z1381⟩,⟨(R u43 Z2218 43),(R Z5776 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z7301 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4276 u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1586,(R Z5283 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2356 109),(R Z6250 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7393 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R (R Z4583 u96 96) u126 126),Z1027,Z1027⟩,⟨Z1890,(R Z5554 u87 87),Z1890,Z1890⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨(R u8 Z1209 8),(R (R Z4969 u87 87) u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2061,(R (R (R Z5715 u93 93) u96 96) u126 126),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7058 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4083 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,(R Z5194 u87 87),Z1408,Z1408⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨(R u90 Z2987 90),(R Z7320 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4412 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5305 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,Z6430,Z2478,Z2478⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7429,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1045 22),(R Z4644 u126 126),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1965,(R Z5581 u87 87),Z1965,Z1965⟩,⟨Z2663,(R Z6919 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z354 8),Z3799,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z4998,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2087,(R Z5735 u93 93),Z2087,Z2087⟩,⟨Z2840,Z7159,Z2840,Z2840⟩⟩,⟨⟨(R Z588 u16 16),(R Z4116 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1434 u26 26),(R (R Z5233 u87 87) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2274 107),Z5832,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7338 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u90 Z924 90),Z4500,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1775,(R Z5368 u93 93),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6730 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z7509,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z7646,(R u65 Z20 65)⟩,⟨Z992,(R Z4536 u93 93),Z992,Z992⟩,⟨Z1849,(R Z5410 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3658,Z182,Z182⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z4703 u126 126),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2006,Z5674,Z2006,Z2006⟩,⟨(R u49 Z2699 49),Z6963,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z463,Z3849,Z463,Z463⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5021,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2178,(R Z5762 u96 96),Z2178,Z2178⟩,⟨Z2880,Z7230,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4234,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1490 u30 30),(R Z5269 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2323 109),Z5982,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3100,(R Z7373 u16 16),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z7687 u64 64),(R u1 Z39 1)⟩,⟨Z1009,(R Z4570 u96 96),Z1009,Z1009⟩,⟨Z1877,(R (R Z5538 u87 87) u93 93),Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z6821,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,(R Z4935 u126 126),Z1167,Z1167⟩,⟨(R Z2048 u111 111),Z5699,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u22 Z2750 22),Z7018,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u90 Z501 90),Z3878,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1385,Z5039,Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R (R Z5781 u96 96) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z7305 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z747 u16 16),(R Z4306 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1617 127),Z5289,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7410 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z4603,Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R Z5560 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,Z6876,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z308 8),Z3760,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z4973 u87 87),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2066,(R Z5720 u93 93),Z2066,Z2066⟩,⟨Z2797,(R Z7066 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z554 107),Z4092,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z5200,Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z5808,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,(R Z7325 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4470 u93 93),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1742,(R Z5328 u87 87),Z1742,Z1742⟩,⟨(R Z2482 u111 111),(R Z6446 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 Z3296 127),Z7449,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z4668 u126 126),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1969,(R Z5654 u93 93),Z1969,Z1969⟩,⟨Z2669,(R Z6925 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z363 8),Z3818,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1267,(R Z5003 u93 93),Z1267,Z1267⟩,⟨(R Z2098 u72 72),(R Z5740 u93 93),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R Z7172 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z599,Z4206,Z599,Z599⟩,⟨(R u90 Z1441 90),Z5250,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2278 107),(R Z5841 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3056,(R (R Z7342 u16 16) u64 64),Z3056,Z3056⟩⟩,⟨⟨Z953,(R (R Z4513 u93 93) u96 96),Z953,Z953⟩,⟨Z1781,(R Z5374 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6740,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z7568,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7662,(R u65 Z25 65)⟩,⟨Z996,(R Z4542 u93 93),Z996,Z996⟩,⟨Z1858,(R (R Z5522 u87 87) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6788,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3674,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,(R Z4724 u126 126),Z1154,Z1154⟩,⟨Z2021,(R Z5678 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z6970 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3860,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5025,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2203,(R (R Z5766 u96 96) u126 126),Z2203,Z2203⟩,⟨Z2884,Z7281,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z698 78),Z4244,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1573,(R Z5273 u96 96),Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z6086,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3104,(R Z7378 u16 16),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R Z7765 u64 64),(R u1 Z43 1)⟩,⟨Z1018,(R Z4574 u96 96),Z1018,Z1018⟩,⟨Z1882,(R (R Z5543 u87 87) u96 96),Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z6828 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1172,Z4943,Z1172,Z1172⟩,⟨(R u8 Z2053 8),(R Z5705 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2755,Z7031,Z2755,Z2755⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨Z1393,Z5044,Z1393,Z1393⟩,⟨(R u107 Z2230 107),Z5790,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z7309 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z752,(R (R Z4382 u87 87) u96 96),Z752,Z752⟩,⟨(R (R Z1647 u30 30) u64 64),Z5295,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6350,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3242 127),Z7418,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,(R Z4614 u126 126),Z1035,Z1035⟩,⟨(R u109 Z1931 109),(R Z5567 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,Z6888,Z2650,Z2650⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z4977 u87 87) u126 126),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2070,(R Z5726 u93 93),Z2070,Z2070⟩,⟨(R Z2809 u63 63),Z7101,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z559,Z4104,Z559,Z559⟩,⟨Z1420,(R Z5206 u126 126),Z1420,Z1420⟩,⟨(R u43 Z2250 43),(R Z5814 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3015 43),(R Z7329 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4478,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R (R Z5338 u87 87) u126 126),Z1754,Z1754⟩,⟨(R Z2486 u111 111),Z6478,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3632,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u22 Z1096 22),Z4676,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1979,(R Z5658 u93 93),Z1979,Z1979⟩,⟨Z2673,(R Z6930 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z372 8),Z3826,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1279 u26 26),(R Z5007 u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2102,(R (R Z5745 u93 93) u126 126),Z2102,Z2102⟩,⟨(R Z2862 u64 64),(R Z7176 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z613,(R Z4212 u93 93),Z613,Z613⟩,⟨Z1448,Z5255,Z1448,Z1448⟩,⟨(R u45 Z2305 45),(R Z5850 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3074 u64 64),(R Z7348 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z959,(R Z4517 u93 93),Z959,Z959⟩,⟨(R u43 Z1793 43),(R Z5378 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7574,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7672 u64 64),(R u65 Z29 65)⟩,⟨Z1000,(R Z4554 u96 96),Z1000,Z1000⟩,⟨Z1863,(R Z5529 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨Z1159,(R Z4927 u96 96),Z1159,Z1159⟩,⟨Z2032,Z5687,Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z6976,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3864,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R Z5771 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2890,(R Z7296 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4266,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1578,Z5279,Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z6182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3125 45),(R Z7383 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R Z7839 u64 64),(R u65 Z63 65)⟩,⟨Z1022,(R Z4579 u96 96),Z1022,Z1022⟩,⟨Z1886,(R (R Z5547 u87 87) u96 96),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6844,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3722,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z4948,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2057,(R (R Z5711 u93 93) u96 96),Z2057,Z2057⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7054 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4078 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1398,(R Z5049 u126 126),Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R Z5794 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u26 26),(R Z7315 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4396 u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5300,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6410,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3252 127),(R Z7422 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z113,Z3591,Z113,Z113⟩,⟨Z1040,Z4633,Z1040,Z1040⟩,⟨Z1955,(R (R Z5575 u87 87) u126 126),Z1955,Z1955⟩,⟨Z2654,(R Z6901 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3774,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u8 Z1221 8),Z4994,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2080,(R (R Z5730 u93 93) u126 126),Z2080,Z2080⟩,⟨(R u127 Z2821 127),Z7129,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z579,Z4111,Z579,Z579⟩,⟨Z1430,(R Z5229 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z5825,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),(R Z7333 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4492,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z5360,Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7504,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3639,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u22 Z1102 22),(R Z4688 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1988,(R Z5663 u96 96),Z1988,Z1988⟩,⟨Z2677,Z6936,Z2677,Z2677⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3830,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5012 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5753 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7182 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z617,Z4218,Z617,Z617⟩,⟨(R u90 Z1455 90),(R Z5260 u93 93),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2310 45),(R Z5858 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3078 u64 64),(R Z7355 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4524 u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1815 107),Z5385,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z6767 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R Z7596 u64 64),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33164 ok33164)
