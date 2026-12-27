import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s30987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808609) (lf 8707664936990316838954) (lf 57349)) (node (lf 11342766217) (lf 109964250021960) (lf 11342766217) (lf 11342766217)) (node (lf 7084410014100092207262) (lf 7379562415175108132908) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 1062924286098374664) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 3326251) (lf 1071961172301299772) (lf 110512261111941)) (node (lf 61026184060971) (lf 9371720692151699734552) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906181) (lf 8265069186607118663734) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 855780690384781324) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 936823494854443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 9445525677347623534606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064422427) (lf 7084324435803647606824) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 765686706262343688) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 855774093315112996) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597575) (lf 141304358969537) (lf 8707800044979138199594) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 1008922877850550356) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140750441922736) (lf 9371900847131911159852) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892581) (lf 8781695088973470040072) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3408193) (lf 1153052355081388092) (lf 13624500363)) (node (lf 61027123585039) (lf 7084387477402337886232) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 1144016568390221882) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 140746078781452) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1745045) (lf 3449251) (lf 1745045) (lf 1745045)) (node (lf 1351829) (lf 7822203200455068467230) (lf 1351829) (lf 1351829)) (node (lf 6510223437) (lf 116008006680590) (lf 6510223437) (lf 6510223437)) (node (lf 7449747505) (lf 9445615749340171108366) (lf 7449747505) (lf 7449747505))) (node (node (lf 1368227) (lf 878307491996762156) (lf 1368227) (lf 1368227)) (node (lf 68723570860077) (lf 819747499480105000) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 7231763262812585050120) (lf 16711885013) (lf 16711885013)) (node (lf 16712114409) (lf 9445669804630327558180) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 7674701315354766327856) (lf 10000343173)) (node (lf 26941055131685) (lf 6862900447727854010392) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 7600923345159537033262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1152999578522468364) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3457357) (lf 9445831951809099235396) (lf 113810124955783)) (node (lf 105015105904783) (lf 9150485864056349065240) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 1008911877969543232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 1099008059235991564) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 3473791) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282290327) (lf 837756400431480862) (lf 12282290327) (lf 12282290327)) (node (lf 1728707) (lf 1004399485335765034) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 765693304540315668) (lf 1990771) (lf 1990771))) (node (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 8265060171711282511912) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 8707601867903835865096) (lf 1810587) (lf 1810587)) (node (lf 70926889558077) (lf 7674638259462424887334) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 9003074054247129382960) (lf 10134610055)) (node (lf 33538124849165) (lf 7822176175558769311768) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 1116988373421981742) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 855775192826560524) (lf 15906676933) (lf 15906676933))) (node (node (lf 401423) (lf 3490135) (lf 9445831973799331790956) (lf 401423)) (node (lf 4362477615) (lf 9371954879332323426328) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 1008918475039309900) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233612) (lf 7674593210272011567118) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12550627467) (lf 1116982327987077144) (lf 12550627467) (lf 12550627467)) (node (lf 1581225) (lf 918821193724297246) (lf 1581225) (lf 1581225)) (node (lf 974937) (lf 129756532932668) (lf 974937) (lf 974937)) (node (lf 16712114419) (lf 7010528450110397169700) (lf 16712114419) (lf 16712114419))) (node (node (lf 8486322024707295297670) (lf 1144021520219095098) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372719) (lf 7822203208151649861676) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389369941) (lf 7674611221371986198536) (lf 8389369941) (lf 8389369941)) (node (lf 141304358985919) (lf 9445669805729839185958) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 70927023611969) (lf 936842186350624810) (lf 548871)) (node (lf 97318121808009) (lf 954875284275494988) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588483047582) (lf 864785694777147436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9445746397716005191888) (lf 7674701293364533772296) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 900812293645844612) (lf 3227955) (lf 1153029265336860732) (lf 900812293645844612)) (node (lf 34637904994319) (lf 7822203197156533583896) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311039013001) (lf 7527136375461634375738) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258185) (lf 1062946276330831884) (lf 7047258185) (lf 7047258185))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 7379472335485979164702) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 1044957718224109576) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696787118) (lf 1044913185855340558) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 532511) (lf 1144021518340046878) (lf 532511) (lf 532511)) (node (lf 105015911276699) (lf 8264916056523206393896) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 882780298318807048) (lf 6510288981) (lf 6510288981)) (node (lf 70926621139049) (lf 1062939679261163556) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1597587) (lf 141304291852480) (lf 9003074050948594499626) (lf 1597587)) (node (lf 102816082665643) (lf 1117015863829921888) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630403) (lf 1116987273910353964) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 9445795890026731372552) (lf 1876131) (lf 1876131))) (node (node (lf 5167751181) (lf 3178821) (lf 8707800055974254477374) (lf 5167751181)) (node (lf 105015240155307) (lf 837753101896597528) (lf 105015240155307) (lf 105015240155307)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 1071961172301299724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3691241495) (lf 3219847) (lf 3691241495) (lf 3691241495)) (node (lf 134152365310100) (lf 9371729702649489375262) (lf 134152365310100) (lf 134152365310100)) (node (lf 794705) (lf 1071979316391034894) (lf 794705) (lf 794705)) (node (lf 8657936465) (lf 9002947934765865107470) (lf 8657936465) (lf 8657936465))) (node (node (lf 55528088969221) (lf 1116999921515298860) (lf 55528088969221) (lf 55528088969221)) (node (lf 1423205656064114732) (lf 837761897989619752) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101272217) (lf 8781289765007005958152) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 8781713118765142343716) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 9445588746434104508464) (lf 13221666949)) (node (lf 33538124898341) (lf 7600770210677578252312) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 864786794288775214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 765702099425329164) (lf 7047258149) (lf 7047258149))) (node (node (lf 927828394254614662) (lf 3440975) (lf 8781713142954398154832) (lf 927828394254614662)) (node (lf 131404458746023) (lf 9150503878454858579992) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 1144019866925105216) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 8781316789903305113614) (lf 15772246187) (lf 15772246187))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 7600923336363444011038) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327672045589) (lf 96763399077936) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 9445777882225291624468) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952352403462) (lf 954870335600754742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 8265096200508301541416) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 6494001586253917896712) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419804) (lf 9445534697741017825318) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 1062947375842558002) (lf 13356032135)) (node (lf 97318390292645) (lf 9371702677753190219800) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 8264979114614571089974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 801734195516096524) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288440841) (lf 3318163) (lf 3288440841) (lf 3288440841)) (node (lf 4362477609) (lf 6346436652957855711262) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 1008919574550937678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 7231889366900686536718) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1802394) (lf 878294296917508126) (lf 1802394) (lf 1802394)) (node (lf 2039977) (lf 927828392979054622) (lf 2039977) (lf 2039977)) (node (lf 103367511432038938879508502) (lf 1071979319612260414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 8781415881189735350308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 57727112241189) (lf 954870336271843392) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117039) (lf 9371729710346070769708) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 7010555456314998652936) (lf 1843421) (lf 1843421)) (node (lf 140204310388927) (lf 9003074048749571244070) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 1098971775351881770) (lf 1106053)) (node (lf 128104447385737) (lf 112163273277516) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592317) (lf 9150503889449974857772) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564909264) (lf 7674728314962298044424) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1138699) (lf 3424567) (lf 1153035862406725692) (lf 1138699)) (node (lf 25841409253391) (lf 9371729699350954491928) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 8265042167208377647162) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1153019369732063244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 16308986035) (lf 8264916051025648255006) (lf 16308986035) (lf 16308986035)) (node (lf 5436465225) (lf 116010288283660) (lf 5436465225) (lf 5436465225)) (node (lf 8657952877) (lf 1152999578522845198) (lf 8657952877) (lf 8657952877))) (node (node (lf 794649) (lf 864783498371137576) (lf 794649) (lf 794649)) (node (lf 138001260109995) (lf 6715398561528040243240) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 1071931485486940168) (lf 6510288969) (lf 6510288969)) (node (lf 13872528070710259515480) (lf 8560145024297365651492) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 2483101701) (lf 141303889002688) (lf 855780690384879664) (lf 2483101701)) (node (lf 129205167038635) (lf 1144037463741677664) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 765690004797243404) (lf 1892515) (lf 1892515))) (node (node (lf 5301854223) (lf 3293509) (lf 8781695118660283990078) (lf 5301854223)) (node (lf 97318524477583) (lf 7600923333064909127704) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 8265069192104676802624) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1153029265336860684) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282175639) (lf 3441021) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 8264961087021922041886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085556937) (lf 116009483075620) (lf 123709085556937) (lf 123709085556937)) (node (lf 8657903665) (lf 9003056021156922195982) (lf 8657903665) (lf 8657903665))) (node (node (lf 10773348921001831055364) (lf 900827139535339566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356244527) (lf 8265006128515753967656) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 6272631650169745866760) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 9445831934216913190948) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 59927477723179) (lf 711652312329994264) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503794375) (lf 927837189072076846) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 882795691481792524) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 8781713156148537688168) (lf 7600842271574514024582)) (node (lf 8781505959783715651750) (lf 9150512885654113337368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 9371864833728054919240) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693613) (lf 7231862345302922264590) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302683) (lf 878301993096364056) (lf 1302683) (lf 1302683)) (node (lf 1499289) (lf 864777998195752990) (lf 1499289) (lf 1499289)) (node (lf 102762974726248130400632852) (lf 1044951123838697520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 747687702123823140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 127005875314855) (lf 878307492936286266) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 9371954888128416448552) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 7674593206973476683784) (lf 1663131) (lf 1663131)) (node (lf 114852675792886373586534460) (lf 1062940778772791334) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4899151881) (lf 3211559) (lf 9445588747533616136242) (lf 4899151881)) (node (lf 96768634470564) (lf 7084324427007554584600) (lf 96768634470564) (lf 96768634470564)) (node (lf 128106595147973) (lf 7822284278442500816950) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 936842186350477324) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219405) (lf 3473761) (lf 5436219405) (lf 5436219405)) (node (lf 106114751783085) (lf 7084306415907579953182) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405666967751) (lf 1117009264142909524) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 9445498655749859262478) (lf 8523735087) (lf 8523735087))) (node (node (lf 4228112399) (lf 878301993499017246) (lf 4228112399) (lf 4228112399)) (node (lf 16711491737) (lf 9150593953745941037086) (lf 16711491737) (lf 16711491737)) (node (lf 1777815) (lf 1153044114113036368) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 7010555471708161441828) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786647049) (lf 105564056027200) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866551) (lf 8264961094718503436332) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 8707655911099364409352) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 792726996932493354) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 9445588743135569625130) (lf 1597573)) (node (lf 15637749897) (lf 1008919579315667022) (lf 15637749897) (lf 15637749897)) (node (lf 12953575601) (lf 9371873825534146887724) (lf 12953575601) (lf 12953575601)) (node (lf 876647) (lf 8781587002582412951560) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 3277117) (lf 1153049056546455612) (lf 10403045515)) (node (lf 61026049810447) (lf 8264961083723387158552) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 9150593969139103825978) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 127550328635404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253525) (lf 3252619) (lf 1253525) (lf 1253525)) (node (lf 1466517) (lf 6715398556030482104350) (lf 1466517) (lf 1466517)) (node (lf 663631) (lf 129756532932620) (lf 663631) (lf 663631)) (node (lf 7449944145) (lf 8781505941087655018510) (lf 7449944145) (lf 7449944145))) (node (node (lf 319523) (lf 1116999921246863400) (lf 319523) (lf 319523)) (node (lf 1126004372998013082) (lf 783718702461075496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 6272532570977943535624) (lf 5973286937) (lf 5973286937)) (node (lf 17249018103) (lf 7674728330355460833316) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1062946276330930224) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 7084387489496965791790) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 936826793187459084) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3424585) (lf 9445795919713545322558) (lf 96217938911371)) (node (lf 131403519221903) (lf 864774699660869656) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 9150539929242110165056) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1153035862406725644) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282224791) (lf 3359103) (lf 12282224791) (lf 12282224791)) (node (lf 16577388723) (lf 7084387480700872769566) (lf 16577388723) (lf 16577388723)) (node (lf 123159329751240) (lf 1153044111160246308) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577380159482921549872) (lf 9445795893325266255886) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 11611185285) (lf 1116999921649516590) (lf 11611185285) (lf 11611185285)) (node (lf 35738356211743) (lf 7527172394363048755240) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 7010501413119470108680) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 9445498668943998795814) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 8707908134668730171440) (lf 9597689991)) (node (lf 59926672416805) (lf 6715371531134182948888) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 954858786836348974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 1071946878649925644) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3490133) (lf 9445804950002544263272) (lf 5435940877)) (node (lf 1450033) (lf 954846692208443416) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815690) (lf 9371954905720602493000) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 8781388847497343172622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671579283) (lf 918841536568459288) (lf 10671579283) (lf 10671579283)) (node (lf 16711688375) (lf 9150485867354883948574) (lf 16711688375) (lf 16711688375)) (node (lf 8117540287063797563540) (lf 1071979318672736304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936103172250681444) (lf 8781397866791225835556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6715398561535624495238) (lf 954870335869190202) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 6862972516317008347180) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 9445480638052814864392) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186097745982) (lf 9445588740936546369574) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001325703) (lf 3195179) (lf 9445777898717966041138) (lf 92919001325703)) (node (lf 129754184655012) (lf 7822194189957278826520) (lf 129754184655012) (lf 129754184655012)) (node (lf 128106595147913) (lf 9371810780636921724982) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1098971775351734284) (lf 15638257831) (lf 15638257831))) (node (node (lf 663601) (lf 3228003) (lf 663601) (lf 663601)) (node (lf 97318457409704) (lf 8264898036627138740254) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405532684431) (lf 1144050653250683000) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 7674638246268285353998) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638710399019) (lf 9372062969021915398174) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 1153052361456877678) (lf 1827015) (lf 1827015)) (node (lf 16712130743) (lf 9445525689442251440164) (lf 16712130743) (lf 16712130743))) (node (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015642808479) (lf 7527109346167288709164) (lf 105015642808479) (lf 105015642808479)) (node (lf 1843423) (lf 8560090965708674318344) (lf 1843423) (lf 1843423)) (node (lf 8658083965) (lf 8560081977201117233194) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 155653) (lf 70927023808577) (lf 9445534699940041080874) (lf 155653)) (node (lf 15637749927) (lf 1144024269602144328) (lf 15637749927) (lf 15637749927)) (node (lf 9371810785588751548590) (lf 7822284272944942678060) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 106390194929471084095537232) (lf 1071931485487333384) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110512261243017) (lf 3522863) (lf 1153025966801928252) (lf 110512261243017)) (node (lf 34637904994343) (lf 6715398552731947221016) (lf 34637904994343) (lf 34637904994343)) (node (lf 119310502109321) (lf 9150593966940080570422) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 882802288551657484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 6715389548831227346974) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092016033906830) (lf 950373879711924232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 9445534684546878291982) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 253977) (lf 1116999920575774750) (lf 253977) (lf 253977)) (node (lf 67624059232299) (lf 7379472340983537303592) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 792708304429219848) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 882795691481989156) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 141304358772929) (lf 8781587021274110623786) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 9003056017858387312648) (lf 1925349) (lf 1925349))) (node (node (lf 909820593553129611) (lf 3440961) (lf 1153055653616320572) (lf 909820593553129611)) (node (lf 91277957943850287122169870) (lf 7822257240352062128152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 936853181466918924) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295408773) (lf 3473785) (lf 14295408773) (lf 14295408773)) (node (lf 2007205) (lf 8264925058224903012382) (lf 2007205) (lf 2007205)) (node (lf 663629) (lf 122605076447246) (lf 663629) (lf 663629)) (node (lf 8657936489) (lf 8560226076996030562318) (lf 8657936489) (lf 8657936489))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 68723839311917) (lf 9371765736944066543656) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 7674485120582419595272) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185305) (lf 8707908128071660404772) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 8560145030894435418160) (lf 11074084997)) (node (lf 33538393350187) (lf 7084261376612771282968) (lf 33538393350187) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 7822284274044454305838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 765693303332175884) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198697607) (lf 3490125) (lf 8707908152260916215888) (lf 113811198697607)) (node (lf 131404458746027) (lf 900803496679899160) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 9371954901322555981888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1153051255569743884) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (node (lf 16577388711) (lf 9371783745845017919518) (lf 16577388711) (lf 16577388711)) (node (lf 1990867) (lf 122606955495466) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 792714902304587796) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 918826691282436136) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827019) (lf 8781388844198808289288) (lf 1827019) (lf 1827019)) (node (lf 70926889492541) (lf 8560081975002093977638) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 9445795912016963928112) (lf 11208351879)) (node (lf 59927477723173) (lf 8264898033328603856920) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 9372062977818008420398) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 936839987327189004) (lf 15906676901) (lf 15906676901))) (node (node (lf 663567) (lf 3359067) (lf 9445831974898843418734) (lf 663567)) (node (lf 401455) (lf 1116976278794076184) (lf 401455) (lf 401455)) (node (lf 61028197556239) (lf 9371954907919625748556) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307833233580) (lf 8560036925811680657422) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1261716) (lf 1116999920173121560) (lf 1261716) (lf 1261716)) (node (lf 1581209) (lf 9371864810638310735902) (lf 1581209) (lf 1581209)) (node (lf 680007) (lf 140746078969916) (lf 680007) (lf 680007)) (node (lf 16712114405) (lf 7674611236765148987428) (lf 16712114405) (lf 16712114405))) (node (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 8264925065921484406828) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369933) (lf 8560054936911655288840) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953151) (lf 8707908129171172032550) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 8658067577) (lf 1044928579018129450) (lf 155659)) (node (lf 128104984289445) (lf 1008918477656555596) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371806279240076607646) (lf 9150485875051465343020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1013431976714764496) (lf 8560145008904202862600) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 1044949469739221052) (lf 7379454317793297612932)) (node (lf 61027123601455) (lf 8264925054926368129048) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035209) (lf 8265006138411358617658) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032777) (lf 1071953475719790604) (lf 8121032777) (lf 8121032777))) (node (node (lf 1243006692703223812) (lf 3441009) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388627) (lf 7527046288075924013086) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 1153037512211431432) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712428351662) (lf 1062927584633257998) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 794655) (lf 783718705078321192) (lf 794655) (lf 794655)) (node (lf 138001528610995) (lf 9150359772062875484200) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 936823494652559368) (lf 5973385289) (lf 5973385289)) (node (lf 70926621122665) (lf 1071946878650122276) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7158066364012550996100) (lf 1157564758855778496) (lf 9445795908718429044778) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 1117015865977405536) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663171) (lf 1144008871808827436) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9445831918823750402056) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 8781587032269226901566) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 9371783742546483036184) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 9150503900445091135552) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 1153025966801928204) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 6863008537417445982238) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 1153037512614084622) (lf 114912858317001) (lf 114912858317001)) (node (lf 8657936433) (lf 9445669792535699652622) (lf 8657936433) (lf 8657936433))) (node (node (lf 10773096719422698307588) (lf 107213927448620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1423205656265465900) (lf 9371783751342576058408) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16711885001) (lf 9445372551661757775880) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 9445795905419894161444) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 24741897609229) (lf 7822131139562495524888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 792723697592205324) (lf 7852630117) (lf 7852630117))) (node (node (lf 927837190347636870) (lf 3457359) (lf 9445795929609149972560) (lf 927837190347636870)) (node (lf 131403384938639) (lf 918817895189413912) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 7600977402648716738632) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 6493992582353198022670) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 756694357796782104) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 7822284265248361283614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 122607358148656) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699))) (node (node (lf 96218610196615) (lf 1008913531129298998) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705583) (lf 954855488301465640) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056403) (lf 6567788562548890320904) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419772) (lf 855775192826740774) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 1153019369732145202) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 6420241640352802766872) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 9150422830154240180278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 93462515236876) (lf 1892455) (lf 1892455))) (node (node (lf 5435924489) (lf 3375457) (lf 5435924489) (lf 5435924489)) (node (lf 401449) (lf 6420223629252828135454) (lf 401449) (lf 401449)) (node (lf 100949364644900102929432590) (lf 1144027563506499662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307430383788) (lf 7674611224670521081870) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14765211796) (lf 878296495940796446) (lf 14765211796) (lf 14765211796)) (node (lf 2039961) (lf 9371873817837565493278) (lf 2039961) (lf 2039961)) (node (lf 1777875) (lf 1044951125986181200) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 9445498667844487168036) (lf 2023543) (lf 2023543))) (node (node (lf 26940786663433) (lf 1008911880586788928) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117023) (lf 6863008545114027376684) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 7231916385199915925512) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 9445795906519405789222) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 1153014971685634090) (lf 1138821)) (node (lf 11879653513) (lf 1144026468625399884) (lf 11879653513) (lf 11879653513)) (node (lf 70922862583869) (lf 918828890305691692) (lf 70922862583869) (lf 70922862583869)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3506487) (lf 1062977062656868412) (lf 1006739467)) (node (lf 61026049810471) (lf 6863008534118911098904) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 8265060181606887161914) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 104457765879820) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220755) (lf 3178869) (lf 1220755) (lf 1220755)) (node (lf 133603213631667) (lf 9150359766565317345310) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 122607358050316) (lf 5436465225) (lf 5436465225)) (node (lf 7449976913) (lf 7674701296663068655630) (lf 7449976913) (lf 7449976913))) (node (node (lf 6510092313) (lf 900827139132686376) (lf 6510092313) (lf 6510092313)) (node (lf 855786745484361882) (lf 7084333443002902364200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 1152996279987568648) (lf 8120967257) (lf 8120967257)) (node (lf 13872528070710259417176) (lf 8707718976887310499876) (lf 13872528070710259417176) (lf 13872528070710259417176)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 882802288551755824) (lf 4630585349)) (node (lf 129205167055019) (lf 136352529088632) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115941660810297348) (lf 9150404811357684154414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 792711602964119564) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3342661) (lf 9445777905315035807806) (lf 5301985295)) (node (lf 131403519221927) (lf 7822284261949826400280) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 927847084676726848) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1044949469739221004) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 3473789) (lf 10671546515) (lf 10671546515)) (node (lf 12819292339) (lf 9150404802561591132190) (lf 12819292339) (lf 12819292339)) (node (lf 1008921229322191048) (lf 950373881590972452) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7047094321) (lf 9445777878926756741134) (lf 7047094321) (lf 7047094321))) (node (node (lf 10773348923200854310916) (lf 918841538044854318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244511) (lf 9150449844055423057960) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 6493992579054663139336) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 6494019617145101828134) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 59926403964941) (lf 9371657641756916432920) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 9371873826633658515502) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 936838887815544844) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739465) (lf 3391829) (lf 9003074085033454960744) (lf 1006739465)) (node (lf 8781442908838841073806) (lf 927825094444171288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 8265096218100487585864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 7674584203072756809742) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269907) (lf 878304192119652376) (lf 1269907) (lf 1269907)) (node (lf 2039991) (lf 9371810767442782191646) (lf 2039991) (lf 2039991)) (node (lf 119311307415701) (lf 1044957720908464176) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 7010510435711887654948) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 127004935774343) (lf 900827140340645946) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216672799) (lf 1116985074887098408) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 8560036922513145774088) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 1071947978161750054) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4899282953) (lf 3227943) (lf 9445615769131380408370) (lf 4899282953)) (node (lf 1062946280693907620) (lf 7379472332187444281368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1044928579017981964) (lf 16040927463) (lf 16040927463))) (node (node (lf 401417) (lf 3490145) (lf 401417) (lf 401417)) (node (lf 106114751783081) (lf 7379454321087469649950) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912858267791) (lf 1117015861212676192) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 792711603769704462) (lf 7449731119) (lf 7449731119))) (node (node (lf 86441664369572064459407374) (lf 878304192522305566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1116998272919339160) (lf 1008893186271871006) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1728711) (lf 1062977069569114216) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 7674638258362913259556) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727649128485) (lf 107215269625920) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911243935) (lf 9150404810258172526636) (lf 105015911243935) (lf 105015911243935)) (node (lf 778319) (lf 8781442887394336833544) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 7010555475006696325162) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 70926620958785) (lf 7674728333653995716650) (lf 1138823)) (node (lf 8560081976655523119240) (lf 1117005970372755534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 17248559295) (lf 8265096202707324796972) (lf 17248559295) (lf 17248559295)) (node (lf 942183) (lf 9002947931467330224136) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3162431) (lf 1071986461069115452) (lf 11476787339)) (node (lf 34637770711055) (lf 9150404799263056248856) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 1008908579434659898) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 129749620326412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295441557) (lf 3375481) (lf 14295441557) (lf 14295441557)) (node (lf 2007219) (lf 6862972508620426952734) (lf 2007219) (lf 2007219)) (node (lf 5436448841) (lf 140751649374220) (lf 5436448841) (lf 5436448841)) (node (lf 7449944113) (lf 9445588727742406836238) (lf 7449944113) (lf 7449944113))) (node (node (lf 352291) (lf 92369916493864) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 9371729708147047514152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 6493893499862860808200) (lf 8120901657) (lf 8120901657)) (node (lf 16712130793) (lf 8560226089090658467876) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 1071953475719888944) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 6346391613663047041048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713432342661) (lf 8264979110216524578862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1044913185854963724) (lf 1990819) (lf 1990819))) (node (node (lf 113810124955787) (lf 3457353) (lf 9445804926912800079934) (lf 113810124955787)) (node (lf 105015105904807) (lf 9371810764144247308312) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 954868682440998976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1062977062656868364) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159239) (lf 3383707) (lf 12282159239) (lf 12282159239)) (node (lf 12819292327) (lf 7822257243650597011486) (lf 12819292327) (lf 12819292327)) (node (lf 123159329734856) (lf 1004399485067329574) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577380159482921353264) (lf 9003083042754686468110) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 15369347237) (lf 107214061666350) (lf 15369347237) (lf 15369347237)) (node (lf 69823350956087) (lf 7822320299542938452008) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 7231862342004387381256) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 6567833615037838524454) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 8781695110963702595632) (lf 10134560903)) (node (lf 33538393350157) (lf 6862945483724127797272) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 9150593962542034059310) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1153011673150554124) (lf 15638241477) (lf 15638241477))) (node (node (lf 122889) (lf 3359063) (lf 9445831971600308535400) (lf 122889)) (node (lf 3288719405) (lf 9371900836136794882072) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 8265069198701746569292) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824868412175078228012) (lf 9445471634152094990350) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671579275) (lf 927848735823216664) (lf 10671579275) (lf 10671579275)) (node (lf 12282306713) (lf 7822338308443889827870) (lf 12282306713) (lf 12282306713)) (node (lf 9003002018649834406036) (lf 1153037514895786032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087124272316500) (lf 9445480653445977653284) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8486322024707362447522) (lf 1008913531397734458) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691405487) (lf 7379481350381815316524) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711701987074490430) (lf 8560226090190170095654) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187370119) (lf 3244331) (lf 9445804920315730313266) (lf 110511187370119)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 8265042165009354391606) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1153014971685486604) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457404407816) (lf 3211625) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 105564995961004) (lf 9150341752166807830558) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 8560081961807954444302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459926) (lf 918841536971112478) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638710399003) (lf 1144001175227432990) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023647) (lf 639585914816921608) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 8560090981101837107236) (lf 17114783987) (lf 17114783987))) (node (node (lf 11879653543) (lf 954873085252239432) (lf 11879653543) (lf 11879653543)) (node (lf 140200551833775) (lf 7600896322462261133356) (lf 140200551833775) (lf 140200551833775)) (node (lf 1827023) (lf 9445534681248343408648) (lf 1827023) (lf 1827023)) (node (lf 70927023841377) (lf 8707655929791062081578) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 90119) (lf 8658083937) (lf 855777391849996330) (lf 90119)) (node (lf 128104447402121) (lf 927853686511222860) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588751548574) (lf 8265006130714777223212) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345474257) (lf 1098953083654209544) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 756688309476966532) (lf 3162419) (lf 936856480001851452) (lf 756688309476966532)) (node (lf 26941189316623) (lf 7084333434206809341976) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 1008906380411404342) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 936845484885409804) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357227327522) (lf 6862963501421172195358) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1712209) (lf 936823495659749384) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 855761998687207438) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4362330137) (lf 89620801880094) (lf 4362330137) (lf 4362330137)) (node (lf 34638576115755) (lf 7527046293573482151976) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 74770817318920) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9372063017957968363702) (lf 936838887815741476) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1335435) (lf 141303956119745) (lf 9445669807928862441514) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 116561319788628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 565315) (lf 1008900882853265452) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9445777875628221857800) (lf 1990885) (lf 1990885))) (node (node (lf 5167489035) (lf 3522881) (lf 9445615775728450175038) (lf 5167489035)) (node (lf 91277957943850287122137102) (lf 8264979098121896673304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772278987) (lf 9150485886046581620800) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 1044939574134423564) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (node (lf 2007189) (lf 9150368773764572102686) (lf 2007189) (lf 2007189)) (node (lf 6510223433) (lf 1004407180038225934) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 8707800029585975410702) (lf 7315726417) (lf 7315726417))) (node (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 1423172670715281452) (lf 7084387486198430908456) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 8559928836122088685576) (lf 15101272265) (lf 15101272265)) (node (lf 17249018089) (lf 8781695104366632828964) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 8707718983484380266544) (lf 13221568645)) (node (lf 26941055131661) (lf 7379409281792660979736) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 792714901499052044) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198828687) (lf 3359055) (lf 8781695128555888640080) (lf 113811198828687)) (node (lf 131403384971407) (lf 7822338305145354944536) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 1116998269026631744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 1153052355081388044) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893321) (lf 3539327) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841255) (lf 7379562407478526738462) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 96762593771568) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 9445525680646158417940) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811084653856798556166) (lf 918841538581725238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 9371864816135868874792) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 9445471630853560107016) (lf 2056415) (lf 2056415)) (node (lf 70926889361469) (lf 9445525690541763067942) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 9445804919216218685488) (lf 13355835527)) (node (lf 59926403915789) (lf 9150341748868272947224) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 1144009971320455214) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1153012772662198284) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219407) (lf 3391835) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 9372062965723380514840) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 9372062994310682837068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 6494019603950962294798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14765211796) (lf 107212585271320) (lf 14765211796) (lf 14765211796)) (node (lf 2040001) (lf 8265069173412979130398) (lf 2040001) (lf 2040001)) (node (lf 974919) (lf 140751649374268) (lf 974919) (lf 974919)) (node (lf 16712114389) (lf 8560054952304818077732) (lf 16712114389) (lf 16712114389))) (node (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117047) (lf 9150368781461153497132) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 9445498652451324379144) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887615) (lf 8781695105466144456742) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548875) (lf 70926889590881) (lf 1062942977796046890) (lf 548875)) (node (lf 11342749833) (lf 1008918479804039244) (lf 11342749833) (lf 11342749833)) (node (lf 1581121) (lf 900814491796176940) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 8781505937789120135176) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900812294652502150) (lf 3359031) (lf 1062963868517138492) (lf 900812294652502150)) (node (lf 61026184060943) (lf 9150368770466037219352) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 9150449853951027707962) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032745) (lf 1098975073886666764) (lf 8121032745) (lf 8121032745))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16308953267) (lf 7600833264370896437278) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 116009482878988) (lf 5436465229) (lf 5436465229)) (node (lf 9372022478413690945710) (lf 1071934784022216718) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6510092319) (lf 837761900606865448) (lf 6510092319) (lf 6510092319)) (node (lf 105015911211163) (lf 774711503206318120) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 1044909887320064008) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943320) (lf 1153011673150750756) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1089541) (lf 141304291655872) (lf 9445831937515448074282) (lf 1089541)) (node (lf 129204361732267) (lf 123156242071648) (lf 129204361732267) (lf 129204361732267)) (node (lf 1613893) (lf 6863008546213539004462) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 738668406630367244) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3227973) (lf 9445669818923978719294) (lf 1171471)) (node (lf 131403519221931) (lf 7379562404179991855128) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388921925) (lf 918839885421969472) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020815994978472) (lf 936856480001851404) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 7084369466302363254814) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315529777) (lf 8707908115977032499214) (lf 7315529777) (lf 7315529777))) (node (node (lf 10773348923201055662114) (lf 878304193596047406) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1564735) (lf 7527136365566029725736) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 7674512142180183867400) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 9003083054849314373668) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 882795696851320965) (lf 3277077) (lf 8560172052492199690288) (lf 882795696851320965)) (node (lf 59926403964965) (lf 8264852997332330070040) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198343) (lf 8265060175009817395246) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 90163980304396) (lf 7315693637) (lf 7315693637))) (node (node (lf 927837191354310794) (lf 3490127) (lf 9445804936808404729936) (lf 927837191354310794)) (node (lf 131404458745999) (lf 9371864807339775852568) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501035) (lf 738668408241160206) (lf 8389501035) (lf 8389501035))) (node (node (lf 3959676955) (lf 878294296514854936) (lf 3959676955) (lf 3959676955)) (node (lf 1581239) (lf 8265006123018195828766) (lf 1581239) (lf 1581239)) (node (lf 102762974726248130400632900) (lf 1004407182319927344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338443943) (lf 1116999922186387510) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 9150593959243499175976) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 747672308961034248) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658288700) (lf 936839987327369254) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3326245) (lf 7674701316454277955634) (lf 1122313)) (node (lf 130303739125925) (lf 6715389545532692463640) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 9371783759039157452854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 855777391849848844) (lf 7449944167) (lf 7449944167))) (node (node (lf 401421) (lf 3408225) (lf 401421) (lf 401421)) (node (lf 532529) (lf 6715371534432717832222) (lf 532529) (lf 532529)) (node (lf 131405666967755) (lf 9150593983432754987092) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 8560054940210190172174) (lf 1957999) (lf 1957999))) (node (node (lf 1802388) (lf 878297595452440606) (lf 1802388) (lf 1802388)) (node (lf 16711688361) (lf 8265096195010743402526) (lf 16711688361) (lf 16711688361)) (node (lf 1777863) (lf 1062965524495695952) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 6567833613938326896676) (lf 8523817079) (lf 8523817079))) (node (node (lf 57727649128487) (lf 1008913531800387648) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309487) (lf 7084369473998944649260) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810645) (lf 7674638242969750470664) (lf 1810645) (lf 1810645)) (node (lf 9445881521099733975230) (lf 9445831935316424818726) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 7674701312056231444522) (lf 1204357)) (node (lf 15637815465) (lf 954876383787122766) (lf 15637815465) (lf 15637815465)) (node (lf 8657575997) (lf 7822347323339725979692) (lf 8657575997) (lf 8657575997)) (node (lf 876645) (lf 8560226073697495678984) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3522871) (lf 1071984262045827132) (lf 2885787659)) (node (lf 34637770743823) (lf 7084369463003828371480) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262138234951729288) (lf 9371864826031473524794) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 107756703416332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295408787) (lf 3228021) (lf 14295408787) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 774706005648179230) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 14160461836) (lf 6510223439) (lf 6510223439)) (node (lf 7449976881) (lf 8560145012202737745934) (lf 7449976881) (lf 7449976881))) (node (node (lf 794689) (lf 1008898686447255592) (lf 794689) (lf 794689)) (node (lf 1126004372998078634) (lf 8264925063722461151272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 6051171642093026263048) (lf 6510288921) (lf 6510288921)) (node (lf 13872528070710125199448) (lf 8781505953182282924068) (lf 13872528070710125199448) (lf 13872528070710125199448)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 936845484885508144) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1144050657881211000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681115943859833552900) (lf 819750798014988334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 78069352218636) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3375433) (lf 8781713133058793504830) (lf 43433863667727)) (node (lf 105015240155279) (lf 8265006119719660945432) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 9371873836529263165504) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1062963868517138444) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 12282388647) (lf 819742001921966110) (lf 12282388647) (lf 12282388647)) (node (lf 114912791199944) (lf 1044957720103157796) (lf 114912791199944) (lf 114912791199944)) (node (lf 8657707057) (lf 8781713106670514438158) (lf 8657707057) (lf 8657707057))) (node (node (lf 11611218085) (lf 954870335063883822) (lf 11611218085) (lf 11611218085)) (node (lf 69823350956091) (lf 864783495753891880) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 6567779555349635563528) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 765703200144965670) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 8781587024572645507120) (lf 2617368583)) (node (lf 33538393350181) (lf 6346436649659320827928) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 8265096203806836424750) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 1044925280483049484) (lf 6778560549) (lf 6778560549))) (node (node (lf 122893) (lf 3424597) (lf 9445795942803289505896) (lf 122893)) (node (lf 8781505959783715618958) (lf 8265096191712208519192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989769924) (lf 9150593976835685220424) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389500973) (lf 8560027918612425900046) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269899) (lf 878307490654584856) (lf 1269899) (lf 1269899)) (node (lf 12953510057) (lf 7822320294045380313118) (lf 12953510057) (lf 12953510057)) (node (lf 134704470204565) (lf 1062965522348212272) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 7674593222366639472676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100617059360903) (lf 918841538850160698) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216607263) (lf 1144006672785571880) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956932425629850) (lf 8781397851398063046664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 1153012772662378534) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40134926082057) (lf 3260711) (lf 8560226096787239862322) (lf 40134926082057)) (node (lf 129754184655018) (lf 7527046284777389129752) (lf 129754184655018) (lf 129754184655018)) (node (lf 128107132035271) (lf 9150449851752004452406) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1062942977795899404) (lf 16577798375) (lf 16577798375))) (node (node (lf 663561) (lf 3514795) (lf 663561) (lf 663561)) (node (lf 106114751766697) (lf 7527028273677414498334) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 9372063005305799114848) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 7010555459613533536270) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 105014032031887) (lf 864780749256523806) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 9371954882630858309662) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 1071984268823871592) (lf 2023635) (lf 2023635)) (node (lf 17114800375) (lf 8560081973902582349860) (lf 17114800375) (lf 17114800375))) (node (node (lf 57727112224777) (lf 1144019869408149568) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866543) (lf 819749698503360556) (lf 140200551866543) (lf 140200551866543)) (node (lf 1040479) (lf 9445525674049088651272) (lf 1040479) (lf 1040479)) (node (lf 2105473) (lf 7231916403891613597738) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 9445615764733333897258) (lf 1204359)) (node (lf 1400875) (lf 113262784905294) (lf 1400875) (lf 1400875)) (node (lf 141300197744817) (lf 9150539918246993887276) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 9445669789237164769288) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3350935) (lf 1099008059235991612) (lf 13624270987)) (node (lf 61027123585063) (lf 819738703387082776) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 9371954898024021098554) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 130849266171916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 12013838485) (lf 7084333437505344225310) (lf 12013838485) (lf 12013838485)) (node (lf 5436448841) (lf 950356287928270862) (lf 5436448841) (lf 5436448841)) (node (lf 8657952849) (lf 7674728318260832927758) (lf 8657952849) (lf 8657952849))) (node (node (lf 417827) (lf 107213659013160) (lf 417827) (lf 417827)) (node (lf 35738222026797) (lf 7084369471799921393704) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 639585917903945736) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283625) (lf 8707800041680603316260) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 1098975073886765104) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 6420178589958019465240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117111478853765) (lf 837765196524503086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1062927584632881164) (lf 1597603) (lf 1597603))) (node (node (lf 113811198697611) (lf 3375437) (lf 9003056050843736145988) (lf 113811198697611)) (node (lf 96218744414351) (lf 7822320290746845429784) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 9371900858127027437632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1153049056546455564) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292311) (lf 8264979101420431556638) (lf 12819292311) (lf 12819292311)) (node (lf 696403) (lf 1004407181648838694) (lf 696403) (lf 696403)) (node (lf 13577380159482652917808) (lf 9445831922122285285390) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356146207) (lf 8265042157312772997160) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 7674584199774221926408) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 792724797909237798) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 9445777897618454413360) (lf 11208302727)) (node (lf 59927477755949) (lf 7084306412609045069848) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 1008901982364893230) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 792724797103849484) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288457225) (lf 3424599) (lf 9003083094431732973676) (lf 3288457225)) (node (lf 3288719401) (lf 9150593950447406153752) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815684) (lf 8265096220299510841420) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307900154029) (lf 747675607495917582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12550660251) (lf 954870333587488792) (lf 12550660251) (lf 12550660251)) (node (lf 16711606441) (lf 8265060166213724373022) (lf 16711606441) (lf 16711606441)) (node (lf 9003002017000365523092) (lf 1153044111965552688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 6494019616045590200356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405471) (lf 7527055302971760164908) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 765686707470549000) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 8707800042780114944038) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261111943) (lf 3260715) (lf 936853181466918972) (lf 110512261111943)) (node (lf 26941189349415) (lf 9150359763266782461976) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 801737494051029004) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 105564995961000) (lf 756691607138664478) (lf 105564995961000) (lf 105564995961000)) (node (lf 8191291231262545068174) (lf 950356287525617672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 8707655914397899292686) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552459918) (lf 927848736225869854) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064487979) (lf 6715389554328785485864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 738665108095467528) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 8781451909986754379812) (lf 16577880247) (lf 16577880247))) (node (node (lf 97318121824393) (lf 1008916280780783688) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833759) (lf 8264979109117012951084) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 936823494652952584) (lf 2089183) (lf 2089183)) (node (lf 70927023841345) (lf 9002803834970951778346) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155655) (lf 8658083905) (lf 882798990016872490) (lf 155655)) (node (lf 11879653541) (lf 954875282128011340) (lf 11879653541) (lf 11879653541)) (node (lf 9371810785588751483038) (lf 9150449846254446313516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345441489) (lf 1152996279987961864) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900803497552822404) (lf 3195187) (lf 1062957271447273532) (lf 900803497552822404)) (node (lf 61026184060967) (lf 7600842268271616311320) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 9371954895824997842998) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274569) (lf 1044931877552914444) (lf 7047274569) (lf 7047274569))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 7084324430306089467934) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 1004417075240370184) (lf 44535523156041) (lf 44535523156041)) (node (lf 1076488969238724782) (lf 936826793187835918) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6509813785) (lf 107212987924510) (lf 6509813785) (lf 6509813785)) (node (lf 105015911276715) (lf 7822194198753371848744) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 855758700151930888) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1044925280483246116) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 141304291852512) (lf 9445777894319919530026) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1144030866671910996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163))) (node (node (lf 3020005381) (lf 3547567) (lf 8560226103384309628990) (lf 3020005381)) (node (lf 97318524510375) (lf 9150422813661565763608) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197963) (lf 7822338327135587500096) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1062953972912341004) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691192343) (lf 3187075) (lf 3691192343) (lf 3691192343)) (node (lf 16443023509) (lf 783713204902936606) (lf 16443023509) (lf 16443023509)) (node (lf 663625) (lf 950373880114577422) (lf 663625) (lf 663625)) (node (lf 7315726385) (lf 8781587005880947834894) (lf 7315726385) (lf 7315726385))) (node (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 11658900736126696767532) (lf 8264979106917989695528) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16711950553) (lf 8707502788712033533960) (lf 16711950553) (lf 16711950553)) (node (lf 16712016089) (lf 9445777891021384646692) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 8781505959779352690736) (lf 11074183301)) (node (lf 59926672416811) (lf 7526983234382605828120) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 9150449847353957941294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 81367887151116) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206178758790) (lf 3408207) (lf 9445777915210640457808) (lf 783713206178758790)) (node (lf 105015105872015) (lf 8265060162915189489688) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 9372062987713613070400) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1153055653616320524) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876937) (lf 136352529055779) (lf 10268876937) (lf 10268876937)) (node (lf 135801968418983) (lf 7527136360068471586846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 116010288382000) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1153002877057728532) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120682653817520134) (lf 927848737836482614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 8265069178910537269288) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 6272640657369000624136) (lf 1826971) (lf 1826971)) (node (lf 68727329366077) (lf 8560090982201348735014) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 9445831940813982957616) (lf 11208417415)) (node (lf 59927477723149) (lf 756688308603781144) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 792726996127137804) (lf 16443547813) (lf 16443547813))) (node (node (lf 106505) (lf 3440987) (lf 106505) (lf 106505)) (node (lf 401453) (lf 1143997876692549656) (lf 401453) (lf 401453)) (node (lf 100948774286038799349235726) (lf 1144026463994871884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833036972) (lf 765690006005432334) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 14765211796) (lf 1144021517937393688) (lf 14765211796) (lf 14765211796)) (node (lf 1384601) (lf 9150512888952648220702) (lf 1384601) (lf 1384601)) (node (lf 581655) (lf 140752454680636) (lf 581655) (lf 581655)) (node (lf 16443547861) (lf 8707628904894762926116) (lf 16443547861) (lf 16443547861))) (node (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691307167) (lf 783720901484331052) (lf 106115691307167) (lf 106115691307167)) (node (lf 15101305037) (lf 792708305234821128) (lf 15101305037) (lf 15101305037)) (node (lf 140204578824383) (lf 9445777892120896274470) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 548883) (lf 70926889590849) (lf 1071950177185005610) (lf 548883)) (node (lf 15637749925) (lf 1117004870861127756) (lf 15637749925) (lf 15637749925)) (node (lf 35738356260913) (lf 8265060173910305767468) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564942032) (lf 9445588724443871952904) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812294652502148) (lf 3408183) (lf 1071971067906097212) (lf 900812294652502148)) (node (lf 34637770743847) (lf 783709906368053272) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 9371810782835944980538) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 1153018270220419084) (lf 7047028777) (lf 7047028777))) (node (node (lf 1243039678253408260) (lf 3482023) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12550824083) (lf 7822194193255813709854) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 122606955347980) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976937) (lf 1098956382189092878) (lf 7449976937) (lf 7449976937))) (node (node (lf 532505) (lf 878304193193394216) (lf 532505) (lf 532505)) (node (lf 138001528610987) (lf 9371720700947792756776) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 1062924286097981448) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070710259515496) (lf 7674701308757696561188) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 872488965) (lf 1157564758855778496) (lf 9445534703238575964208) (lf 872488965)) (node (lf 102815948431499) (lf 123158389555296) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 7084369475098456277038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 747675606019325964) (lf 1892547) (lf 1892547))) (node (node (lf 3154370575) (lf 3260741) (lf 8707908142365311565886) (lf 3154370575)) (node (lf 105015240155303) (lf 7527136356769936703512) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 9371864829330008408128) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 1062957271447273484) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 7822239229252087496734) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085573321) (lf 1004399484933111844) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657903697) (lf 8781695092272004923406) (lf 8657903697) (lf 8657903697))) (node (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 7822284270745919422504) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711884953) (lf 6125057697579801018376) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 9445804912619148918820) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 3408153) (lf 9445615768031868780592) (lf 1105927)) (node (lf 33538124898317) (lf 9150296712871999160344) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893181639) (lf 9150512897748741242926) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 855774093314916364) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837191354310790) (lf 3539279) (lf 9445831958406169002064) (lf 927837191354310790)) (node (lf 7010555477762724118670) (lf 8265069170114444247064) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 9150503904843137646664) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742797) (lf 7010501416418004992014) (lf 7315742797) (lf 7315742797))) (node (node (lf 3959644179) (lf 878297595049787416) (lf 3959644179) (lf 3959644179)) (node (lf 1499305) (lf 9150449838557864919070) (lf 1499305) (lf 1499305)) (node (lf 102762089264516544363790356) (lf 1004417077924724784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 6567788577942053109796) (lf 2007157) (lf 2007157))) (node (node (lf 100616656707719) (lf 1144021519950659638) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638307647519) (lf 1008898683830009896) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 7010510420318724866056) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672121417788) (lf 1044926379994873894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2751668233) (lf 3162407) (lf 8707718984583891894322) (lf 2751668233)) (node (lf 130304007577765) (lf 6862963498122637312024) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 7527136373262611120182) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 882798990016725004) (lf 7047274535) (lf 7047274535))) (node (node (lf 663565) (lf 3440993) (lf 663565) (lf 663565)) (node (lf 97318524526761) (lf 6862945487022662680606) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858300559) (lf 9371954912317672259668) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 8781415869095107444750) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 819744752982736926) (lf 1302559) (lf 1302559)) (node (lf 16711688345) (lf 9371900839435329765406) (lf 16711688345) (lf 16711688345)) (node (lf 2023641) (lf 1153035862406750288) (lf 2023641) (lf 2023641)) (node (lf 8121147447) (lf 792723698397610020) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727112241161) (lf 1116999922857476160) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 7600878308063751618604) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 8560081958509419560968) (lf 1810637) (lf 1810637)) (node (lf 9445881521099197104318) (lf 6567833617236861780010) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 8658034785) (lf 8707718980185845383210) (lf 1335429)) (node (lf 128104984289417) (lf 1008919577168183374) (lf 128104984289417) (lf 128104984289417)) (node (lf 11806492703664705601584) (lf 9150512896649229615148) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 942181) (lf 8707800026287440527368) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3244349) (lf 1099005860212703292) (lf 2885804043)) (node (lf 61027123585067) (lf 7822239225953552613400) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 114354578489356) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 1466533) (lf 9371720695450234617886) (lf 1466533) (lf 1466533)) (node (lf 6510223439) (lf 14965768204) (lf 6510223439) (lf 6510223439)) (node (lf 8657952873) (lf 8707718964792682594318) (lf 8657952873) (lf 8657952873))) (node (node (lf 303139) (lf 1008913530189774888) (lf 303139) (lf 303139)) (node (lf 1126004372998078618) (lf 9150368779262130241576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 6124958618387998687240) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 9445588739837034741796) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 1044931877553012784) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 139651063988348) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 117111747322053) (lf 9371765740242601426990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 855761998686830604) (lf 1925283) (lf 1925283))) (node (node (lf 81605370723245044522893318) (lf 3408201) (lf 9003074061943710777406) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 9150449835259330035736) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 1071971067906097164) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 12282388631) (lf 9371765731446508404766) (lf 12282388631) (lf 12282388631)) (node (lf 123159329751244) (lf 1153037514090479652) (lf 123159329751244) (lf 123159329751244)) (node (lf 13577380159482921549904) (lf 9003074035555431710734) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 15369314469) (lf 1008913530592428078) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211759) (lf 9371810772940340330536) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608356753915930) (lf 738665109706276872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 8560054953404329705510) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 9445669811227397324848) (lf 2617434119)) (node (lf 26941055082509) (lf 6420223625954293252120) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165191) (lf 9150539919346505515054) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 1062939679260966924) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288457229) (lf 3473749) (lf 9003083092232709718120) (lf 3288457229)) (node (lf 8781505959233624260750) (lf 9150539907251877609496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697860) (lf 1008916276016054344) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315497005) (lf 8707601871202370748430) (lf 7315497005) (lf 7315497005))) (node (node (lf 1532059) (lf 900827138058944536) (lf 1532059) (lf 1532059)) (node (lf 12953510041) (lf 8265042151815214858270) (lf 12953510041) (lf 12953510041)) (node (lf 9003002018649834406084) (lf 1071972721602969648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300565) (lf 8560036937906308562980) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005338427527) (lf 927848738104918074) (lf 127005338427527) (lf 127005338427527)) (node (lf 96114251527134608856891438) (lf 6715398563727063498796) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 8560145025396877279270) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 9445669812326908952626) (lf 79791760605869319544422404)) (node (lf 129753983303844) (lf 7600833261072361553944) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912455614601) (lf 864791192335286326) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1071950177184858124) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219401) (lf 3162467) (lf 5436219401) (lf 5436219401)) (node (lf 864788446912544936) (lf 7822176178857304195102) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 131405532717199) (lf 1144037459111149664) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361574202983892762670) (lf 7231916388498450808846) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 105014031999119) (lf 878307491057238046) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399027) (lf 1116979577328959518) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 1071986467847127148) (lf 1728663) (lf 1728663)) (node (lf 16712130791) (lf 8707655926492527198244) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128457) (lf 1144021520621748288) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866527) (lf 9371765739143089799212) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 7674647250169005228040) (lf 778271) (lf 778271)) (node (lf 70927023841401) (lf 7674638261661448142890) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 8560226092389193351210) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1144027568137027662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 17248559281) (lf 954857687324721196) (lf 17248559281) (lf 17248559281)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3375425) (lf 1153051255569743932) (lf 11476885643)) (node (lf 61026049777679) (lf 9371765728147973521432) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 1116994970491748410) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 134148203708428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408773) (lf 3424633) (lf 14295408773) (lf 14295408773)) (node (lf 16443138213) (lf 7527055295275178770462) (lf 16443138213) (lf 16443138213)) (node (lf 6510223437) (lf 1004399483456716814) (lf 6510223437) (lf 6510223437)) (node (lf 8657952817) (lf 8781532962685419290638) (lf 8657952817) (lf 8657952817))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1351843) (lf 1351843)) (node (lf 68723839311931) (lf 8264961092519480180776) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 7010402333927667777544) (lf 14564368585) (lf 14564368585)) (node (lf 17249018101) (lf 8781587017975575740452) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 1153018270220517424) (lf 4630814725)) (node (lf 1417261) (lf 6715326495137909162008) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 9371783754641110941742) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1071934784021839884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3391821) (lf 9445777908613570691140) (lf 96217938911367)) (node (lf 131403384971431) (lf 8265042148516679974936) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 9150593972437638709312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1071986461069115404) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 16577454263) (lf 9150422816960100646942) (lf 16577454263) (lf 16577454263)) (node (lf 1745107) (lf 950373881725190182) (lf 1745107) (lf 1745107)) (node (lf 13577380158383141290032) (lf 6494019607249497178132) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 30239724216359) (lf 878304194132918326) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 9150485872852442087464) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 8560027915313891016712) (lf 2056413) (lf 2056413)) (node (lf 70926889558125) (lf 7010555472807673069606) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 8781713125362212110384) (lf 13355786375)) (node (lf 59926672416781) (lf 7379454317788934766616) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 9371954891426951331886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 91263491948556) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940873) (lf 3473751) (lf 9445804952201567518828) (lf 5435940873)) (node (lf 3288719401) (lf 1008889887736987672) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9371900864724097204300) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 7010510423617259749390) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550627475) (lf 1008913529116033048) (lf 12550627475) (lf 12550627475)) (node (lf 16711606425) (lf 9150503881753393463326) (lf 16711606425) (lf 16711606425)) (node (lf 729159) (lf 127557509644348) (lf 729159) (lf 729159)) (node (lf 13724936103172250566740) (lf 765702100633337892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8486322021408760414342) (lf 107214866972730) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 7600842279266732589100) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 7231889363602151653384) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985975) (lf 8781587019075087368230) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 110511187370117) (lf 3309867) (lf 1062953972912341052) (lf 110511187370117)) (node (lf 26941189349391) (lf 774702707113295896) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 96761050169356) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944616) (lf 9371702681051725103134) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452463) (lf 8781442890692871716878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552427150) (lf 954870333990141982) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064487963) (lf 6862963506918730334248) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023623) (lf 747672307484426248) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 9445534696641506197540) (lf 17114783975) (lf 17114783975))) (node (node (lf 128104984289447) (lf 1117002671837872200) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551768223) (lf 9150422824656682041388) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826975) (lf 1044909887320457224) (lf 1826975) (lf 1826975)) (node (lf 8658083961) (lf 9445525692740786323498) (lf 8658083961) (lf 8658083961)))))))
set_option maxRecDepth 524288 in
private def p30987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3824682c6b521c9340670a8ded22e60a0a44dc3350666069400d802301220c543168dfd03c20e04431892710ee1adc447cde1057a449a35bc19d1b7a09540cb822323261ad41bc91611c310cce0d2827b0666006c01181e10c5a0c52199c27b034a0ccc0f0801d00c60c546d1863304fe4642199c27b0c5619f411e8e1905023782141cded034a3744199827b050a447414382831b463864704809b0d8a0e1c11e43339bda0ccc49388631bfa0e060ce8dbd04aa0e0418d8e1a8a9306746de83d7806e362a1c0c1970ca606b2199cdd11bda0c040d2819d1b7a065c437887706660c6418d8dad1bfa386c12a83d7113637848ce838306f20e0470480570f8238742a48e190ce21ad48bf454988361f942018829059a1e946d18e150cde215a02bc19d1b7a065c01d81ab10d2240c48b86531a0a340489882230c32187435b81c3038a1d643ae80570ede152419785b7111e24bc472489ba2ee06746de81971bda37f412a803b0356219c48c883f1b16035c6d1809b047608f413c82c51c3219c40e2871b000a385432b918e87af06746de81971bda09546d6803b0356219c48c88971ba20dd48ce919b1bc10cce44d887710de06940ce8dbd032e0cac8c68333038219ac30c86711c12001402a8e191b4646841118de10d8a0b1404d823d06ea37f420783d70fa61c128d0c19d1b7a467e12b8d8aa33b21dc4378221043e186400281c4a3370dd41c38e09081e0e921d3c375033a36f40cb914d1bc20e1c7048dfd081e1f1c1d35199833a36f411f8241047637828cbc867232b246444b83a4a327065c120821ea32308f46f0518f833a36f401d823b047e362c05584ab0dc146360ce8dbd032e0cac19a8dd103ca070a8c5c7a10d4946260cb86490365461e03481dea30b012488651838446003430f51818d721b8a0afc16102be00aa8bfc19b10de21dc0e2800504451b6e70b87c70db545f631986e2a2f721ec41a8856a2f31ad470c51778d7e45da8b9c2bf22e545de36290e6a2eb19cc8ad51738e3638628b8c6630dc545be48c8896a2db05dc063516b833209ec0e181c5065a015470482c11b4545a636385d4a2cf1094328854b0869459626884c90ba9458e2e784d8a2c30b2470447a38cf2077c352806700d21e8c3cb8584833b362c0ce80ed1bd9457e0328584a2bb109c224515b8fca1c128acc6730d49455e4818916a2ab018c0ee515383b2076c00d862b0479244e4898222a2a3249c437514f838a01546d14835906a21ca8a6c6b30441452e37091498d761af42ea514790e224a443c514586fa37f2419c1f9033e0a9c8a281bd0c42188c41951458022004c0ee862b0471450e0ab8396a28344ec41e513f884e012c3348444a27b109c0258669088d44ee4938876a26f1afc371431f8d7e1b920cec31f033924064388929110d20ce0ee84dd803608e226bc4dd0b7a135a325d10902d50c7e89b8e110cd209bc70b8dfd1b1609a46f081b90d6608fc1908dad106637dc18f8e1b0c96386c3e38dad006a0254359823f1a0644ec36d80ab120221064748840a277109c2558445089244e62cf884b8bda156a419c035084e02540cd837d01fe089443b8833107a212c055810d0956151c22451379b1609a46f0809504de385c359819b1bfa08fc32684b9007244dc6fb837d044a244e4898876a26f00e4212831d063e36b470d854b015610d4894c83f115b24644564913906644a20cec207033e44cc7088913002600b40238dad062e0c8c6fb8e1b1bfa067407f87430a9604344258833110a0c1c1ba837d06ee378470482a9046944d604a82530155244e10391331c22067c0de8321062e0c8c31186410cc636b46fb8e1b1bfa385c07f854b033a1d0c3e3875d122620cc442830706ea0df41bb8de11c120aa411b5133833e012c33481bca26302546c5512f9232219a896c64f007606ca895c6c9014208ea894c83d0155449e6c580d71b451bae2f2859d0c151b9e37386230dd5215e0cd805505220712067c93b10ad0336066801b019d332e29385230a32332a86ed12721ba434c38890daa24f437486b512580a619bc0e2512397161a3c60550dda1ba1c8c38790e2a1bb437438b90e0a2430694884802b0206059288dc6a30416195c13b4af382aa248e05085d49177026c35f823c9073247c49088a2906f446c579868d16b1159e4918925106e20e445d885508d6159c0a0511f921e22ea88ecdd11bda09f46f0511b8d1e1a2c57d46ad8d5a188435551198bf214fc2ce85849b7f07b40f28dbea22f05440bc5115857e4442889c48108e21612888c6c50e0d1ee63dd87b90c7d443e0ad802a893319bc0e34493893215b4249510d884e15543328448a2171f8c41746458c8a1e2c34946c384f602bc88546c18d861b042ea510b947a02cc524510982a60554015510791da441649788d2a207056c0515101925e23b225ec49d097943fe2538502a1fb17f42c287df0ba9233641c88cca1f717ec227849f0a5613f287cc44f0bf214bc27e50f78f6e1fba385c6c504791c26385862b0e110e5611a823902ae1b1c36485d487270e542e98392a1eb04cc0ac8180a1e70b2c0f050f182ba05ea877c59b0f2143b638c8713212543ae0c48b70a1d305440bd50e79c32385c38a8deca1cb066c14b8379044139460cb81ae9b7736ec01b80311b1136ee728802f1b75) (ReplayFast.packedGroup 6 0xdd4027819d1b7a065c373823f04d637f41cc8de11b1600dc04a86ab0c8a089435786b51c321b3c70a844910ce246444b83a90dc2188432f87051c361f9419946db85fa013a367c6570dc11aae0ce8dbd006e013c20c887b1232219c2248e15042a0bf415a80d51b451a4e8a888628c8b06746de819704f60adc8bc822089331a943d08e1b0ca606ca224c19d231236f2219c19703650e9e0d982f790ce246444b83a8829f07a46e8410584f60a3c6e881fb03b103f60fd81de80af19bc3494009833a36f46fe8009004709846c5400d80aa0722004c057033a36f40cb831b1c36194c18c8dad007606cc43588e9116221a4481884d10ce246441f88ff10c6249c43b8dfd034a340c6838d8b0012053c6e8802303d2385417b8315002a00a407e8105021a151c2a58e11001a196c2239113070719d431f400d8c460034255844885ef06746de831b1c36194c18c8dad0076340c6838353066e0ce4356845b22260e9a0a7c04f034a0cd418a801d03b20acc15782a71c3238246828de08047362c00483191b5a015c0ce8dbd032e0c6c70d8653007606cc431892710de013c0d28d07029e0bdc1c1866b0cde19c470a8e19055a444411e84a70046026c27e8315089e0d4c3554383834a06746de8197070608f4011809b062a368c1958055038d0e0e0ce8dbd032e09ec155914e85ef362c43b886f1bfa06746de81971bc2025417b8223233a18641bc88571c12368c186c419056a0bf217bcde104f60a3c704841905f9053e6c58009063236b46fe8057033a36f40cb831b1c36194c01d81b310d2240c42688671232225c41f88ff10c6249c43b886f009e1abc00684ab029e0c346f0822304f60a4c1478e191c121ae420c827705ed0c3635f8e170f8e0eac20682ff045a0bf20a7c6350c4606746de803b034a065c002800b012a04346f085470a961b147088e19089219c400a81c706560c52006c6af033a36f432980ab012a378435f86da80130c646d68dfd00ae06746de81970636386c329803b036621a4481884d10ce246441f8865125223ec431892711ee013c0d281e3042a07ec1a78e151ba20c543378015005203f408685470a96384400486230d5e112422384ab08b602ac349800d0ea2187a004c54b1c22151c337819d1b7a065c329803b0366219c48c883f10ca24a447d8863124e21bc18680ab0956112422186210cc2116c70b86930c8a1f1c3a880091c39015e0ce8dbd032e0c6c70d8653063236b401d81b310ce246441f8dfd009e189431686330e82211402b81e3042a07ec70a8dd10f1638740a787a2861b06746de81970122001404a81c51bc209ec11e414f833a36f432987c71b1600260ce8dbd032e00ec0d9886712321c3c70c866f112e20fc431892711ee21bc1d483ab029e0024002861f0d9e02aa0a7c66f033a36f40cb8499038a0ebc13d915b1c11015e02783191b5a37f418d8e1b108a06746de81970ca600ec0d988691206245c2198e150f16387420f80571c2e0bfc17e8277055a1c3c70c410b88a600aa02bcd8b063236b418d8e1b033a36f40cb8653007606cc4348903122e1d040278dfd109a189431988450f0e0c344338919086638543c58e1d083e0dcc09f889b0eba152c70885470c7218b444b883f10c6249c43b886f060206941d4810b0016053c05584ab0dca112417e826b002209ec6f081df07060de46e881e900ad226e0ce8dbd00761d5408748458e8218cc312819d1b7a065c329803b036621a4481891710ce246441f87590f8e1e8e70b86e10dc612ac1358d8b1bc21ade04a80aa88671d043168625033a36f432986a50f0e1e943ac83338f823872027c1a5033a36f40cb8d031a0e37b402781e303ca07cc6e88e15066a19e40ef801b003a01a40338333062a0c6418d86250c661d246d68e1b2332161401d865303661e9c43586a911d2116c88988b1074f38441c0c4250a9610ca199cded033a36f402781e51ba2078c19a81a503e6385433c81df00c6368c01081db04f6065c1ba831106320c6c6d68dfd1c3600ec329833304aa37840d9823310c6219c31f89271232195c43b8897074e385a199c1970482025c10f887b0507246443381b2809f37b4141804f06ea1adc13d87a31bc20e04872819d1b7a19f433c8e191c2a192419947a39bda0a0c02786b7066a06946818d07057e3864873871b0e3e385470e865704061e8a35bc335034a0e0488e4333833a36f40cb824105021ad4199822087030dd40ce8dbd00c6368c6fe838110c6219c493891910ee225c35b8de104fe025c8c946b7833a36f412a919a866721ec48c88670359013e14183351bda06940ce8dbd032e0ccc44d86b71a02466411e8de1226218b43a0874703c2076c70d804f00c6080c3298da31c2a0d8404b81ad1bfa218c4938877108a23dc8c990f306f2386470484010e0e05bc26f80b6a263069419a8315003a44760ec81e1040619f48984d01834a18ac31981e1003a0c5235bcded05060cd419981a51a06341c8b0911d003a01a4033806303960c546d186250e9237f42c2838110c6249c43b86b71bc234043d386a4a2c337b4141867d0cf244c670c871b1c291ade04b86b6a23b37b41418335066606940ef82031a023784872d0e51bf943ce35a866d230543960ce8dbd04820cd40d2838110c6249c43b86b7012e368c87982c71c32)) (q (ReplayFast.packedGroup 6 0x6ba01dc6810cfe1612007c6c50e0900363db800b8f021fb2003c1a10d02461a001c19d1b7a00346f6919f001e00346f6827b001237dc0ce8dbd032e001c6e880031c2a07cc2248863124e21dc442803b060e002c8c9888e807700346f6819d1b7a000c70a81f30892218c4938877000e3744007827b032e1874110888e800706746de81970362000c320865b036600fc70840038362003c01d8dad009e00246fb819d1b7a065c0e18307000606cc32981c0838700246fb874303830c9470d404f801a37b40278e091bfa103c0079195111100ee0d880071ba2080c33c819d1b7a065c01d84988363013c704800d1bda37f4207800f232d06a649288f510a9001e0068ded033a36f40f280091bee013c704832d001e09ec0cb844910c6249c43788850382001c18140fd8cae1a92007c04f1c1200246fb83851bc2003c15e800d224e37b2007c04f1c1200246fb83851bc200346f6827b033a36f40cb8dd1065a07940078da3058a386433881c310de249c4318d8b033a36f40f282570891003e0068ded033a36f46e881e5001237dc0278e09065a09ec0cb8055038221bc493886323421122006c04f1c1200246fb8283001237dc0068e1b0e8606746de865304f6065c6818d07036237840d48dd103420acc15883d71c32368c04b822710f62464433888911f20c14183832b0006003c0d9861f049a19ac3368e1701fa38543d1806900ce1e6c3d38584835306c46f080091bee003470d8743033a36f40278e0904f6065c19683051116240c43a887d03a6368c15c8e190d6a19c40d441d3812e01540e98226836300246fb800d1c361d0c0ce8dbd009e382413d819705560a9c1568da31ba2386419680550ce20c1448081c8801b06746de81b1001a19043278e170a9209ac89b4549836200340278e09001237dc0ce8dbd1bc20e143098da30562374430b832d10f624642a44617809e38240048df7070a06746de81b104f6065c44c82208a93185c0cb85488c27013c309819d1b7a06c400686491c2a193c70b80ad05ae1e843d1461383620034309804f1c1209ec0048df7033a36f40cb82ad05660ae46f08dd11b460e141968055012e07248a382268363013c704827b001237dc0ce8dbd032e1abc30c83d71ba20cb430d8e19055a0ae40d88de11b46385c1c28055012e197c0e48871125221e410f8741847e1b8a30dc0091bee013c704828304f606746de819707ae374430c80091bee013c704832d0d6a37841558da300aa07244388929110e187418243d7854e0acc8bc8de0801b013c704827b001237dc0ce8dbd032e003430d832d1ba20a9c15982b11bc238646d183850cda025c70a82270f4221ec3d189191c2e219c12683d68c3719ac0278e0904f600246fb819d1b7a065c30d8e19055a0acc15c8de11ba2368c1c2866f00aa025c70a82270cb221ec48c88730382078c8c5461b8c36013c704827b001237dc0ce8dbd032e19c46e882a7056237846d18385012e089c43d89190a93222418241b1809e382413d80091bee06746de8197055a0acc15c8de11ba2368c0d8832d00aa21ec41a81c885070ddc6fe41b1832e0e14126914c8047065c0d8400d8a9206746de8dfd004600246fb819d1b7a013c704837704f6065c0d98863124e21bc43b8221050637846e882ab065a00346d141a983920014113404f833a36f40278de1113206a2027c04f033a36f415482bb1bda07946e841a9809e06746de81970352246443d88fb1bda07946e882c9058e1d021ebc19d1b7a065c48941a98352219c1eb4913864a44b46d643d7833a36f40cb83d6835322240048df7033a36f40cb8617035236b407f9145060d06a60ce8dbd0ca6386c32a8e11009e06a430a827b032e012488684ab1b160254489404f833a36f40cb804f1ba20abc15d82c9058e37b46f08e191b46090436d887b1232219c224404f9a02245c6f0819d1b7a112432288631b46249c166804f1c31340648b8de1033a22646de4917801237dc0ce8dbd05520b0c6f68e190ce245ac437892710c6467c22448ff813e175247dc2b722f206746de819704f60ad411180971b450a0e13d82a705063782458d16f10cd226e2d5858489bb19f436284dd03c122661258d8a908b17bc26a47a38cae19e40ff86a487af0f5c0d9404f8d6a013a3aec6b904ed1d4640583aa8e8338646d186db8d6a0a6404b82228d570ac433c81ff22a911260ce8dbd032e1122322c0550522065c32281c50c2618640d68105071519160cb886f10e2249c494886310f206b430a838a889315240d543a780c216121c8c90311310e2e04b82910445013e149867122fd00260048309009d0cce04d8448850706746de8249032e341410f8e19012e0ae46d141d38c320722027c19d1b7a013c70b81d304c637f20e9cdfd033a36f46c58037009e385c18d8e1b0ca600241ba81970f8e0e9a082d13b10c5013e004804f02ae0a0a027c00906ea013c0d2819d1b7a065c35d87b707220e2c6fe8de11c120c6418d82491b5a386c01d86530366218c4338927123221dc44b8d051c32362c322821f074a09ec1478105081a1b6c38281d31ba10a0e02781a5033a36f46818d07066612ac8b28e111b16195401f8645050606746de82611bf90a0e0ce8dbd032e02ac141883e8c8b024404a80931bc2368c13586bf08930aac11c43338012) (ReplayFast.packedGroup 6 0x111a3a6c5430e99041e2a28106837b067c0de41df8342077a0f0c1a103c108d60d182348c1f17e4307460b8bf2182a304c5f90c1107760d081dc83b706840ed41d9834207622aec53f0ab9156629f8558895310ac2544443884e110a222c427088913f62fd84fc8c2317e430844598852116211ec1a3047908de0d182368477068c11d4239834608e227fc5fb09fd13ee2fd84fa8a0317ec28045038bf6140a3f9c5fd0fe51fae2fe87ea8fdf17f43f74dbd833a36f248bc0091bed0c560d2831482ff17fc0bf41798bfe05e20bdc5ff02f51fb62fe87ec8fe317f43f8490b8b4a242a3bdc77b122d1aae0d086aaa257068c895483384d220ca87ac5ff21e929c65389196a35f17a4306c5f90b4a1832583c5f90b4e1832538c5e914e2060c43b8b06a35b004c06451ab82a246a609c83f9030317fc0c051a7875a43a62ff90e88ab716842f6853f0242156a8d2c5bf02cd11a62178468a34717bc0b251a18a3e1b4c865455b8eca156a8cfc15102c946760ae83f302fb17fc0be519ba2d61e428ccc5fd233122161fe88848cb319643b4862d0d49466609c83fd21d10cc60938330844f1dfc1135197980a064453851918bf6113c2c2490b8bf2464245cc90b1171465649a88c391ea230a46cc8d91269103e20788bea327197435351918bce14c4305518f8ede1e428c6c5e7231714b426948399072105a8c3c9211171460e3c9891b127324ec2fa89390fad45fe3d885f5078e1dc43eb51798a8a16128bbc76f0f25002e2ff83fd001545ce24f84d88a9f14f42a7516f8bf218328adc42f217d44e6226846aa26f1cfc48f890b9242242a878c6570c7d00362fe800c97db1dac3b7858502622fb2429d11f10a5236647a88d89bab01940654dc39c42370c0f48dd4918b24ec4624e198ce61c0a70bc06f00e629ca433c1a310cd2e061e88b809ba32154483490d921e24320d9c3f70bfa06ca6d6cde91f7e079c7b84d078bfe43c2453c6ef0e79220e4538882970306fc198492d970224b2450c61711412e3e48c87908247048c6e84b8d893e17525c5c5d109b52e2629f85ed024244da5c3c5e111a52e06497891c91a71eb43b6853d0b1a1d544694b7d9c2e1e32574c5bf0b820e5a52ac53d0eaa1542196c5ff065900361f8800c911f13d406648858b8216e44424307911e2ba452a830716fa0d5c5c048d38aa2234c46c892f11ea247449e89350f1a1f5438787c896fb223c6d64919a20a2472447c307110e2e0448c888f171217a48b7488f860e221c44741c18eda0702437c53f22710c1e1838ae910de29560c18a5491a317a40b4488d8f5a19aa437c86f171217a48b9487992762232437c30715d2061c52a811902da0c1c574818714aa17044374307860e17fc43c8b8f170a15c44688b890bd2208c30648d1860e21e45c78b85025a386243cc879229e2e2243cce19171a17746838b8b0b261eb42fa85ff22b62df43b7812d21d20eb43eb893912762344475860302a221e45c3866d8bda19b243ccb8d0bba341c5c5875510f11bee37d9160a2e704640b6516f82a21e8a8b5c8551235236e49d88db0ad145863bd877f0c7d456e6838b8b10162e328a7c5e910ed45162fe8b8507d6160c3f6484b8a7e212a89bc5a30ab5439638d8792914b229c4524b7f8212059a183cb811b5a44dc5be8d0717162e043b785ff111e2e242f49145031e29542d4812d21d2182c1d68b8d10520bb48938b7f073e105c45088a3125e2484496891f21ca222c3c885e30b2e0c1a872cd0717161d3c3aa90e4a29b2504465c90f119545164478b890bd217fc5c0860d0b52246289bcd07171620645c051318d161b4c84951278bfe0fdc878511d8b2e44363458792911317d41ea8888910f054444351018b22149430150f38a861752873c6790d4d43965c3808f8a7e023a70dd10902d138660c88a548c3b17e42d3861c9c2f15942354e118bfe38422bdc57b0b0638461ee90f090c3229c4304d0786ca341a448c9211121214649088508eef1b4c87047738eee1dcc31f4dd1822a00aa6d6c18915d1341e5c0836b1233063c52a491592720bb449d889f082d1d663ac889712322452680c5fd07d61fb42e9817a970b17f41f590e897071ed43d9863e922f150c3d9874c92270a6481d49018bfa1edc1fb87f291f714fc2f5855a91f314fc2ad48f38cae1b8a2abc53f0aad235647a88f2811f046c2ad408d811a004404748998ce6195c35347638df61bfc31f47618ec21d8c31f489586120e4a447c1951701222e3d7839f0f99222637887d890f3162429e8551021221e2443c5ff07c6221609c817a90f305440b385ef0a422e1243bc15102d121d62f4816690e7229c44a486f8232058a182c30511a515262fc85a70a91219e35f823890bf23ac42ac93b1271213e2fa877107761f5a3d1c11902cd1bae08481628cdb046c0b3466b8bea1dc41e987d68223045c088802a8c3b17a4306461b889e125a30bc92f1259184e46a87cd124224c22a4c5e9104a183224cc46d0893234c207c92f116d0f5e49088d4865b0fbc09c90f0860f2e0c2988b84838317d43d687fd03821f5c4968305925e24f2181c8d3125e213a141c7b70eea17f441083df0fd9089e33987ea8407440449641d391ea217a0e1c8f311ea24920e0c7fd0f5a1f320d9c12d21e106c62fc86ea835f056c0bd404f807e))) (q (q (ReplayFast.packedGroup 6 0x15bc2b88d0091c323843c951dd8b8216fc1f591dd25330fac3f6529787ce05fa2b4c5f3089a15a294ac7af0da61f3a949c0c502f9474e8e98172a523055c0b351bf8bbe10bc8df528f83222942946c76f24a14a2e897883ea5131b643e75285a50a4a2c9448ff104c2399a945c24104ae095473552898492092c73f5285a50a3dbc725824f1eb94a169428e4904b63d7a943c249049a40e2942c2450486393209ec10102793ff681e8e8d049e3ff2941c7ff0de242ea940cae103062dd293dc59324f549fe024915ca4fb1dc454d52498ffe492242fc7db10be17c293dc58d0b362b5223ac48708ea161293cc6770cea161293bcad70b2a33b293ad26916dd49ce5998183153522c629584d4875706b445883aaa4e31764937c529127324e42f8526d9532060c598526b967a060c552454f885e153a934c18315b5499e1798238a3371eb48cd87d6a4cb23542f852638f22070e0e185f0a4c31db43b78a9ea4bf1db43b78c86a4bb4974527818b15b949760c8925b83062dc292ccc5b07a2320a92bcae303062dda92ac2290731494e2f7816890e721cc4a252518b1a493e3aa85e123d146962e991a4a49b43bc925d16b22fd49268cd917ea48f055c913523ba476123a49cc93911d549163aa8790a383162c8e044b18962238a921c6f10fb5490617186f10e7948fe04d802a9153187c454523d8d7e45c28e9d1d309d548ee022915ca47310ac2ea523787d21c043f852358ce62e0a919c583030148c61e591d0a437205c90d522f8eda1e42916c6b90c7d48ae1f487eca453055c914464b8026192a914c309244f1edc1cb522585661c1a911c68d0f2948861198398a43f17bc2ea521d9016309290dc811185148662199217916621b290ad04f0a963d12909c7f523dd48462d491eea41f1bf437c863ea41b056c05d8178a3df17a48b7407fa3de01fa5f6c7ad17da482e49587c8a37f15348df84c2897b177c25e91bf0a9948263d788e280ff01fc2f4816c924b239c3c948e191c22492903c14b02cd29c625184da80ff01fc538811b0bda05b2902c7b70fe5480e22784faa40316d426051ff858a44428fec49d11c547c62e884d89813113449d4c07888e198426c4c058302300e05c80bf0055192e2f7864a98031dd43f5407f980a01fc6008c030bb216246048811220223bc47391f1180e1a2c3aa8794a3f717bc8cf51f989d6037439e51f78ee246da8fac69d0c7d268624f8502933f19a48ae46eb825a44522bec8cb11e101fe6028c030b1214a42ec91f1180e205c2f888ed14e216b44cf89a118121d542be807f00f6442437551f3889e14da8f8c36b14e12fb642a88c50f5a1bbc3ea856509d515f63aa85d90b1229c42f8910711de042447381490aee15f42c08bed0f2147be08c8a70a3db10b43a78556a3d715fc28151d987fa05ea225c44b23b1126621785df0932153a8f4cb8f0aa1479e0908164a3cb04842ac51e38242449246cc8d90f9147862fa81270ee223844a187d48dd74414375446d88da25028efc0c1222947762c1817a8dd717843758550a3b70c940b347838b9e136a0e8c1d10f061a0a8ecc06d0929473640587ad0eda47328ebc3f723ab1edc3f651d3919621728e8c6f10fb1473e3d687d4a39b1bbc3ea51cb808a135a48fc5b50fa915a62b4911f08d51b062ce891e88db232c274444982ba060209ac46d08921532083c135020d13de36084f70951472637980b31e4d2df63458b7ca38f197c37151c589421752487c13b121d470e3d687c8a38310bc2a784bb237f230446b48cd919a24428dec1210ed1103e233840f097546ee099802aa3731db48dbc7ad0fad46d6369873a861715c488a41078616041a8d9c49f09f5454e2f4860aa25b048489651078bb220343aa85f1220e1542896c151224b17b40b2511b8266041a886c817221936fe3c087ec970f36fc3c64b8191ce2e045c3842d0e9e15726dfc56508cd2e1e34588170f292e068c388e70d16205c23385650f2524ee24e84e4925f1bc41e887da9253131c2ea492780be1612490c65f0cc21ea42bf848e923f1794304490f826a00aa482d11b0d591b9635c86e491a71ffc46945678b32159a1cac1a30729240e3b88b8091fb1ffc5c3404f8caa013a47bc1a322a50e2e0cc838a89bb068c26e48f583d636fa474c1ef2249180e0cb912c838b06640e241c983320722111c19b0445087e0cd821e844b066c112422183360882218c425086110d62128434835b065c0d644e78be6139a2a8c53d0aa1153629e854c8be317c430147d78bea1f5a0b9c5f702e51f662fa87d88fab17d43ea47dd8bea1f72275c5f309d513962f984e489d317cc27441ab832e06aa470c8f511c122ae49488aa90cb24a443248c1921e230246ec92111b9239e490891e91bf24bc46f48bf925e22fa471c93b11c5227644e890491cb227447e48b3913a22ca423c8e9108d20ee474883a909b240c426461f924e23dc30f45b791ce16da471c8e30b6d237e47285b68ad3237c2b448dd91ba15a2470c8e10ad146c633781c78332071a880c5f12201465e0a89167825a05ea3edc5f50fb543be3b790ee844f17f411341af8bfe06ba8aac03d22cd1b6e0cd86da8667068c19951178342455288ac5ff222d22ee0d188baa1ff19f488a50f78bfa43da6fbc5fb21fd1c2e0d1870a8883109c2204447884e) (ReplayFast.packedGroup 6 0x370c0f781f51eb14e6e2f3916ea733109c2ac4f758c5e18d4381802702de008406486270d463dd29cbc7bd0ba93e9631386350dc23d5e213842b0c5e17bc0b1816909aa174c9cb8549121614b47d2882322de15bc7ab4fa5830604647d24f75946628dc50e8a010d163dd246cc75511b14e5e0b181191fc94e5611e8270a727109c21584daa723020c980538fa186414438a90c4a5eb1c14281522b841206f27f2c18b0306257a7d2c62f0c6a1c0c013816f0042032431386a312ce38844ad8f758dde02c47974f57a4561faa710c9630d16255a4dec6f30dde26f26e9ce211fca079c7d24daf8bb64bd247acdaf1eea23d47ab81f11ba54c0621384290b5a125297fd30125fd4e369648c00a713069c970826325f50e361c685d4a7071e049c145598b4615627e1cfc31036202451a4fc393de20044fb4f759b5e37bc7ba81e71f854e0631f937d2702204440e9388a717174c0b4538994660d944f95387830e25929c2c5af0a8210a43bc9383826216129c0c63f270227b44098a2ea70318fc9be836514554dfe1ed8420a6fb205c4058a2e9407284c501842f144d22e6288913911721cfa9bdd3030dc21aec3f553798b1217c246cc5e111b215428dac523236915562aa8446909f1ff4427537787ea47528fac69723e91f4617393768f971f2c2d987d0a6ef1b5439d51078b26441a990c09b0d8a4c82925c59b249645da9bacbb3175e1d545da5373874249aa9a8d351100a1ffc62d5371863a0e5a5b4c0b316d14dbe0d281a307354db63a6863e91d30664474536b8d26008a67fc05d010933ee67d8cfea6d3068c11d8635005530ae612880918554d9e32e821126cb010c0de535d840a4d7241dc83b10d54d8e10b82fe9a6b17f42fc882c9a13171c2e2925499f733ec68481f11a6933ee0f98cfa9aa719f40ef4d2f8c5e075c0154cff9a5e33fc0fa8d5285a7017402c82d2a6c32d2c2178b4485430a845a9535f879a319a082c10508654d7633c935b80ba077a9acc6b3044533ee0fb8cfaa6af33040c58b50a6ab1bbc62853538cfa076a9a8cc63102e317a9a7c06303b1323e1ea8c8ea69b0f041e98c2e9ad320543fe8c5e9ab331143fd8c4a9a9b01740ee4d2580ba076257fc67903b90a2e1458aff079e2e8a145c3d507a22bb2144c693268103461448d2505160342692cd251a990a266948d69051235629a5c3c107760ed45955349879a2eda99dc3b515fd34f61e983c7167134ee029933a85430f1464740d184f60a8414e8d1f01a234ea692c27b051a0a1c69280d11a794d1e33e81dca68b2074403881319ed071e02981c6a6871ad4111534180aa0a7c99d4bab87822eaa99fc6730bf617f499ec6b90e054cee33881c4a6731b7431f53378cde071299ac09b0e152be69998af9032228e2999c18b0306298a998c11902c54cbe33e9116a65b00dc0d54105820a088a995c5c70b7205a2068c5fb0bfe026c03180d0a65316ac2d7808aa64f00c472853258d7e09ac1995323806e3942990c2c504714c7e226850f09cd4c760c3818d1565281e5048a0700554c6e3b687ff0fa948ae31a92c924561c0a981c6b90dc1468640891a08287016c0a19302a63302ec88151b98fee46e298bc4850cb6011422351bf8b1646fa98ac6570cbe1ea2989c5910a1e17c2988c5910bba17c2918c7b124614c3e28a86ef0abe1f542b085650be215f4272455f9282250c46588d509ca157c2f8530d9cfe3dbc1329038a617011432d8485088905b63b6816ca6130ab411c455982361562983c997260b06444a64f4d921a23c26e4c45b0d4536ce13883069b5f36cc0f981ed03ee36ba6d9cdb303ea07a46e44db39e9a36ca891cf7904c23a3a7e3c3070d1a448a6e5cfc703ea07a46e54fc79f8e079c6fc53038082022a980d3011f0a092c74b5301849e092472952ffa01239c41308f62a5fb040c18a52e1a5fa4b84735824d1c994b8612992e0a5fb3a6c7c4824b20194bee97d824f04c23d9a97dce750492395a97cc25321194bde17881daa5eb164c28f92e8a5e707a40f68f6e93fb28ac34589fca5e31a140108019084e266404284950d16264a977c01f00424582976d00504963a4a975c98325d3205c93152e7857e076a972c52d0c114aa6750824b202549ae935819125514b8e7c28e9704ae40d2970c2651ebd4b7e0cf81a31ed54b7615692d8a5b7070c3c952d98d8a08da7a6c1ef1e994b5e2f2859d22dd4b5633a8784a4fb1f4c930927ca5a71fbc3f8877f17054b2e2c08133026e4b2c27e52d18bb617c2967c5db0a3e17c2966c0c1259702ec01552c98c5e18d438352c78c461c1a962c5ed0aad4b0e0ab8168a57b178c95e52c18b6a139295fc17f0ba2160428152bd8f5a1b4c2ce85e522de1fd40d88505093a473449e88bf0c2e12ec8f687c8a57716fc2e0839882db1e448b587d4823f17b408f816ca21f4a9c0bf817d026e443a95cd1610fe1058e0b185c102d94ade5c186fb8fda1bec3f752018f9202a490052b5a0ae03a475c52b391ca21b2958c3dd08414abe0ae817ca55b15c42c08494a5571924728869303894aa60c58a40a54f0564099817aa42f485c218511b82b2446a952c3dd02f94a8e3c8892d0fa115ee3db857b0fd94a8627a8536a53f1274274529d84520e4a94dc5cf0fdd46ee09b91ba9a03208c68052498ede4922680d1dd22de)) (q (ReplayFast.packedGroup 6 0xbac346888d1ba21cfa5c7cb8f12654cce47e8755284a49a60c18ad4a4bf508c33085d50f761b8248cc1d5069523f60b1942512322e9c47e4aab86320e6a47ec32506c217a43c388fd1046183435690db03064eaa47ec5e302121b4c55585f70eda1eb447e8a07079a1e442cd8aa295571b4c0848aaa94ab163452a4ba78bd24b0a555caab0f5e23649344919a84a058c36981090bc61e1c1b0942726661ebc48c925f21c2209c20d8ba6a4bf178c0b18109284a0d8436993330f5e2464255925f192f0f7c5d3c319248d246693d8c97154a2e9c52a891922194cce46c87c915aa2f2449888e72219497e3c38827266650bc1d683d9140e497c9288ceea85f055c373842102d209ac95d542d8f5e2362a15c657283a03f2a14c1570f6e0e62a13c32502c550960908162a847198435e86e0a8431afc370541f8cae1a8ca0ec62b0dc1506e05884e6a83301640424a078f5a281a5d1c76f0eda2e8aa0bc26f0dcd505634690d49557060c555541385c62a2aa08c7810fe1482e3d789712415281e50391b8a66705bc93593330f5e1a349ec87c8a81f189431986e0a81b0e8455249718bee25c23edc58d0b2e334a2afc49d0a121bd42af87daa817114c24b54098d7e08daa03c50925a1501693d8a5515a91e469e78790a807500c1e683d51875500e64e83c918bd500622b8502a7ff17b42ea53fd84520b429fdc09b05a94fe6061802aa7ef0f7c87b53f58ba2059a9f9c56309cd4fc61e58938a7db1ebc9f6410782a6041a9f7c19114954fb61d09288a7d71d5490051c38eaa1b648e14a3f8316064451f53e987be47529f3c6d9015213028f9c49523e6124a9f2c7ad12714f8e2b791d4a7c3198493f44af8c2e44142f1858d0eaa153425793c0a7bf13fc281844f0a754f762fe87b712460e623e5c6d90f9512be25787c8a403185c45f85e30db248029edc74f17114f66496878ea74b4f2c2214c6d87720ecc636534ba6964e945a153d7882e22843e553d58de64f44466c8cd0e754f4e29186f327a223348da53d18de64a7a89bc0110026031a30dc5a50a5e186a3c9d1370f25230e4618910a79f24b43e452879eee4a1c7fd4d7787ea1edc9e64d739aaa35cc38d8d76a79b055c92a53cb823a058a834c15502d1405e0c18976a003400480b906f06fa41fa800d069201a0ddc8005069870a0de483453c9885215042c24e8d8dae1cea722ce8d0a9639129e3c12f00d540f60aa84a701453d0e819903d0a963d0a9d2c3b327494f1624b84910cb645729e1d02520ee0df484853c18a7a177c46f478f8f1e15843ca53bf8eda482637787db229a4a7a4b8c14d241123662c688d892df25bc4b8802a930b26144c3802a8f47055c3d153bd87e6341a9ddc7550b1a1db41e0919aa773441c9dbc10902c5479e2f6815723cd4ed62d2852f0c154ece3a788f98bd223e29d8c18914a123e62ce812111f14ebe09c83f921d14eb60c48a3a8a9f177c2a74101826e040401553ab8d1a1a2c52f53a5875e0ed459b53a183120654526530f885a179294ac805261d488e2f19294a21b166c91145918b22443204ec5bd013912662c584989243195c4904d2f834234ba69ec3bb1a794d361ea934c925f1dc44974133826605e22bdc3f70af54a1e1209286a4ef49ec93b480390064e828c5c5fd23154de62ec93788aab19942aa484f8f5a213a98cc67301f94b9e33e92e6a5cb179c97253098d8a4c22914c4a7263147661f89228832f04e48ec404f832e013a26ec2bf09b917d62fa88fca74704b470853a18f620ed43eb431186221dea932c6ef25821f623ebc76d0fad4406880852511e22e3e486873e89ef1d545c7854c89cb143c22684e4813b027427b445980be11cc22c522782ba05e28f2c4270bda47928c6d18d102a20344f7518d93e6206c519518b8a8210a42d787750b09434e1cf92949357268c4d586d7142142f631786270d4942de31a86270dc63cea7d2d26512693dd62d092c493471b4c36a89a29e7717bc9c94f3782ae0f7c9134f298d4627f48694ec98bde136a503c93d11a7185c3e445598bda15620b8c4270c72189c2a493a111a615247d286350c5e17a45038ec927461b4c30688230e06208c013816f004203240b893a5143628d40588f2882e33cdc0b880e1216e10748304ec9804e05bc01088d30192109c2f286350c5e289450e8183016225949088823146e1c0c3778f3b1e3e152c08c8ec8940f234c2a48a071422060c48589651eea208c9084a078bd2009c0b7802111a6032431a862f217a4e94503890b0c1a281441180b114261c0c3778f3aa17b17a42a48fa5084e10ac26d8a0e9e531bbc79a4a078bd2234c7d2842708564e9426d802702de00840648535199628140588f2891a715247d2862f0c4e4e9c3518a03140e28449d593a511a5281e9d393a303060d8c4b24a03884e10ac8c648d39016109c2f280190052009c01085f70bd2462c50389f90bc2163434590db217a208c501876d11a61e34084891b252221544ea83cd2371462e213842b23154eae213842b231a283a9d1c5492746060c9d4d33112c54e8e9d293a2a74f16942979152a74b109c2f2875503060d8c4ae53a38a92189c31786a30da63e94869868b0d1a0d844c945e58b3a17942ab53a1a73a1da29cfc427273b16742f291e49eb31d5486d4dd3885e1b647574dc39ba6) (ReplayFast.packedGroup 6 0x5662c5854e8267056409953eb8d9250c2492c597124947e628c91f89703165c5c052f188524bc2974c59325d1434e2f190d2a3d74fac26a50aba3d61fc23eec5650fb9313e05880af189d42a685590a90e1e429aa4bc67d001d52560ab91a2a9270ee41de8c36a923207465d520587ea4812a47c68f2201523612f8e4ca91701cc3478e24977701c45dd54898f5a1f3aa43ce3901d23be2a42c5fd0f6e48e426c84d50cc243caa41c7ad0fb152064088cc4a8ff20144088cc8a8fb331c3fd8cc4a8f720144088ae6a8f3201457254779022201467c5475893e5002a39c5dd0bb233c247dc5a111f551c601080270852031c27e53d58a124f520b5c11d02d551be0698e0e98cf0f24633546d8eaa1f22a35d3cd00fd51a625180a2a473150491c5467849e3ffa27fc49f09fd1e463d786d50f212e362fd8b8ca7f302f49fc4e8d85ce3a32083c113020d2df60388b7ca8cb01c400154638eaa1e32a30c49f0a56480a879c63f0f7243caa2fc78107ca1fc2a2ed3f509a9385670a8f9b03ce3f6aa2dc68b2201157e2ed855ea8b319848ae536f82ae4dbaa2bc395013e08e2a2ac64f035915560248554839f073c03551bf877246fa5d5c3b31755460e3b6918298db0f046364c0986123022a29c1eb1a7521d609d887490df048c4375451834a068c1c954438b7e1fb29f9c3f521ed155e330865f0aad214e0a0885322714fae33086e2a7bb0f2462553b38c561b8a9d3c58127890c168dc830514a94d7e2e881688f230e843e743a780ca0e9a259c76d0f5a12ca27bc51f277112ce27b88a109661e42987d1f124a54a2628f9378a48b163492244678eaa119a931c58d24171d548c74c07980e1352900c0b118a147b63aa888aa37f0ef461647a38bd21e8a8bbc655086544fe2f4929098130fb494e4bed80c6031a2a6c42f0a9a2ee62838c0894ab178452a48e18b2e1a2c226853d11c12e1e41c878e950f178444549198d1a1a2c5dc48fd8b52182a460c15724a522862c9926290eb1e0448c47958d16165c47387950aca4472233c51b08cd212611492ba8db30f4c9af454da8861532233c5df085e119a2a6c58d0bbe1532216c42d0ba9184e7478df501a63c0207dd33101f5119e345846687e31e041f8920489cf198422044678b2e119a25fc68d22ed12f64508416895f1dbc95144a98bc60e8c944449b815e02c454340fb91fa03ec309446d8b4a14bc30444678a9a235c882911f123a2e1a07dc18901f5112e346878e885b1edc9ee83990d9212a209ad18708cd03ee0c185e91572178c29186d3026a11b4559853d0eaa03ec03f86d915621274058920b23da2a845428d7717da2aea07dc7550b1a169429180a905ce12fc89f88c71092242434287d10dda126c9da8ab1016212f427380fb085a112a236c13503062ae436985230bc612bc03f86d91562127405891ed150a21d45508d7715764734377846c90eb4ecc49588c527e625c236cd3a7026912be29185e3030612fc48487d10dda126c9dd88c112664fb4a28449b89361274558852f240504d60c18ab90da6148c2f18aad0b2e1a2c2578ab3085e1d5409a80e7237d12be0c186d903062ae4556868b227e01fc36985230bc605349d9892b1266033c48687370e7e1bb416c82e3095e2a1455d8875152a04a41e280e102e521d6a0285d310e944fe369852305ce12fc484873e8db32a840ab8874897f22fc05486d924024fac25f874f261e2aca257c5e3030612ac1e691b9127a185c2578ab327664e74365913f04f151468f38aa0a7671ebc9d987c8866f0cdc2c253d58aca24ea91dc5a5089e14bc248410b8852042a3e5c3a30f9547b629182e327a921d609088748c3714bc22785a52476186a3cac8e7230e1e548f68466a80b1e041fd87f2a777148c05486d7098147663c087ea924720a496b439592460e52309c18315be060c47e861323ce2b5455a93bb02c62b8408491d9251a2a62309c18315be060c55288fd156a178c1cf87af02c604240908ad5280a1d54309544f893a4f029f6c5e327d951361e083b9190d512e94581aa85d30b841748b948ecf04843b3884aa89320c43f854478e1650c4a22c1550ba9510e46588d6a83b1884a0e54418c5e18e43c293c8a72f18e431a842b272d50fe313862f0d45129e21584a702214bd631784290c6a10ac97a543b80e614743488498a77f18a431886a4a3d316348f448fda66223f2257c5f7029a1ebc257515b84d61b9a709c07314c123f647e94252876060c2f484ab0f0e2b6470988230c1a2b0c9d283610d5a456a709c8fd2876060c2f48ae71c264ed4569852301624efc1e692c31551384e47e942503062b64255878715861a2c21793a506c2299c356808d00e6384a4cfc04b133d456e345915aa87b1afc11e45b791ba16daa1dc8fd25ed50e61718c5ea86f122c3565435858222eaa19c1d903b6019c01d5431814208f2a17c6bf0475130e0cf81a304e10f561ea83d3186112fe25f85b1098550560da8270a6671a2c86352f783062b7a47ec16311fa509497b9332a7c7208c1ef93e322dd4bde2f487550da61e1c1b092f7069a50bc411860d0d5a5054a1852f786c217a43aa84ab0f0e1b9c190834d285e208c8b7860d0ade1ab4046937b0c4250c43468fa71c4a07c40f3905d25ee3f9aa18c18314c150be3aa86d30306298456d8a970a46)))) (q (q (q (ReplayFast.packedGroup 6 0x4844255481903e4ddaa21c5ab092d4f5e27a8708a76717bc9af84daa7074aec96151df8eea510c92451bf900a1fe45e751418c8e528242bc15d0f6e0fdc1cc40058ce21ad414980048c33454489d88570c320e2a23cc5790ada16042b99279042e11e43535129842a1a9a822d00b1f9e0a447845043a0863d540f78e14a087069c0fa8e149e3b3c8c6d184631e39406e80d84631bc136ee0198dba999f428480982931fa932961ff80c50fe6173c2e985030b0206020e0c5e10eaa0702635c817290104be09791de97d344ac35f88ff04750ee61dc83b318d52f9e8a0822297cb441452a4149825a084c0a44be3a76e4942595c3ff232d281e5038be316560ec458c4be3875e0edc58d4be1a086411c387904497bf44a40554bdd81b603546c14bdb8bfa4e0a4bac15112ee25d48844b01997210bc65249199232533c3478cce940f0ecc8df48b584a63d72451c62127651e566cd80e71c651e3661c8b1d078a30ba0d7c1af17c50e560ab838f072906be0d78a6b0f1a2f940c7818300fe5274580478d924a4f5c2a4807e835f06bc5f2892517d24f5c3c6807e835f17a40d78bd70b5245bc45a807f0fea182c282878717ce20a45ee8a070312242c5f08b0117b61e540d982ed11462f641cf83af082d06be2f48bdf121606bc5ed835b00e60c1a5efc5a922de22d41af8be517ba2f9a45ac78d10462fa20d7c5a922de182c282835f17ca242c2968bdb17be165c345844d08d622d442a8be706be2f948e68be9104606bc03f8189160153d600694b125b21faa33ac67524f2444c22385a10d59226e35386a50ef2226a876d4f521da422c387908ca9eb423c84a8725213553ce0378140a9e3093c1248e54a9df19cc35c9380a43300fc90c8430a9db1fe462e54eb90163172a74cdb71bba092c6c254e784161a9a8e9c44d0a2602c48e94693828e539a0e3c031038e1a4c72854e78082084ca0c54e58c9e09949915227825a489aa71c6ef0a321eb48da8907294f231442a893b0aca1f52080c15d02f6523408e810102d2026c95d52d18ade45ba8e8d1dd10ed47162f788769bab080c96848858f5a4742005c00b0ba6065a279d1c50c7d06be2d481390bf21e041fe8197110a529c0d785cd0c1616142798dd4a2a716a48a954e1a95623aaa6fc3ef232d537684f8f8d049a404a919d2330fe5536e3d687f90fa952be09c817aa8ff142496894af11d545ee8bd838a9c271dd43f84bbba8fe330c3fc8cc0957b2af40378bba957b384c55e447588ea1ab2a3ed47d1032205c3ff8cc2844b1acc112518da31a53664f68a2f101e28aa144c28929b2316c4078c44a9b320544068c468513318462e881b1891008e1448022a9af006c0098088a9ab006c0098084a5f7051c0b152e1a5c24bec13382511c91121ea0c8059232e0322086c869109a04320e2c7a7090e1ab2002c1c5000a088aa69c7fd291153462d28608a5270f9c94954cfa6622994a678bcd0306453c57d54cfa662064453251ab818a46aaa66c11102c948262859208a997063c9d654c983ce07c47e251f3a98a47cc29d53a1a742290c0c58ab4a98f381c2319088a98b16ac2d3853a894b129428154c38e361c9c86f547da8fa201c40e8cf4a8fb51f465f54c1902e530257acafd0da62bd2a60c81117a552fe5bc87fb16ed4b6e2c992daa97b026c11e54bb825a2e129fdc09b04694c36986905d0e32415a986c7210e36431a0b9c14d02520f140b948ab8c8e23a421888ab10e13dde9868f76885b1edc2fe842c8b4708dc9fd823a811f168c047549d9a022fa4a4e8be1297617d45f354bb821252e62f4919ea93b1e1c3e992d717ce20a43c68a6b293a060c580549da5ae1ffc2cd87870fa61eb4414949d17b61a2c8f3888717b22f5c1e39182a93b06c4485852f293952de2ff8151247152d60398568822f045c0b154ab918a2154a5554b390464b5a9eac855118a1bd49ea87d48c23169c308548d82a205f2986d48d261a095412b8e9aa61b5234744826126195236131826504b239fa7bbcf77291a392c133930ca91b0974a464f779eee395c12d8f88a9631b1c11b54af8be6176c8fe54ad8f021fcaa55c4eb09d2159448f54a9801a1e0411e86c70fd5529e096817ea94b1edc3f554a38d6a0a5c11054a188c610c2a4fc097043d0e1e1c3870aa7b7063c03f53d7881a06240c78b0114d6465c3d18351080549262d3881f22dd1b263648238940f202c0c48b010eaa16345038bd9065a06cc5eb8be9231e36be8b5884e940f16343aa85e11016222c49888e7140d2f76405807f03122c045ee85e30da636bc5f087552492247430b888b0f922f643d681b317d136be5ee835117ae4f6c3b7807f0da6202c0c48b010f0e36bc5f192d7105206cc5ec839f075e0bb49eb524990161d542c68a07a31e112c5eb835b060d24962d3881f23dd1e363c6854917c91e365f387f90eda1e345f081b1140e242c2968bdb17be1a2c8e68925127d281e5f387f90c022f7407d914f16011e365f385e10eaa16341ab8bd70f1a2c049d1924917b11e363b687f907a62234503893f0da6239c5ee878d12161a2c5ed549d97ba4af45ef549b90223122a4cc81118ed50c60619474a8471a6c34a8b82a7a317744088790a697142c9e84c6d98da4d2a869c81321a502762e8809c924316ac49047db8b261f6a2a7c4c92845) (ReplayFast.packedGroup 6 0x257c502c5a70bfe15042f4815123de207c9cb49e7831e4cc44a449d7876a25f24e3c12d2315237e09c802700424ebc06591148ac717cc46f8563283525f63d886ef0fb1134e213842b0bde134a4adca05143e28644ad89251435256e5028a1f1432487465a89e7084e256c4be919d13ae28748cc89c70ede4e7488b519d940a287c50c8c538f6e28562fc85e902ae48e2502ca051439256e998895b196a06144f34a0594324874998895b196a279c8ce8a15140a24ac498885511ce213c91589c714361de42d38c52940b32d44f38a19140a0e7c5d389d6940b467450a85e1196a279ca698a190bd21b2c369939314094676213939d1431314e629919c94334cc44ad8cb51432279a915c76d24894876998895b196a279c90e8a198326286290eccb513ce48744038a1ea43b32d44f389251436203c50e519d830a25f28a0c1570809445e50a92450eaa247430b8a869f8f17fc0ae923889671d542ee880d0b2612ca65aca1d06ca286c65a89c70ede3f1c88b897d225a2f8c50a511786c6256c0b8818714313f1e50e8365143620343fb8a19143e05c4680897c996b4cc44ad8cb51432221c0c3897c996b221c0b8897c98c7465c88a8c5987ce032a62bc77918a717fc09c93c8987b172c2e28584986f02c46294c3598be0ec464e48c7996a1bcc62548bf902e2f42285c5e70c1113a6158911689831b4c2f1849d0a1630d427488c7118a22fc48384c101da1cea61ac6d30bc6035407091b511861302619c4b91d4130b61348bc48def1ad437b43e387c60f9c6168c37186a30cc1b5919c986b0fac1f38c37185a30d4631836b228130d61d683e7186a30dc8968c2d0ff647dc4a188d51f8e31641b58c3d18ad3f1e0c88c3698b32a2461ec52926f130de1f3914f185a0d9462d4c2da29e1e1c61693311f8d30b61f58c3510160f741f183e7075a164c2ee8c37185a30fc294877127c930de61a85dd0b260fac40583e307ce1ebc61e8c370a5217c447788e7097e0d845cd4c3d8bba164c1d6876d24dd30d689683e707d631941ee83e307ce0eb490e8805187a30d462c87b10ee21624938521da29e0f9c62e521b9016119a8fcc58b0d16518a89cd1f92271481e19187a8a3b7379c8e3c0e11b393f1e1f383eb075a317c62d8a8b1f8e31728cec191150545060c88a909f8f166c3fb8d75225a31527ddc7f71ae93ece6db81eb1ea130960cf81a51efe067c7c6837d25bd302e0f381f1181516ce28a86ef0b652c5622685110dde4b0498d48e3a40e238a53fd33114fe30940c18b14984b3ecc8a78c249f674cc40c88a7e962f0ae417d4b0d8f5a178c3698523093a1bbca7194a701da22f42604a73825a4ef2469d33111a629ca584c0c52339234e4698b09161912be2c68755095d2c364858a7500fe12642f4860d276a29dc1768a7f29c62a0440f8a7d275a4664536876f17c644b453c4b09a7b6234e539914f0b4a242c24c8b09162a2c2c2f4854923de178c9da8b130da6208c5868b17257a47343d68b0f127a1d544694b099216060c300849914ea152407d8a7c94e729cc2f4818310ee2c2270bc7f522dd30a61fe9410984f060c5894c1f8ade1faa60cc12712052f661e883c717b1305e0c5878b832228ea09ac8c90f1604d2609c033228130363ba8e13246a1fb25f9cfbd1de60a447f8449989322fcc4928c0c9823174c8ed4c0d89320d9490e807e98173ecc7de837d1f752fd619d935297e71fd45f9861d09312fce5f98c2700fd2fce1b284998932486a429c17f02fa160c2e9929883b7076c9a781d90c5e0044887469194da04a451d44999852471c3fa8499081a48441b944998fea4b5c61491c7060e01fc90885e923de183430785870a0a3f1c5f98c0b181a14f424c852d10a630646808691101629fa348c76f024e01bc0c1869090a729f460b812700de214c084818323f62c4a24cc7f525ae30342f4860d18163f1c3079211060e2fd44058a7d182201d424c4c0d983a202c60f4c0b9816202c6064bf59c2e304a5f9cbf310162fd2348cb09161a1a442b44c198ede1ffc5408c1900de049c2b44e17860e385c24cc505276e1262614cc29069a01fa181c303028130a6409881918514876409881d1849471e1b091c6a437486c90e8c22a38f0da403f881900fe204c6144c2b8bd2183a613cc2b102a1ff46134ce78d72471a66fc2b3268d33461ba8314870300f41c04c9580b605140424487856a121a63fc1ff21cd2f16021922a959b116c04349238e36105a3d1cce7101e248c66f8acd032a1e8c6714acd83122d8c0a88acd0326338c2f48b7f1246337c0c48b630bc21d5440791e914aa1dbc1eb8c7f12620cb45438c9492471e1c2068bc51246338a5e2c19326622b323d1c7a3178a06546714bc599ce325420693e719ca16343aa8a870c2e24748c7878f18fe0d3c5e28691263e33429f3c36b159a06148a78b62a63f169441491eea5370bbc138519fa3761612289c44d0a2613aa3ebc49d27cd16cea7093788b6320042c9850f0b624c7c46288cb11d625042f885b30fad16c62c9876d0b6a16c449c519b9106233a855c5ed0236467a6bac7550eda466a48fc7150e4e35d2272d3130dea23ac4628855123e139247dd29b21551d963b288faa9ef0fcc22454a18bce14b426a54438d42510a412c825160d4a5e09692968abf20241df855ea93b)) (q (ReplayFast.packedGroup 6 0x158c51987af0f7a28ac4ad85dd12d2283c24e9295146a1b4c31386350dc218e431e862f2702033c1ba85f30052260c443933107d62e1418a89630ae216548f29407144623b430b93c124460dec1bf906e92d303fc2b180cf1eae47144c147bd819e03fc2b189790ac603fc06785e906ea18d431c87bd296e25a24bccd0112d305c44c149478eaa288245fc76d117d24b63d883c7127122fe2c987b110024fc2401c32102c503fe40193311fca03fa299d0c71eae14ca445cf571419200e07f8171019d1f76345868d13251f6e4ae875512c91e465138755146d1d5e3aa8a008b2306444c044239a024e5a07fc0cf06ea150407f85f90bd2108c6808a1c8847158c06780ff273e256c31a86390c5e189c4bf89870ed2202c3aa842312f250fc34590db10461c0c4c486ef21ad108e4c3880b0bd21834485882312f62c344c440ff92b603fc4c08593102e14542118969266225242c887dd0be1164640b88ef11ce44344c38755284a25fa257c8170b2617742f888ef11ce109c9758591248a1d3c4bc868712fd03fe067933106c2158c313862f0d4a033c257875707d62e1407f8375005218e44438315084e00640108085255a14e42698ccb0f22429c83a837721151e4634692f08eaf18d43138753a38a1b82366c7ff117d12be06788870ac60dd40148639062a05442ff86350a82009c3138021104e4e5c2f786e1095e523421080cb05e20aac4d59000895f18d42a0837502a217fc9cb85ef019e221c21185630c72209c07f944100520c5401383e7047a158c313862f0d4a109c00c8021010a14dc9568ccb26fa4f0a211c361019d03fe0678027004215c488a8c5921d1033e2b180cf01fe1b340c4818f084626044af88df0b5a187a211c0ff0bd218343fa890b019e063c2118189266225244b28959273e237c1cf85e30da6257425789508d9b0654067461f804e00842ff812d232e445430f94408a8f151c8f646878b3e4b1230fc3ff0195151e4969244886716b45ed44238ac64ea40c780ce821b18d431c863d0c5e189c9c040ff9006158ca1f80cf12b6108c31a86390c7a18bc313883101fe4e042198a2b128e27fca398a331446145498887af073e23b430b888b0f9e1e443ab87530d9a26a4086868f0d0e1c9c38789990c3e06d443181ad1f5e3de417792c8886718e431e8627100618d43178563019e20c407f93810ed250fc21989fd145e3d6451044338c7218f431388030c6a18bc2b180cf106203fc9c08769287e109c2198a01144a1a2c85f90db0a963d2408c8a1a8867256c2b180cf100620c407f85150fb618e431e86270c6a18bc9c0943f073e17742f888ed0c2e222c3aa89fb0d16426207fc5ed01fe18e431e86270c6a18bc9c08563287e4e647108965021b0e7c84c40ff8c7218f431386350c5e4e042a38563287e109c2f681210aba03fc0c989fc81ff270c21390bf0c72189c8de831b06463d2483c90991f4e00f407f839d021a10ca4e1c427217e194432a90db06463e9a401c5f906ea15042f489c3100628760a8939693af063c4b348039386033c2b1895b100627fc51a8983089a144440389d70dde250446580b109d5200e4e180cf12b6206454389791312200c377893f1282461c465890d14392a1e0c480ce9387033c2b18b8713fe2064998895713fe166c9cf8a0113f606143aa8a8712f224c48cc88e7231e270a5c3cb87019d3cc640c8a32970f4cc42f48563004e008479888df296e4e7c88b80cb07fe43a42b891ef0fea063c4b2896312ba25441cf82ed1c421d541d78b86a22f4454a4685710fc247ba798d331003200840438563287e256c31c80270c4e03249cf87691e6206144c1898712fe01c434587551c453cc631c86270ed250fc4b28963129225740588e210eaa3cc265ac1891291287e0c189829437064c4b24a19875a465a067d331143e033c2b18a1923320dca50cc97703064cc44aa49c18b3e47924bac75513d11cde21393790ab227a2067c563019e4cc44aa89ef084e0064214802113e61ebc40585e9273e27a439b86850d16278c2d2848f0a622794369897516fe236239bd39f0bd227bc4f989e90eaa178440587af0e6e1f2436586d32726279239bc75527b1033e2b189ed143e256c21387370de626bc50d89ef26fa27b428c937911d6033c4a2835b165627044bb80b102e51cde4f7937d13da256c28c8427085228644f4937911d623bc47888c5230e243450e89e318c6255404185ad2602124434285370e6e17bc365939298c706444f64a1993da109c50c4a1f92b614642b189ef084e27dc3d887ff0dde4c6c4a188d5143e27b49bc8a1a943f256c2b189ef13ee1ffc37787b1263624fc8c389411196243450e931f13c5287628c85970d16113489c4a1b93d228662ac894492eb060c4ba49e7827205fa2b1c9e72662158c1b28945832225522b1c56313ce0d944f64861832225923eec5dd0fb921769c492e090b304b4013802118c520864108e128fbb00640148027004226122b1c9e712b621842a48375128a27cc2fc9385138202c40b9885d119621640a687af0fba279424e850d0bc6158a3eec7af0bf24e144e080b102e6179c28c87dd249227da430c9e710c215241ba8945940a25da430c9e70a92060c4aa47dd90c2251442e88cb0dde0f343ee84ea93cf28640c489e6943306540c7837506d6) (ReplayFast.packedGroup 6 0x3fc1f8816d016a164c4ad8427025a05442ac9197222a27641d680ad0bb212a44e993130b6223bc4f088e7032e277c90589be895303fc2d680b50f0e237c30f43f182da02d44ad83f1095206544fb876d13e617748f285710b3e278c27293bd135d12a60ca84a88967230450444a9816a12a431c87870c4e1da430083f1105605b44f489f30eaa13044d783f3232e2512254c4a907e227dc51380b5096623043d144b3946e02d44ad8509220e042494844a987e217bc259873702da256c05a85930abe501c4758855095215c48d391b88abf17bc0ca89e48983256c31a862f04f61bd438690e289530fc42f784a90967284c0b6895b016a164ca0388ef11ce1e448c7832d139d12a62f785d70b7e0fc40b680b50b26256c3b684a913ca27a44f98509280e1eb447588ed12724f5430b83ad135e470ca3544a9816a1db42eb85bf02da164c4ad84b3144a28243d68509280e157c49c88ed136a0eb430b93cd09522692259c0b5065a17fc3c39441025a064c4b284b312b112be3ab89fa87e3180405a8787224e160c41891d686ff0dfc480416d816a1e1c06787f5103605b44e88fc307b3475c1bfc583224d05b605a880d019e277c05a8801101a28dc3fa857a81ff05b44ad80ff1302145405a937d0b26033c4b98787003200a40138021130e17742f888eb10aa47344c4800d06fe25ba0b6c0cf12e6256c07f89810a2a02d43c3816d104e1e1c00c8029004e00841f8896f130e0dfe3b784ae82db256c07f89810a2a18d405a937d019e25cc3c3862f0dda1c0c2b1897b130e15f425740ff930e4e7c05a80ff12ee033c4b9895b12fe1d542f0858d101e00640148027004228543d587b713121db4922816d1aea247437a83bb0c2e25b44b787cd074630244b540ff819e25cc05a939f0bd225fc94893e3130e04242fa8988816b0dfc05a8549098203fc067897312b60f644c4898712ee201c17694e3118225ea260c0b503121f44260881f18a627da40fc0b50a920dfa260c0b50bd21f440c4895b103e20943fa84c113e520961bf8b070169207e1bf882501691f460c4837f016a033c2a489d08a2f06144a943d9816a0dfc31a862f0eea207ca5294810e0d02d607f851706fe033c4ed80b514622604141818913d902d628b80ff13020dfc4ad8635004e18bc01087d3114e1c0c05a80b1019234a478c83d313964e147f240b58c7218f431386350c5e145c9c087d113da03fc4c080cf13b6256c1d683db07b226dc4e580b50ee2482444548a78dde256a3e8c51701fe06244c040ff8a2e033c45389db0fa203fc4af47d1831e1f4249dc0a91d69229e3e8837f019e229c49d89e101fe275a49dc81f2492477c2df83ff2719229e502895b01fe229c0c78964914f201c17694e31182063c4ac47d186fe1f442a488a691971fe458648a78b4e033c4ad89d113e628548f787b70fea27dc260c6ef118213044f247d18a2e27b428b80cf13b60dfc1418a3107ba05744ad8027004205f406588a70dde1f42453c0cf0a2e276c1bf82830c6a18bc38147d187ba05740be80ad065a0a0c51888a7134e18d431c863d0c5e189c28c93812956241c3e88a2e914f18bc01082f111964ff2410c19312a515f628485db0ac215942f8857d127516560c3895c8a2f20841bf85950a2d218675c80d720ad145e43086010a6e008401380c912b6145c31a86270dc2229c792818b12f61b4c4c348a7816206544bb48618c0214dc01080270192256c28b80cf0c6a18bc43082830e06229c058897b131221644c348a78c4e18d437085171e4a3c9c4d589bd0e2a0bc477c48618c4e18d437089d513be25cc05886d31e4916561bf882112d2165445393a310c1229e1bf882112d21cde0ca89f28b2b256c28b8601019e109c00c86350c7218f4214862f0c4e008429b859527021cdc4e988f10b561244247890d0d0a1a84042898f138e0bac45389e092d31804067895b084e006421480210a6e25a44ea859510b2274c4f085ab0922123c4e386a1010925a64ad80ff032206544ac895510b20a0c4b348cb86da077a42cc5db093a1eb494a4821918221623dec6ef0ee21f5239bc6390c7a189c30086350c5e4e04213819126f2254c2ac89d88b2b18e431e86270c0218d431780cf2702256c28b845b0a7206444a988cb0b2a23ac0ca88210e6d165622686390c7a189c30086350c5e4e0428b88c50b2a13ac3de819513a1165642a88c50b5e02b40588973138e315c94b89e1137e16544e848cb819e256c0138021135a032c96491c890b3033c0ca89d1104206444a94821819e21640c589728f7b1bb437986ef135a27841f488208b2b0eec93245638f6e17f4215854102ae487a1bfc0cf13ba256c0ab859506fe02b405892a513050dfe06789dd0b2a25a41ed8563142a1edc51a939f06fe055c2f4834d139a1dc44b18a230b1e14f451987ab12b6009c01087bd019243a42b891ef0c161fd428286ef29b647844a0844d119627fc94f890b141d25a62ca80cf13ba055c1bf8963004e008406587bda54a287a2cac37f12c6063c4f7456386fe258c0c88a2a86ff0dfc4c18563031628aa2b1c37f130606240b889ee86ff033c4ee80ff804e00849138a730195033e07f85630f7a28ac51987af12b6109c31a86390c7a18bc313938112d2283c067814d030e258c2ac8a230a7a1624a3f40cf81fe))) (q (q (ReplayFast.packedGroup 6 0x139e2d08584813319cc35c87050fd21f9c99f865b09ce26ec04c91652605139e32d91130b0a1a8c2d0844709ce44dc0ba9164937f17ac8b9433d867a16124dec65d29cd26ee030916c9373197410586a4936f3ae40738e1c892316ac24849b5903a526a4d9c0b50e0e4adc38149b1a4ee49ec2c4858f15b9269640889a4935f1ecc3da876325711efe7028e070f7e38024d4d083135241aa4d6c1a103460b424d4c3852025269628f8dd5244525de4bb8dcc8407080c3e449938b261624678498f84e22626942849892ef25dc7e7498785220a647e949839f7a0a7c81d497ba3d61b9a4bccde703de40da4bbc1f51ea125ce296917292df1b4c5c790d292db0b049fd496b97360f4c575495b84be35822a0c1a30a8615044ad49699a6207cc6af495b8d7e43c24acc33b058e4d3a164c67d059207824a9c04528b1253e22d808c928f0a1ca2949018ce624024a2c7a5106100ce23180329203150c2a08657245923ee35c870691bf17342dd8164919317342dd81689157172429f85bb180e110a453c5ef09b122861218e9a9117222c4508e6704a239fa450c26704a63fc2445ce891ff6093c81c425984b2095c12f82451ecd096612c8e57048239d212cc24704b239223d1c7a3195d206e40d910a910b1884311870490eb14fc9ff485383122d72427c807102633e2412c5230a5233323d1c7a319c9208620091d9080d1d76382800f0eb9088635a82930441207e2f393028efb1ad4149877c90371de43ba84088efb34ec8a38222871b0e3c1c6451583fa14521c1c77d07051f7e7228e828faf1f5c82d872320bd1f5e388871720b11b2605792008b5302d43eb86c90fbe26cc29685e70c1e182c41185a9135e063c4a747df8fae02d44dd87df137217a49cf93b5136a486c4d847df8d9224943eb46c98fae008401386c9229e031a3ebc9b70fae06440c5894f12da0f8c8cb47d7936e06544d747d585da0b8c4d747d18ff2538a3c6ca070f1900ce01988aa8c9f1fdc327464b85c6192a28bc03f0a2d12a62f184a88f9b0fac42947cb8f0253d23c8c731298515f6013857c8f1f09b491e475785922fd239bc6b911e51c360368dba870319441c0438785860e1a2afc42b0abd1bd61fd88748d934bd405a409d8b920272050c0a10d911b6650180b48d53165c5be46878d8a511a292c5251701193e2f191c28c9702cc9e9461f8a463a322ebc81728b516c62a093968b2b177c8e0457d804a192a2afd471016915761e086d88ab31f548a685128a6717bc2f6915c8a2f195490b804e8a2b017466f42cb85964cba288cbc1173e2f1c5e88b950ee20f44904450fa42a419a286c50d0a1e3dcc0f68f9a8a1f07a40f290508a1b3f6c7e081f31ea914260d192a709824da411a8021017e443a272c5290a462b1a260c1a30026009c04d910e8967193c99344a98a1a1f5a211c2c526690cbe5b68b730eaa2dc2180c813077e22120cbc701194905c61ff8701018a23ec65287df246505b64a38a2e81ff431c865870f219902d605a8170819f1d543c740b581fe3d5c06791e7016a03fc0b6933112b6065c9c387550b29065e9c38593101a065c504895d280e23bc47390ef069a27220cbd3b7220e14240c3895882db05b407f80b50c6a18e431e862f0c4e4e0407d8a0c82e3033c07f816f016a1e1c4ad8639004e189c0108171065e27cc4f68a15273e1edc3b489e913ee1d543fb80c9016220a479e4171831603fa067c0ff016a065c21180cf0f0e05c441340cf8846065c07f80cf1046276c99883008847033c4e8832f831203fa0cbc0cf065e065c07f89db13a2484428b432f819e065c4e8818d01fd0c060c38952832f03fc0b880b5019e065c4e9868b12b614443c3943f01fe4df4299419782c6042406780b50f0e256c21386390c4e46bc4ed851513be46f4883868713b105b60b880ff816a4cc4067830112a6166c0b689db01fe05442f4832f13a2108c0cb89df273e26fc40789d90ede2dfc927442381fe0544067816d0602276c2f485410bfe4e5a197c0ff019e05b418089db0bd205442ff854108450c060b680ff016a12a45178301110e38444e585710ede47945108163021249443fa87f70af628c2180c4a902da03fc51780b52662257c2cd878713da536425989cb0ede049c26084e514421d54922891b123a21e442a8617109e28c41fb92470ac60c04506832f0f960edc4d38d77136d139651784270bda15747e3874f0f6e463c6d78a308983272c3b7878729b228bc084925102422882259c32d01fd12a607f815d11a10fc6464893f162905b607f83f1266205b405a80cf12b612a425989d3110e26fc3b7850f13be177434592da89670f74957832d0952009c01080cb0032021c30080b50f0e256c317862709660bcc15882f10d524c143ee85390a2a06f470a44b38032008404387870c5e189c1b081df0d524c1447a8317253a06f2254c191096602d425487da8967270426080b512b612cc4b2895d1182256428493b889671304443816d016a256c27289c9144a1dbc2ee88a10a1212ca272c4c1016a221c0b6895b0bb2164c9db8551220a247447690ef280e23044e244c182da02d4067895b0982277c2ee89c113b2054444389bf0ede22848f485090212468c4ea44c1819e02d425489d90eaa277a254c74f084e1a1a1f8c0ff019e0fc44e88821019e) (ReplayFast.packedGroup 6 0x185c0e9840b01c205ca205cb7324462d721aac40b06aa0bac57c4a2194421b9a07cc9db213e03e46074f5da7d645a207cc0f9207e28861788a211eb3106484140f981f2038438a90911eaf3c4495090a0983f1b4c5ae4c0f981e307c6704f498da632a2607c6d50da6303a518c62522f925f69b08b468f631ec4518893d12f931a60f58f5a863f08fc18f4c4d87a247da61bc6d50dae2b2a2abcf8b1d3a092c807431f9eee4a142ab831e8e7b02bc61b45978de21bbc6204559927e2244481446b87960f4463443f18d16165c293876d0ab20fc4226873d230e03742354bb987ce4a4c06292be90770b8462648398eda490c8b584be80ef00c403b883b138d15362c6840d19ee51f43aa8838826b153409a8bb89d770efc1da8b1a8e7b1a2c39e4b158cc64c0a41cc839231d151e3b785468e7b1bbc39e8907118a215458a45478bc2151a0e3c1e7038d251620f8944977716347dd49d1a68a2eea4e3c031138d170e25c89d08afb006c2be409d8b860272746c2b9111d203e4058be28ceb188433a4101a8a20402354c5270d51151e40785469abf195ca774c359abe30d273cc80b23f1076e0d081da9ceb01b4821416182c2128c8794e6781ae36aa72ac3ff0df5313e6278b2501662d9a725cb830fe526be214842b17211bee4d786fa9a972c646a58b289c9329041d88a3c9c8b149ca324e218ef61d8a279c7b909e5381642e84989bef13f405a4c678da6319a6eac6dd272936ee8a486e29b6717cc8fe4b19877e2c626d7c3bb076a31a26bacc8717a206fc62f4d61a1163e140f48fcc9abf0efc1da8c3a9a970ef41db8b36963310341dd934d1631350e29691b29a830bbca0a4d29836a08a494d4d1782ba0fcc92a48c3818a230a687c3f9295d2a0e1df83bb150533e636f933892e7179c4b94cf18472004c0de419787fe065c062858302fd33ae33992c722b1339652d903e92273bcc4898ff099bf0fdc87b498393063bca66ed1d707ee160c22446338c5a18ca3b1c701016a1d8a665cb831801329e7e787231fa132962d587a88c6718cc3834c85903a204c6424c678a3e1cea39cc6d30e713166380920498af16fc96845138de602cc28948c3825a53da30fc61f11864eea60fc6d714fd096646a825897eb18c431b870697b71dd45e6d31526f52f060c18a788ab31bbc2ac4ba38b7e173c26a4b9b900a24ba5c8c50301692e3e36e8b87845a09d25c0c7750fe52d6e4089490958b2e045ad836315892d6e5ad819119b92e065c38ca696b72e048a78b5a9703060c5c04b87831e2e069988ac496ff2dfc5c08f8704ce39525c0c26304ca3a625bfcebb1f4609848494b7d84f209c42ab942092fb0f344be4b3f967e33ac3798c64967f1bc49aa4b0d8c6e18a43714b07a50a36ca576ce071f1a07d484c47fb976e1fec5d84aeb8b820e6a543c76f25b529a6807828d1dcd297e8198e83049e3fd252dca5b2026096c73d4a5b848a090c7504a57885210ac27d80b4946b28d4891825504b6396a51acea11f1a095c81f4a219442500c59183cb16e928c62f9944e91433ff44508e9f048a4042450c25b048639e2445c88b1a96344c1278d409117222c6a1825b1a1d222e12282431a2d091e4458247146209144504a31848e403412d8e74848f097412f82471cd5289e1428fb4870b3d741c28f6c9443500c59e4a1f9806443a12cc805259d093612c824c93bf164c2f842418482095c73d48b59ef23ffc1258e8e849b277c126826511690936725824d1ccd287672d8f79048a3daa50dd2b51c39285616c80f701ba521a47ecc1f2865056e2f388fc8197016406680cb02b6459ca6a4a1381f6533a504d33115f11b3636694ce940f02ec6fb4a058a523e924cac7750fd9262e378892f12d737448da494b9316252a2bdc81117a9144628894c117991446a60880b179d0a2e20c841f05e20bd41b28363069a28142bd85110516533c4ca896b0306295a4cacaf9235e1ab441b90b292d72be40c180af14d23c6c941888f1855253652c818315d90a2e145896b172114462bd82f505e2107c20c8363069a28141b2932b299e2e8c288894b129a295c52c8a690de20f4449790bb127e1c24473911d14be471487493cb291a46bc950809d259514461a682f50af628141b18419083e0bc48e290e9279652342b891ef260e06440568511132a02ec8dd457b883e47442bd498b832226522bdc36305ea2be4178841f08320d941a68a050af647bc8d785e9279641a42b6856f0ae227ec9f1860f0fe21fb49a9888f0ba601ac0b38113140e16a44c5802a940f281c0c18aed07862bba503c6ad21663c6c05788368af7533c52b8a590af6474457c91af0d5a4eac859457b87860f3c52d857b1471281617a836306ca533c3ff881710162f545338bcf0306340457e4a038c4218ac95c49fb86c60d8404649f78c16183c2d3882893c314b42f3860e93bf096494343b987722ccc1d78b3e93b74e844ed819103062d324edc18f27411e36503878d13b60f0c1e78b3893b7319c59649d7858a016427a89ce93a3193401c8430939f026c06549cd89ea14d24e4c66304de2f14266826f227a44cc1058496938f19240fa8e50938b1ad41498222938702540f3824b0ef927062fe85fb0e1126ee32d91130b0a1a8c2d0c5a1088d26d64da8c45102631721c3c1a3070e4db23f4c5ef22e5)) (q (ReplayFast.packedGroup 6 0x192443181c722a223a41db8417113e21541db91e7107624bc2a68cee82e30b1c6548c73188a05c4171909106b6330c378892f128224348da8cc086b7337c9508cdc85d30bf41ea903e858f25c444383dd25620bd4841945121d24a9c95783d905160bc43d1813701764d3c7ea8d7506ca49649e5868d005642f484c4221a64a3c42060c4f523fd02761748bb105be311203dc00b12e202746bb807b207e0f4c4ed83d508160884841835b0181088681f83d5001625c41149013047e0dd42538f11059a0b1c8508fd5044221ec41a89470e420f1a253d03f07aa039406e83c688170bb45a643d585da0bac5d843d380f64dfc04e407b92e2027411490131aee09ec3d184df047e055c1ba82f113b601ec841945125760f4c05e80c305720ac48508fd50ce2528c440889d0dee0f5406083c106be2efa1eac98129990f4e4b8807b279a173c114908305e2404c6bb827b0f46137c11f83751e224f7c04b949f056621fc7ea884700aa02dc60480c1a89a330c1e98c7280f71e8c0ab82b5056e3c449ef85cf26de16f43d1816701b6129c703807b0181027604e83d5207e0bb41718c4487ab027417e836713b50f1e8488e07010614ea04ec7a312e20d8c04e903f095a060ca09409d9ace0bd414583c7089e106484181491e2244dca0c8e07013a4a041ea8359081601bc52643d5a4da0f541e88b22813b055c9f493f70f6e15bc746809d10ea4f12060c53b01824242437cf3708eb0c640b143c7878e0234703806f163d0f1e0468a631616381a07cc23f05fd002e07c815111a2002a164c1070055044636394bc80171e8c07c800b23560444848800b059205c4176903f05fa0d6c0c784e481830f1c23a400b80160b24088909101820314235c0e31e210f1e28d882482e3148c654412f9b5e0f1c64e41118592002c088812f018a1bac8d5815102e10f1e1d78c8682e305f41d6818f154a2a64570891522fd04be8d58ca9191631cc661917f127a185c9118cc08223002c1648151018204e40888179025e4a8485086f11986063c57041118592002c06081390a7635948cb85ad067e4642060c403210630d461b846b1889002e16481110182002c3ba853b1aca53148c88171291a4a84709417182ee0782005c1110592002c060d09109ca307c0c78ca8801704440a881710592002c0f080c1254221bc65440c1859205440b88111001614ec0f080bb254221bc06083c690df4284097837305da40fc10a81fb2132333c38788bb213d20ee0c78adc878f27ac4f68c73197e330455a876f0b363d242f192a3101e1d3c4378cb683c33c440a4c0d51d4104be622818f151504460a8817105923594096812f241a04440a485af0eea464429d8c1e82930b240a88171025e04b4906811103c2307a088cca91416283441d8475022240fc2d6814905f90786096920d232e0ff409781510cda1bac0b882c91aca14ec95085ad23221dac3bf81e1078e3f5485086eb199e0a1c0d194bd207e18d417e811102910f1e62d8c5d101e3152164c7a3059242440778ea0859347440a89293110e30ec164908308d60f1a164c3e30de2428427a8f1102f204dc1648fd5050a30ca61dd439186e3d6481f43c798760f1c6184c37993a321c1e18c5e8f4714dc84885230f4530ce20c903e983f148c8484bcd99c603ec67a4bbf995203ec65f4bbd8b7e4e2a59ed03f01da3a8258fc07117792c2e0398abe96030fa42104a21955e03ec55b4a138ec60adc26149cd84963a8248cc5151fa912b61718b2288cf1afc9f588ff0479102e48c80fb24b903e699880f883a716bc5ed40f981f2119c25681d3167a102c498893311ce24345b98c1f213e25c45ae8a4d0a46424429b897d24ba166c4e68b2305c640fc39f868d0515273617892370e0240fc3b590e5214112b623380f903a612b24b8c6e7181e427a256d26b123203ec92e92f71ac6178c3699223213e24ac25689709233060c56341d3a35e47bc2a4856f03a6427ca0f937b12320d843318a129233507c1b0891892fb1dd4a628bcc895b1dd49bd93150cc2531484484ad21211e8e29b8cdb0a32424223ac53b199a149c848446781f2276c96b8475031217a48d792490f46063c5288a4f1496119c52247a3831e291a23ac9db25ae1e8c8d793a508e91e8e3d192d70bd246bc9d29249211203ec58047a383062aba23ac97d21110f862f1948886ab2d1c3698b5081f303e41f0903f0bd246bc307916f0b4e0d54a0f90990e3642844e680e11e210d562f4916f0b4e46bc84f8355213e40fc39387152132428433986a30cba09e21f0c0f907c24b5c2f491af274a183c8b790890ade15c42d387a3213e1b9ca0e941722b6507c11f84751d423e3480980951426078c177804f080e1d744319083214244ec14b934294274264046883715da284a3d1c5e922de169c2b8856f25ae46bc9d290890c1e0d5461984758f4611d41778407210628845a383bf163d28861e083cd191111d66b28d6708ea246648c909887c303e40e9909f07c240fc96b8361235e15249d2941f011a426470388371232531c0fb80fb177d0f863738361282e0a2c8d78549283e0234576435586aa29fc61b86d703062d821aac6d30daa29d40c18b0a83a74b5c1b091af0a924e943569089213230cc48c40f993b603e4940926b144240fc210835507c249b48bf893d1286) (q (ReplayFast.packedGroup 6 0x35946b3802f226a20fc41e879b115a44ec2e1838b044a4d648448f1106ea09ec147911321060d941a981770801003e03481e300022cf4750909f09563e34132800f202609dc04a8199107a44ec9ac827b05f1003e01a8fd500d23e340f38e0700022cf40058ea1006e427c13281e30ce612ac1569111001e3c4487d80930d4e02ac32d883f00ce4222007c2ad2222127c00780590182026c17e80c723ba1362034c001167a002c7508673213e01a47c6865d041626f4163901303360ba6703835b090a135a0cdc001095600bc0cd883f22690b1e13482ad0d8a33c20cdc45b115a170c075908908fa4242034c001167a002c7508673213e12ac132803729ca21ac42081990156404c04982ad22223c4427a89bf2122135c07593171c0d019e01f83c6806b002c3398b3d1aca359c15981ff26a6077400d806900ce226c32e8885001a1c2c13b82f880172cf400084ab001600d426f8e07033642641638fd51d42034c7889325199e00cc84484cd05d10b1e59e800b006a137c703826f03f23a840698f1105620be20cdcb3d001600d4331826f21420004255820b037a44cc02390891e8e1094199901303361ad41638fd50ce20c8c18b90a320d6194427442c7967a3a8435582c6866700d43c7800a806b002c59e8f8d006a0524788932525510c3604f92528443034c70340359f1a0004255830d2132192401a901304423f540f48ea1064f066494593228443002c1938e0721421ad459e8001095607f47508221033220f489d86db04463c4413d829706664d3a193c0010956271c193886a806b3e3418690990c9200d400590a1167a4c9478884a71faa07a49a0887110ca4c8c75044a79f1a426459e800109560a9c4338ea1012200dc055883f225e4622186cf8d0016428459e800109560c3480986b5094e333c750822117ce0662253cb3d2142000425586ab1e221b6c43f832790820c9a1e3d12f22ed0c360058f8d006a1afc47940358016428459e8001095608fc1358ea12026088435a8199107e20f4897913b04461b6c66782971e22420c35590990c924c8c0f1830c8017428401a800b047e427c2539367078d148601f8022801700d411f90a1213e14840058e07213e0f1c59e820b1d420f6415582f88a4300d4253d09f1f1a102e1328ea0806b428484f8035078f1c3c84c43279d42066601b86b6806b427c8508b3d000212ac205865d04163a840cc8e07185a404c04a83c71faa271443f8841015600d401c8f4721120c9c98b84850bd6023c04643c7a1420f1c389909083332cf475090a1000212ac01784a704161974358883304d23f540de9133033219c402390891e8e10943268323062e428c83584e9a2aa1d0c454440ba13e428459e800109563e3475080370816129e8098095015620f489d86db26b23c443558cce88173e340008b3d2142427c2058e071d4200dc10b84ab094e3c4404987130156424441f848b225e02340a386031e8d129e10b80590556273ca308089011a472ca1b836f05f90f660698f10878f122c873435b89160f621a4c08900b20b1a1a1cf4d259d0cce19d908283c30d0c2c241c7891614ea000c3c7038e42240f08661094e11fc985909121320004199835a8003071c84484a7261642641e3847f212207843308f8d000208fc3728719214100060e39089094e4c2c84c83c708fe42440f089530bda0114213800106920d6e399903e86931924750803704420d2441f912f1ca207a47ea81a100ba386a1a4c521015507860e39089078e427c253847f26160d6c84841c7878e129c0e38ea1207e07842459099000218041a441e1a07e3a840789090838f078425381c7213e137e331833384de2f120e3c1e1094e0f1c22d8ea1038e0ccc848848b0912426426f823f178a199c3b390a3158a152c1908f4689bf193400086010dee1c3c0498f568667137c11f8253178a404c311833301b23c4226fc64d0dee1c4c04a80932142404c78884b584d24c820f0c4a71d420f1c000860103c240fc0789091091642641a4c0d70e363d5a0f0cea1078e129c26f909f1f1a0784125915b2025078675083c7094e137c84f82211f1a195422d80010c021bdc25a90910916122484c915b2026186485081e11aca359c02c834903c607a47ea84e9056207641a0803a86931ad46b28d67009e218c8a8913b000a088c7ea827b052e07f4274934f21060d2401d4619a54214547888fd503d21864431804e8def00e45ef843089bf3e3401c845b038e170c13288b3108602ac04a809320263c4426f854d81de424226fc48b13ae12e684c870f214112de0de84ad808e058a253ce070817039c75043d98ce608448c943d58b7a4d7a1e9d2fb01190f1e00086010a7614a484843b7847e1b9a110c09501260884809435b8e4a4262174c0eb21210b1e06a8f10838f12dc25c909102e311fc844416f9c0e3e3457681e70cae31fc7ea400ba026094c750400180162e9c00040b79632524c6a5407b98e631140df8bb0800301ec005832d001601ec4b887a3000205c4163836905d1000626f823f02de055c1ba827b1a2e0fcc46180c5045216fc2248f11202604dca4f809702d621ec43f912f108e02dc000805100aa381c7ea935d010a42640da91891f1905c61ec817105da0b1c174836712e206d47c6903f047e084c10a81fb1c0e42647ea89c70cde) (ReplayFast.packedGroup 6 0x458214fc00109be002c17a849905e617fc30c88a911360a7c96c93210c991ca695091c5111d051e40180011152137c00585ff0ec60be444d828b10861064394866702c6051ca6a8c970e151ca642185ff0d5a4564675844f0cb6058c43293b30e52071c34984fc90cb16f496193ea8e531ca495087a31c6a397c14d8e929087219444e4763855a227442187630a21077633e92e711d2077248ac2fd13a20acc1578e1290e317f41a48bbd10e123f633c89b88a2b1454a2f8d2491d3006c006870a91872ef43f642858eea0adc14248b395d24b0a163d4c5058e47ca456c5ef11821d9e834870a8c9b0f7c326877a8dcb1dd43b3429fa7ee1b944b6829e913f227c65348a9915251dc67a87f919e522a63ff8817101633da44ec89d21261c4484a486590861d8ea1b8864812318e421587630121227e8228723201a0a44785489d8e2e1c8c84d4871a8be23f2404cb9510222e62394c8090e5221c2404c8091bf9226e44d8c5b1022318244dc81729d5137e27784df197e22064098cf289bf206426f487f9f9a4024149908e90eb21d4409881d145921d64f5881113e12096293882490cb219438888719f123f440f38e0090cb3f4c7c581e71c05211e423908d0e46422a423c7290e5e424a421c843211e1c4484648438e3a1ca484d48338bde4c3a355cddd0d56380a40acecd03ce3b72404cf8503ce3f323fecdfd1b0a03646ce428f851e2022326c29b0c99170e2e186b101b21fee78481e91d991ac672681e91d310a5635887fb102a1ff45e8428f852a3b741478ee6852b0a6c14a8fb490133c147e58291200920067af8f5105223b323e5c0db01c6000a3d1c0d501ce36723cdce9d1cbe0a4c73546678cce25da3bdcf0b1c6a0994766464d9f0241fc301c2651d250a7e301864d04ca426c14f8f0a8ecf1faca5294b08dcb43dca5887ee8c3318647e846b785920abc50181de8ccf199c0f481ef1b6d1ace3648b268d632f3c5ea8809176908861108d6918ba202463246ab85263732333cf871bfe079c7e744e78a7e139a14bc667052e3f4c147900e8ccf401484082931f950a761a485fd28221fc42b79432852f0a7414b8fb48c9b3e2c14f8ecc8c33397c1328f508c073a7414f8e348bff09dc70245eba11a3e141328e968b87397c06c8edc8afb15f47e98fb505323b722bec57d130e0a4c786457da01e0a7c77344dd85861bea1adc7f9100e2ae2143c3170ef5003e37c938080171374000800f001503060f38de6801f40e43918729206e40d4339800f06b6379c14380c10a9b39fc0698ef28a6b39fc06a8ef283e707cc0f281ed1f0d07ce7a881f31f9d0a1614287ec86e30dc44ed44dd80160004007872b0e6a137474d908d06b6039c70044ef903a31aa274cc6b197e137e4058cc089bb1cac3989092898b15f4a4a823c896b0e3434344a78bfe467a235d1bb222906068dd818084ff1f2c26e427d84fe3b9c13e8edc84ff09fc513444581ee03a474b4431808633fa005c00b20720004388903a884b350c2b692e487b3012c26d4225819208948af43c798020e2e2e99252869315d42e587ea866720045bd42e987d2384a164c3fb28210b1e8c287a8805f026c017428d977a3002142c321234905be0b78fd3050a3c32143c275048e1262005c00b00010a062fd82c109de0e34a5e4253a42246bc04641f783ee07ac7e7422580c20322002d13b000907560ea82c88443356462441f181e6471a0cdca69050209fc7864199857610820bacfb303e207946e6417188b614d20b7c287051a3b72048c4291721019e22d8444805f0af45f6400f9eee09e424c400b8e561c7c84d4001967a002c00786b9000209bc8b8400180162cf4007800109563e3401781e300ce381c28a8fd503d2426444c845b091612148489089012200fc32a8431202622cc4218ea10197092c0cc40679f1a1ae403681e715da05bc7ea86730d5643ec912402f9f1a003c0058b3d000212ac0178e0700ce424404890131d4200dc1258199107e44bc728804f0c92422484c8217090a2262048c00f167a4c942354067801e002c59e8001095635946b384cd099e42247508035202600e612581992516013a01ac6b904d60ab4a0494570f6e2214371402f805e42440758ea0805f01b47c6800f000212ac26690891d4219540179013049606649459326805f003c7508b3d264a0884788400fa13e003c84c806700162cf40178e070a2a3f5401a80430196078c000909f1d4212ac03480911e22404c049829104a64d6443f8841226a00e40b88348819700d459e800b213e003c84c8ea1005e381c28a8fd50cde019c28a8fd5041201a4788809120261acc129917a812309a415682f880d30ae427a8e8d27ae0bf41f580ca805f427c0079099005e019e3929090805f019c7ea8ea107b22cf40058001213e003c84c8ea1005e00d42558d651ace0ae474693d7096a404c89a883f106a22b44748c13051e422484184c5099605d43f385d480cf2cf40058ea1006a07e416583d8806b003c84c800b167a3e3401a8aed03d2246201ac001167a002c84f8ea1006e099425594e510d621040cc80ab2026024404982ad0e163c442a682ad1d1a03049eb867b23ad003e84f800b167a000433980351faa3a84034800f137a0ba459e800b03c61974163901304a602543598673137a116c4dc80010956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d406086190016022c35c86570ce6003c17e8701056e26ca007c08b0016030444c86b90ce6195c01a84df10ea186408281450e0e13d4007863901323032082c105091607c20bac619006a137c3ba80c103f221d4005808b0d7205d40f586630f1e07dc371802100b209f44da86ff059e284c3b08286813305143ba86b90ce6226448087070b5613e48c88099092205dc89b8c94828b1c0437f82cd058a12dc4c740c1806a0da426f40698e0202d40d184dc806b03040a2808b001600d417c826b04de074c2889319113617fc333841900d1074e00580c1028a00d417c861901161ae4148828304de1b840e986cf124202341b842918016030430c897d050710643ba838b0fd900d600580c105ea1b9c04581450d721b8c31088fb093e186424c866306da226c01a85ef12f500d62fe84f5099e0a4401a92dd0aea4fa2060c00b011603041b088030852051430c898f088a0a0c1b7869688534c6421440c1828a1864005808b06ca0d840608421098e133c27783eb111e1aac0ba8b070c9a12d41718d46896b17f43f384b48d571e3c13e889a81830514005808b01821ae4a0e87068183002c045861906ca1bf41b080c100162c5404546538cc61b82326cb97102e2e52277c67306c203f20a2c6190016022c35c83e90e021bfc25b84ef05e60ae417887370dc6051432686530a211936179800b06de24843e6808d0cce2be20a2c619001613bc178808b19ce1cdc15c82f307d21c0437f84b70a72168c0a285108b471dd465244ef9602186225bc6b9033e198c4d942918522200412580d51dcd0a4672f8d151c6a00d4148442988521cd43979036885340d4398908a86e3199c145428fa016092c7c34069851e01a40778d60828b210c0a24105820a193437242e9848a3a5a146c5ef28b908de0a8914082df10a42158df6820b1aac71a408b8016041435f861906e20a349fb823704da022c45d82e907d21fc43bf83610183144407e81748117041400586bf0c320dc414681a3135e05bc04584ef0cae458496987eb07d21ecc8fa889a81170dc4277837102de26bc082800b0d7e186414693f7046e09b40d18657096e30041749423047a202400d801301820dbc04542378b460fa411b428d8c320a3426f471d8d7e068c8b092d3294a50d2372cef301b240d21b8c6190016041435f826b06e24fdc11d809f24a6456a1b8c00b020a1864135837105521b9426f46ab9cfe039474b461993a215361b288a8852f153430c82968ca7170c6b04143890a011435388ab028619d2326c0f101ae3c1a2becd311a8e095c68a44458afa193481a84451bf9193607580f11bcd1866076854c8afb39fc2228d8483ef010c3d141eb83d607dc7de44ef89de40ec38b903689df1c7c398909483ef07ac0fb44b7a17a4b4c26f83e9113507de0fb8dcc820b200c08243c79c8e3a542a58e9e852f03cc6c241b78cc612da082c98f020a06dc14b82f50932155c1b6857d11350a5e27781b7001626d43cd829709be0f1c4be44ef836e04144e882f50932155c277857d8f361c5c07386ab042e3f3c149900a89df13bc40294ec89df317c4088c64852f03bc43f41b7820a0bcc0db82b5052e0dc670984de836f06dc16b810505e60a5c1ff8370852f041417989d0836f041417984de820b263c08282970c9a041414b851105d206da274c717091b3e1c74c824b201511e69768f80852f263c14b836502090a5e082848d0cce106414b8479177a1fba23cc41926a211e416b448d820a002c32b93bf217a22a420c92d283e7205ca3c417583e63ef49799036820b0414138848c818303040ba8fbc891b2624082c2fd020a0ad424689d11032384c2778880891b041415a89d11c2613a223cc69302c504162be8105136905163fd8edc820b15f400581f908f2348c76e8d211dce3c3476688150d6a07a46ce8f09020a1ab407e947d091a49e4164814506e504163d08f0f0ca638d41258095006e041223cc84300161a7423c881d01b21c7474e44798cae11e430c484381aa17fa30cc1c70916131c30c481d81aa3a5a3fecee71d9a092c71a419b8336244a394c7290ff91e8e994920683e307c48ed454d83da379a0f8c1f10a991e0e80492f91d2d0a461488e6a8ecf116c29d47298e521d8e74b80d31e0d1ca607580df1c691ac602d892684fb09f45f9416f82de260a0f6c0e71cfd07ae4bc81ed03d637fa060c17501823dba34ec7a31c6a036c6c24697a9aa1c2a326c28b05f1186628185388bff1ac472f457b8b7e458a1f2c77518020adc3f6429f8b7e1e0a142c6732221051e2e091f08017002c1b28146836f46fc2bd8bd08017002c0db8207036e0a7c0a3800100162744142828c858f3214a4c8c72836f00042ff81a307ca051c0db89d10c32002c3268847042622b43ba82c702c519361f28215001518660a38001113a300434b869d0f6a1ecc9c043e5836e0a7e17e800a84ff4b0c3b341f983f2204c40e8bce83f32ec44088bb4836f00042ff814700160aa41568e1313a1051e000800b09be051c0db81f911fa22a444e82b326a607761f28781118506de0a3800109be002c2ff82a7036e07fc17a889d04fe525a0dbc147001600042ff84df036e0a9c0ee8870836f22a400041478002137c005814705ea0bcc14f819f0416211c44e88a911361ca444f92d926121b149f48027036e) (ReplayFast.packedGroup 6 0x17b40f9881506c6060c1ed481596e22dd45b98bbb16d90f6e56e8adf07b62b52406d2c308ea2ba2400c68d0da61b36291879289c7060c5b943db97762b820f9c1f307b60f3e1149382860b0e4c18c929083e707cc18281912746259412c4305832207cc437836506090cce76187c71d8d0c1644393a3225a09642d4896712ba25441e88bbb12c509661ee810102c507ce1a6830503e6138c0f9830506c221bc0c38b2715fa2dec60c8891127e2e6a0f9c30503e60d8c54e41f3860a21bc19992c30bda055c9298361025207cc1b78a8f14ce2b9c5658ad91206162412c889283e70f3c1b181f2879f0d841e7836314cd0f3e96185ed13260d8c5478ae715c60f3c41c455983162942199c36314a10c161b2830506664b0c8f384751e6e2ba41d68187166e2cbc5dd8b3286670d84182816323ce11d40848f3706661b340c38afb251a2bda199c5591002061c1994801830e2c944048b788ab320340c3928d16de200459041c38bba20340e184be860b0d840b192c3021217b41b184751e6e2ba40f983ad0ab22a6c54f8305152d156640a928d14ca293c546855915c920565258adb14c2156454447f78eda1eb43fb8755279e4912404cc1907a221cc8fb455982521564446480198320f44448893f237112de25b880b0ffe2dea3fdc25f206906ee0dd82788f9f2cd45bb84bf15f91f363b78e788f7730f43f941bb83762e1c31f47b1902220145bd40918c4e0242067ca59153a1a340674333a97e203419947a385d60b8c5c9479b8de2217a3cad0ad06f240923b0c7a511e91cd63cc87a50b0a001c397cdcb1ef63d3c0f78db48e0f205c4088c9e852b0f9c14a46e78e1e4152372c3f705390dfe54d83c3151907360e682bf1c950a761bf829d10ad137626384dc826b141c09a44b5858612d22d9c8050b65073e09d81ce8daf0b24a5443878d8a0e1a0b0c02502c11ade409896e8d5727244cf4697818a02d4601467f8f764882326d285285e3dda30cc3d1107117fe4088c6688934d3c0ec8137089116de4028ca08017002c81f44eb8fea002a151c2a3233613aa271c1871669090645a824114390cee1da833a82e704a429e814d0b16113446e85b710b6138c0b945c38b822e2a2dac191032a2ae22cbc68d2495165636a91008acf063c56f455d831e2a9229ac3fd13cd147640885dd140a4f4228ac80b01f514460c78a44826b10bc2c5844d026908863fc822089771274226850711b622f425d44ef9cce364a274c1e91bb1131e40c84c688d31664038851d08d1137666387f91989131e40587ff199110c62188ae30ff22b9225bc43316ed12a64058ab88923204c57342a198da0a82245c35b157510ce3fc8b788863202c3ff8ae687e31ffc1f841df8a4e38720d4c5e103bd05060d4814086e30dc45714429845640f21f0c3c11d750f5e02d805f22310f360a687b08797178c0ac859507ae16d449887ce86e3294407d8aca86db0acc47d4359954245fc54a434186822f743ca434181e603840768d7a867b0aec15e948c86770f341e58b1c8337066c66343318b2e231a185c0e901ee3a8a167c2cf01da03cc6c342ff95e24d245d242f585ea361c06a8d9e85eb039c06d8e36859f3a040738de8859b2bc40c18a5c85430a241508c788513157414442cb8a4e1a2c038856722390a7699092ae852f17cc4704295a54e287a148c07116b10a2669e8b2c850f1dbc19842838eaa2b1213ec189148d088636983e0840b185c8694201867e0cf20fbc5230dae24ea0f8c189148107ae9f69195095107860c78a4a83bf178c56241d381ca03c46bd41b781d638ca0cdcb5301f632ba0ccca21148505de0c793b082eb17a487485710c1504162f4830b0c1503460c78189147103060c78189149d026603780731581022e76980d31ca500d601a80f51e4d00d606f80d31d6d003e0078e7101be38c2007c0d301d63baa000c00100170264007800b006a0ac44e8808b059603049a74099801e002c01a82b101160b2c9a7945f06b222a2045c00f03f600d6007800b006a0b2c04c934f0116030619d829c8117003c005803501324d3c045835328f90266007800b057a200c4c7408b801e002c01a8959084100d60078201052d002e007800b0d3a00d40fe82fd0d3a003c005803503fa145404588a8806b1a74005800f006a3534692867d0d020264060828928fa066c1a494a929aa10cca6b40c18132003c34e800b006a353433f86810cfa017457f8d2506be07dc04694d50b56263ca54833b052a088406880c102890266007869d001600d46a6867d1a4a517c04593510d9a0b7429a408b86b2349201ac69d0402003a005c08b001e0acc0d0869d03fa26bc02e86b713a2022c178849905e6003c15982a70132002c0db80348117022c08284de828b0d040f0410581162c0445440c192d2351a045c00f013203040f8810501162742082c10500ba384c3ba82bb03ee263a082c05d057e354c1af8431131d022e00781f100ba030404c835903be19fc0fb808a8183003c10081f081330264005800f0cf203f4060891500160264007867901fa1a741ac935c8183002c04c800f0cf2195c08286a68133003c10281ff03e1022e0cc898e806b13a42ab400f8c32022c0058035018221d426f81f9001e05d417e82ff04de1c0437f83e50572170c05a87b31ac233e44be400f806a)) (q (ReplayFast.packedGroup 6 0x1c5c85745699c4a079c7f345598e321c4c7d18fe303ce387a2a8c70f0e26431a277d30d20ca436439990cc89cb139482890590e26416a272c4e50e4a1c6482f44e58dce414a219d38f0e421cb486844318e361ccc86444218e3e1cac868414f9cea38540a78dbc8837106c71682671dad106e13182611c790f9e1218e430a9639ba1eec25b049e3cfc2a58ff4879b128426c43c384ce418a1c2c2ad055626ba1bfc2e70bad0dc66ea8278869b060c21842f182ae0e6216fd2310de20b8c4b542cba76e056214cc2e30de217fa14ac12729e50a469988a4c851714a43cd42538a5224b2101c61303e713bc06e80e91c81076e998925c838b1b4c10192ce83873d7411e41a980fa502a0b9c5e70c1505063fc8c9c82532f345ba4111a05e0df47ff409982e6474a036c3650132453c0368361299e0d8c036811119e6064457141118132050404c93cb06c60d84896806d0386221c0f9811108320f8c1f382df101a3f140df8c8303222a6a088d1c5035226c444381f308425234178941902521ebc08881c50322320c67a880918b5071656e8ae509ca0dfc93e8938822343a42c185810ae252349538887228a1fc43d9811125420c549e288252785070e04c93cb06c60d84036888703e6106c20f948d283204a40e182eb00de06446f48a2b1452320c1e1829518b5070e54d896312c20a541bf8299151904a664c8191154d01b604c914f00da02648e2888703e604a4145912d06c24f2c5e58ba1179e2ea44cd899d1786176414a851f173222fc1e18bd507d62e1464a82ce8253026409481418fea474445441298132471403693cb03e61a341b1912d03c6221c1758129028201bc0ed85290a4633820a0ca9d15be2b6427285d9150d04a609481c3028104a60e18aa880db02648a7880b01320d84896806d06c6221c0948191173e2f243b7880e825329643ff8a6080db02648a7806d013247140f1888703e60d8c9e5880b0d1a04a403782eb0386076c294852318fa165c8e88ce283870bac0f1912d0836070ca4690e90a0a2094a0c8571274d04a634681e300de0bac0a081db0a5204a20a0c2eb00de078c20d841f254e5234a0c8191028204a62918c9280db026444391c503e60d8c0f1912d1362139409487af101606a49e5868d05d6070c0ed806d04a61064178948d21d215c42c08583038a4a843f8926125b60f7454541c5838a431a129c68d084219641d683eb23062b6a0edc1db0832523487494190ae215dc2c085831c3a389429b90bd277e02ec25341dba0ae4174a1b8df48387078c896841b083e209c953948d21d250642b885810282070c82881c5a78a1ab20e1c41b21d2160ca4692a7083e078c0a888870a6e4a840cb87f303b616fc3d9811102ce0c541908c0b070a36b20a0cdef1bda42f49df92cd0a6d04a654981c3154902661a68098819f033c0c884e2819f156456f4099a84a033c1b1927324ae033c40b836306c204a42f481410fea45bc30791af04a615bc0e2809915f6293c2198291106e0bac6ff8def0f8210647118c110fd902661b091af03e6060c55383c5013105061b18361102e033c094814115f6293c03782eb059627ec35688371c4a107c6f742cb8bd2242c8d793b516be208c5b387d116f105060f98363019e205c09481830bd20d845538ad7078a026448591af276a2b244118ad1079a2b9204cca6505d627ec04c86ad108e2b02094d25b15b9033e1b180cf0252202c54e8183166904a606787f5102e0d8c1b081f30252202c5b98b4115fa29442f4916f0c1e094c03782eb0d1a07146f7841905e22074705412986c6205c067876f0252060c3fa836102c604244058adf14ce2b6440085e90c1e46bc346853d0b1a14b42828ac3296a2b4a067c36306c205040678b35165e4edc16540cf82820d8c0c180ce85971d5452a894d220a247422540cf86c22a7454b80cf02c624740848be48283205c1b1836110b60dc42b481270b36058c08482cb0f9e2bf4037814085971dbc2a8925116da242c1658b548aa306a42cd876f06c2210c57b85511589210e3d7876f0eaa4914926891d0c2e1f2457a86d30d1a2d8c5ae806f104617a48b7860f04a6217a2b4c37114a21ffc5254371830603ec42d83c502521dbc1b093cb02c60424421853d0b1a4a341b88adf14ce17bc48592530d1a2b0c2e880730a4e15a4603852d15a5210e1b08ad514c22b14175868d121627ec3568abd1085217e0e28e2490b71dbc0f9885b16822f8c59d485b830607cc55487ff1545205e1b188170c02497240bc363102e28fc42d818b251d216e0c593ef0fff4edc94645978ffe165a423c68f1087382c20c8dee907341c41be9018903b0f0c593429983c60a6232cc1e30eaa1a34833865920b90b763e18e2685330b740df8fbf11ee4d4c9a78ff3208e0a6477a480d91ee4d4c9a7880d1ffd20564058c98901b419414c8f008c3317442e084d487bb2b8430c8a9883cb07941ee94c918d120062a4860106e22b2c57187f5235e4b5c561943b15b11546175880083e72e9c0f94449a092383c0748eaa83cb0f746e281e51bb10f766fa94c91ef10f6e2668278879f45848ea41f387b60f741e7836507b6221c1ee8361089238449d181f3225a09649e586270c72265c4e5895f145616a40b68769037e32540378dd687bf163c2a843db86ca20341ef83ad2586) (ReplayFast.packedGroup 6 0x1b403f825993464274760825904b606f417990608473189c31a86e1012202d4215852f21f2295c15c82c5048d06fe31384ab0c6a1b840488639053a1da405a842702da0434369923b0c361f5485e821720c105b631386350dc218e414e8769004e01b403f89a304724274814824f1d81043614e89ef13d2486c4f14091812205b44f9829d13de27a43aa81bf021a279213bc29d0506283a134c3430bfd05b60ca816c837f18d43138f3b0dc61b2c255830704ee06fc31c829d0c4e1da431786a3012220c48c690db1d8e1f740f184272182191c11f868b13c61bdc28b82ed012a3ec48338269205909de313862f053a1a8c048883102da09dc8c681bf02de12bc75e80ed220109de2ec85dd144906fe0b6829d012246344f7947313fe0bb40c9948f12c60d9c4cc416d837e3cec14e8091231a27b41768a2b02da18e431387691062419c0df86350c5e1b8c1358307120a27f486d41bf941a0a74515816d145e0244086d18d0c72189c3b486350dc220c43bb40918122043414e8a2b02da01b431c86270ed202d431a862f037e1b8c269852b1e5106fe048810d053a28ac0b6806d00fe18e431387690c6a283437480a91d810436517806d0daa01fa048c06d0c6a189c3718297021a0a740488827216e268c1de416f8d1612ba048c06d0c6a189c3718297021a01fc05a809109a6158c282852b0daa0a740b78a23037e27720b7c5dd0b2617c4476861727a20dfc4e9409180da18d431386e3052e04344d183bd012205bc52b9321083e091a048c06d004e18d431386e3016a18f413b824704720244062828684ef14ec086806d0c6a189c3718019052e268c1de829d084e18bc20e8259037a26e45e292ad272243a413b43bd80da01fc31380190c6a009c761909f04b2093c12d81bd2056499c8314385853a109c51183bd141d0a5e0868297146e289414e8a3300da01fc05a80190c6a18bc31388270dc60f04173852926f223c448683bf09a614ac3518a010d16490482e85a905e60e140de85d6878318d431386e307810a5e036807f0c6a189c3718297078302a479d8a10852f01b431a86270dc60a74519807f016a0064014802700420b9c1df84d30a5628043458297031652ec4c243bf80da01fc17386350c4e1b8c4d58ec3083e3a221dec0a91ba50e560c7895684eb09d4672436f875a36fc3c6435793c202d214ec357053a4cc41b28955229e06544af4357853a4cc41b28cb512a90a7614e85e924920a742f480b50bf60d5c0a892c30b610d5e1b2818f202d0c1e05a8427085617bc458429d86ca063c6314297832225744ab89650bc21652143d33104ef3f942c8894884eb296ca338e8e84b301fc31a8027031a3ddc1c28238848f091c13a807e83bb02d4213842b294106fe2c4851c835f17442e0853109a9063613b885d00fd05360a68b1b187e0f0461c414d829a0ef4647414d96860efc59c409987660ec4594407f80fe02640c8933103ba05340a891e307e206bc04c8499150229f41f58a7f053a1d5453787af0a52071488381bf14e901fe9988099035e01fc0c88a8080ff02642ad83f10b1229fc1b2807f0326063451d81510dca494c5378a75073e2692129c7b702ae17f4923839b07ea0e520d7c60f035e077603f8195013107162c485d9038906be0ee81af110e02641a8878a835f0a1c475885504b2126414b81af050e23bc47382590ee2026424c8a7f032228ec922836f162506be53f825327460a1c475885504b21dc424c8c4d239e1bb40d78a6b17721bbc53b4297911a29fa143c49901324de4294809884b3094c04c81af14da4e8c1434253813216242ec849904a62fac294818b0be22c0c475815110aa48c45eb83e304b1094e53f87ad04a61dc404c85890bb21264294818b0be2184c58288eb17b2054442a92930f7a2fea129c771013216242ec849904a50a1e0c58b0284b3523494980ad0b662fba0eec18b013106be0c88098829b305c04cca7f035e183c0b181090bea09640d7860f14fe058c0848a55220a247446b911f0eaa053403f88d3013212643e686a917ee0d5c54041af82c609640a6807f0a9206bc08c8a7c835f09640a6807f0a9206bc61341bf821247ea0a6c14d04b106be8a782588133096404c807f029b453c99894ca8133096453f82970f5e52cc1f885e1104630ac4698d010a924cc424c81dd035e28ec3488a7d14da17dc07d814d078a1dbc53a852d013229da0d7c2591a02152461382591046077468081af03062c0a0d7c25914fe52cc1f88755104647bc2b785e9093243bc946891b021221e40b385d30fda0eb41f48287035e06fc1b08306852f096499894b3104617a49f18c2b07e2234c6808549093229bc5ff8b05024a03ec0ee8bf917d614b43b7829717f507963b081e484b309649ed86e684b34cc453d8365184612640c18b1104b2221c8968bfd17e20fc453f876f0eaa17843d7928d248a042448e91fb0c2e303c3e44259a7b6269c12c46e7a66229ea32ccf3d0f8e3ce2309c5dd27c9183ea1283f18c26183c60d807f07e2453c58743f18cb230843078c1b0a9230744698a7f0f5a126407d8ac507e230542969153178119663078c1b0c2601fc680933117822c3a309c60f183617a40c48877161d183e998819114f110c616c84310865175ea6e85d71f5609447b545d78492098c81545978e22))) (q (q (ReplayFast.packedGroup 6 0xaa2ffc09b0bfd18561258614864f092c19341c590220712134c81104d10b7e3fc82de83a714140e940e581be03922a8c7110aa119fe2f087f6807f00fc8bb41bb834606ea03fc0bd00fd0fb6942827086270fb4a288357072e19fc18983428e0f0db40b444bb8be612ea0eac1a103a909e67bb82788df716fc57546c983d2373a359c6b30d922da2361c6c3093628f2035c06b00551bbe1b983ed11290b763df86ef05ba38aa377c7c10f8e38a20cec1b7033a1bbc0728d9a8d4706dc00180e503a6366a0dbc6a3036d0ca608e81130055009e089811d004d0c5618a832884db175c13646f79d6a0974742427f855a09fa377c1d3142a06720e9ca1503a506ee33981ba8287196c0a146d78e161b5a374c39529491b9e1c287f281cb039406c8d828d47037c35141b7a90e03dc0db46e5831e2b5230ac0370c291b8e00288628c2b0254065883f107a44bc89d8e510c2a088a36fc4cf12511b763c0834a8db31a5c23546a9872a48120c9ca4b03262db2353c03103551a8e50a948701a63a12348c6630e811396331864c88670f8c0bc443189ca10c4393843289cf103427342f38d060d0a11fc23f05e5193611f9180885308fc5864253847e094a03fc42900fd191e11f864c86e30dc403f463fa53a01fa1edc3db00fd01b6036807e8c7b08fc4514639847e4d9231aca1300fd18be11f8a308c4f34a403f461b9a8201fa20ec41d00fd184e11f8dba8c1f345c03f45ff847e219a2fbcb8f00fd17d611f8be88be308fc47945eb8eba01fa2ecc23f12f5142611f85088baf08fca1745b9847e1cda2dbc23f162d16ce11f94b08b634ff403f40a1847e02822d4c84900fd1656604807e8b2308fc9b145639a1201fa2afc23f2641152e11f91328a7708fc895451d8dba01fa137c26f00fd06e60dc807e84db09b403f426b84d601fa116c22d00fd08c6118807e845708ac03f41b5836a01fa0dec23f03790be611f82f8846b08fc11a42fb847e0bea11dc23f047509e613c807e89e71b7c03f427184e201fa177c2ef00fd08a6114807e845f08bc03f431f863e2df403f4019803201fa091c1231095027e04f816887cf0f9c73e82431cd10f9e12d824f1fdd0f761ee825b048636021eecd83049e376a1e3c8a107ba3d0c1e382451e82152c80343dd87ba0f9c3ef4005a2a200120ddc6c50685006600c81ba89a700649fc44c380324b321e7c019079d073600c81cc895f006438e41d580320752253c01925a5126600c84a688d70064235418180320602236c019199510ae00c84f2884f006472a441d803233e2206c0190ee50e1e00c83868817006460243f180321bea1c1c01907050fae00c8c0c87c700648dd4101803204021e0c01921e5048e00c8122877f0064487415f8032057a1dec019241d0e5600c9160870b00645c1437f803244821b6c01922110d5e00c87b88687006431f402b803200aa19dc06d00fe4a1420f825984b2404c73d82611ed50b2e88282ca847317ac11c826304ce394a183cb6d01f633b2179c07f031a4c247bb4161803217bc0b0429d88b61a9a14bd47d04990a1e19d93dd16a505060a088110b6d0a0e33e836c84ef503456f42739ed2098473b41418282326a12cc2590492273212ccf8d049e396a126c24d1f1a396c1338faa849b0934205909e849b098c1308ec284733e741308eb483ef16e42e3816483bb1c1c40a8c9a837f1ec40c3947a82eb1464291852919b505be7fc8e7304b6402a0b6c7b726dd04360d1819f09864a1403f40b584e6093403f4091a79a01fa043c621258d00a66bb807e804f00640d1923e804309847b24019a84a043400c88130032043414e8f30803302d404880272422006401085e908da021c313862f053a1a8c0148175037e01c40b68e2502de28ca0dfc027016a02442f4846d053a12bc4ff416d805205d4293807102d905d6013809124220a743ed896282db00a405a8091004e484400c80210bd211b404386350c4e3874703852d0f8e1b847144029816a02440139211003200842f4846d010e189c317829d0d46043431c8769084e436c71590c108c60e52013c0270122189c31a81dd0dc1009e048829d016a18d436c8027287e14bc11c855f14ae45d40ba4027821a103414e882901221b6431c86270ed202d430d8029004e27fc50086d3095e314c84e839f13a5009e04886d9021a103414e882900521fd46298027021a0a74213816d073e1b4c8989087085e288a0b6c29d13ba486c4ec40298c4e024405a861b021a18e414e8769142209dc50789f90d16425c1cf8c5313a9009e0488601053a00640148027004228cc50880fb229e2612086c091016a109c31a8627021a27cc512806d00fe42dc3748a11135602a40fb8eaf0a5e10bc500410d821a05b40df806d00fe1b5431a86270dc6024436c827700da01fc1de80a90f823a6a0dfc09100da18d431386e30db209dc03f829d016a1fd40df838503ee14bc4ff41bf812218043aa80fb229e25fa0b6c10d053a25d44f7410d821a18e414e86270ed2006431a81bf05062794370806d00fe09640b64283812202d431a86270bce1b6429686e300da27da0dfc09103ba06fc08680910c720a7431387690c6a2794370806d1046268c87041bf821a0a743fa81bf1016283a0dfc357012104362558639053a189c3b480190c6a1b840df8239021a) (ReplayFast.packedGroup 6 0xf3c42b41f987aa140a03ac07513a1027e03689da80f701b49ab407580da13ac0fc87c30f821e4419d84df00ea1a843fa88750d361a542368757082a1e9c1a98811013e0fd4188807b1abe3fa204fc3530eae027c23a8e20813f01b4200807b238a027a0fcc06d03f213ac20a85b5198107e6036836b09bd049e888818c813f2f6c7f4407580da137c1b5806d09be0da4036809f00da13ac20a8cc10f821f1455a81f9194601d42cc84df06761e9c1a982c7024e527442593b706060f7a19dc06d09be1dd427587f50b461ea42d7836903f2105419d8ca319821a3c3e0806d156a328c03a808d1c450cee036809f902216d2036c83d00da0cec04f836510de22a2036c80300da093420f833b867601b42f49211069a0e3c3ae83e9a58605021c7c8030ec90d362a483e906990cee401838f07d21524908834d06750e3e1b1875d0bde027c0ab929115561edc2a683630eba17bc04f815725222aac1c7831907250e3e04f880300da0e3c20c8240883f1f3404f4363900606321b0c4b903550d368a7834d096d0c367618f3901a638a213bcf1b1e321c5c78a41dd8df64b0a04fc361013d06fe348878f0d761af444588c90ba9027e284809f0cc620fa04fc09f07da14243ae806d02830c342eb409f8a121d742f7806d0282027c2eb4141883e050412c806c828314243ae814103ba4cc42f78877037d0776998841f23a213ac3de806c828313ac03682770742050420c81dc84ef13ac284875d00da0d8c8e284e304ed077642481dc8a13210c998806d0dee106440184eb02c6063408e85090f791bde036841f10060932133c2670ff63a5a133c2670ded1c56829825b1d69108621087148ecb093403645df8946511217fc2ff1756205a124c2a1080a09222acd4e901be1ff2283c15528d111366e18559029d04ce09982b5254d015e32481e900ad10be242931726161d94356440f8a0e1274226853d0bbe10bc20743bf87f60efa414c7e50d2720f441441ab9d3606ac0769038835706ac74d816301aa1a4c785485da29e03320d5ce0101ce3a6a002c031000a218c0d5455588b615522abc83d10610956971855704aa096c72942f38aea0bca42dccbf03224cc455b484b96b632da2e0c5c10b9a055c38f480988c6409a3ebd16528b11b761ca86dc8f23212c26f44218fae1cc421047158f22436486a871520b90f3e36283ce8f231e44831870f0e4e41923c4d0ad082242423c1c65f0f610f0e40483c284a31e0c3c4826704a239c2427ce5b01ce3712425c9d110931fd45de89948c73083431c48479ae6247c6a8870f1aad20f641e841f1087200c13c483f8f3601b225dc25b1b1d097612e84ba907b01b43ae925302ae107c0b181550642191a3dac7b51dca093c779472b9fee093c742416f82de1caa136c5ef02d24b0c0aa826c8e372f8438d87270e2a42c238dc71b215d20de0c9931d196d20ae7248a42904f06440ca8a5c85e715cc2a182f2904b3ad4759870f1d6d208e0ca8b72903b084c07c471b8e3642d20c9c1931695205e99d8aee902b205439287191f5120567ce870f1f3d0fa641183e88857055c2f7842a82cb0db40b2480d872a1fca404c80904be096c84f48099d8609747504801855a2e04418440b87c6102a3cfc79f10611b7603487ea877f0efc36e47ff85820b14a2444dd877e0d2a263c3ad295a1e32138c27108ce09e2254c4a9156d11e626e84c7109d092612484788dc71b8c25946c9833e068c05a46038d92180a3eacea91d4a1c3c75345578aae3a12269c4d3280200aa08bc1170e0d1f463ea87d08fef188c11d46a987ea50a2119c1a304661aa20f7c1ef1e951ee61ca87ea8ed3068469783c08e831d047db81e71bc51d060fa81e91b8d1b263648fd703ce382a364c1f50d91180e7c88f5303de36e2131c7b90c06099c1318e4e8c07180c7c0429790560a5a39bcfa71eb607bc6e2448d9cb6035476d43c5a32e0ad437543b9891a0ee45a783c518e912361dc8c8c87d3200c1f4827907d201b420c848d06c21da40c643e98eba01b42f3916f0ad615bc3a0866307d21fdc3f643e980da17f420c83e90e6e0fb23dace331c6a090c71847418e8219343da87ea8fef174c46847cf89da12d22bec7cf0afa096c1308d2c82030fdc08081628fe346644ed47ef8b9a1ac41b6406b8b9a1724051806a8fbf1f7c68a8d1904ba34423efc7df12b6351a3efc25b04ce35523eec0a300551f6e2e485bb09a909263ed8f6104c209223e7c7cf0af905be0b7824f048a40da3edc479049e09223eaca5f048a096c80347d194be090c737472b9ce61cac74c424988f239b41248e4e8f9f344412a8d0c8aaf40d41308f7285d34024174903484e7155c139824f049239623e6c06d11820eda3dfceef1dda1c6477547bda6e6033a3dccf931d4e098483f47618e4a1c643b044c19a0e13041f147b18d7e1d023cdc4ad037917c635f85f080d715dc2b9854500d51e2e153818c8f133ad412790208ef7058c929804106d91dde3b981628e0f17bc38347738cc6011c0de4769855a0be2246c7f118ae1fba010c48d29e200823b0cebf213609847d4473d8e7a2dac0598b288ebb0edc036473781420e3438f472d9be212ee1338d82881f103c3c484ba8e57090c743471f814216cc47f823480430084739441b88361dea1e1c00b07863a3a38ec3bf22f2)) (q (ReplayFast.packedGroup 6 0x134412f80f3097210ec33085cd0b8e05540a9815108520db4085890b16ca155c3ae84790eea510c5c0809f074e0be415793c683530d14268825f01e606a421d84c909a219842ec84290f62228c2ab875d0d7611e43ba84b90b9a05540a9836d02160e9c35587fd25fe138413941a989a210ec264866101e6169407c85d908521ec435d81a906da12e20d4c0f30352082c28c92fe868b4f840b1425fa9a2000212bc4950381091632e879a83db19843d841e58f6e055c36f40f383ca03cc0f641e59bce36140f28257048a06ac6db878f1bb907966f3825f1b0906be6f48e8101a63bd2017c163035e010408c9419005d027e4398185159d00be0b18119005e079404f42cf877a140a0f2c163023206bc020810d29aa11aa0eccf0101aa3a3a0d7c1af06822ef4017810d02c6044c08c8321023a1a5c13c83ed117613040ae81d906e601d40f28826846f09e4a1a83ec83bb1fcc1a582a083b3058c03181d9004e0d140ee41af82c60464017809e811b2e043ae402f91a2200c13c802f0bd24cc4086816300820db402c82cf011a01741f686bf0b9a12b40ab85f90ba609c4a0e83d3035e183429786930e060d4c11b82d487a74cc4492837308ea1bd20d7c3d3005d023699884cd035e0232167c7f70c1500be4688155021a058c017832881870af41a0402f91a2173425681570bd217e42e9880304e20fb413c9331229e0d04017842305820b3c061865711ea0bfc49294ad06e5030e08688d1095a004440183ed0b9a055c2f485f90ba609c41a082c1059e108c8a7802f04f205540b180c322de12bc2b782a106321372061c3ed0bf209c41a082c10186108c13c86bf021a1dcc11287f30b4e1a4a3fbc5a501191dce977840d0d2512b60ab815502c6191c2568773037a1fdc123466f8cde07a49554757872a1d5a470c7eb0da61f12413c8271136063c53140d181a20b3246ec7c507421e0a2d1c1830b45236e23181c091af06d41b948d384f250841f6407d80fa0702463c32906321bd2461c23d0319113e22781c0917f4cc41b943ef8daa0fba45ec5a5038122d6a6881c091630b1415c83ec8c33453c4b980cc828f17f40a386190a3a155c1ca84790b0922b619f879906e5216e0c185f480db01b442d481d80da207241bc06d106d09260368248905701b4415480180da2002413c06d104d064e03681928f4701b43d144c780da131a1dcc06d07711ffe03687fe895301b4254448b80da122a14bc06d052d1e7e036879e8ddf01b4377428780da0a1a1b7c06d06dd0536036814c851301b414442a180da0a8217fc06d05fd0d660368358866301b4198419b80da066a0ccc06d033108de036823686ab01b41aa409d80da02721adc06d06b522ae03689f68f1b01b43c6482180da208240dc06d103516de03685b6915301b49ba459180da1642451c06d1a69227e036931c913701b45d8489980da264207cc06d01f10bf603682fc85f701b417d489580da31e2449c06d18ed22460368bac911f01b45a3488780da32aa440c06d18dd21fe0368ca890f301b4620487780da2ac243ac06d169121ce0368cb090e301b465e486f80da2aca433c06d18e121960368cb690bf01b465c484b80da32ca41fc06d198120f60368cba906301b4662482f80da32b2416c06d15e1205e0368bae902301b45d947fb80da2ed23f8c06d176d1fae0368aae8f9b01b455b47c580da2ae23e0c06d15691ea60368a948f4f01b455d479180da29723c1c06d15411d960368c8a8ebb01b4416475780da20ba38ac06d13e91bee0368cc8880f01b4203440380da100a37bc06d18911af60368c428d2301b4622465380da30ba31fc06d1509183e0368c468beb01b45a745b580da2d322d7c06d165916a60368b4a8b4701b459c45a180da2c722a6c06d16a115260368b528a8f01b4521437380da0dca204c06d081110060368400880b01b4202451180da331a284c06d197d13ae0368c4a89c701b466144df80da31ca25ec1570be912e6464932b22c911e62d585a087df0e8c0d543c3892607021cbc06d106209d41e1878f1469020e04181c08613242c0e0415d82ba0fbc184839688db127c20fd203038110666fe8e0906ee245a20ac4eb21110eee2939332869b091c32983ec83830d341dd914f0381102e036882d00010f7e36981aa869b0d340c48418877706541a6429f883a0a7a1a6c06d069a07040c8933115590d36036914f168a4cc40c18aac861f0e840d5416b87e651441f981570c1e18fc2d485cf061e05ac1a6840a838301b4651846d0382324408081c119220eec1968c7a877701b466c8ca30776335c66c83df082a33521efc3df06d62afa1efc06d08f107060368ca308da01b40e08cd907be4cc43f843df80da335c1ba8ca3083e42ac1b583df19a912de1cf90d305c212f223cc18f1945070620f81c106d633520e0c06d083e328c0e0846d83122d5a0e0c06d19460ed43e983752156070466b441f80da328c0c78abe88334cc4288441582a22eec8f18cd28383334c66c8c91073e07021efcc9118f6151c66943cf80da20c400042cd80da0b321c7c22b07d906060a8818086cb0afc05a434d817208ac881434980da11e219dc06d266229640c78b9c84cf099c38a81aa86474cc4547431186460fb43c1827880eb01b4a138074860717f41a487eb22920e52163ccdf07ee) (q (ReplayFast.packedGroup 6 0xcb6228860d04ad0a4e27a8538827b04f42c240198c4218942798018842f010456641b3836607c20ffc32d03e1077e30488bd00e2077a0e9c5450b921734350802a81cb16540f840e385da0b8c43c400581c6141400280e50a46074c71f80f11dfe0bf417d820903c6085c76c8f2f0e4a192479a832704d61efa0e9c00501ca1c84389871903a63cb477e81fd842e0bf20e9c7190e421414293800501ca148c0e982fd01de38ca0e9c1e303a63bec24282110b8a3bdc1f68ecb0f62145a0e9c1e305f607f4104826b042e1efc76a8e3b05263b8a002c50501d6037c0db803505fa0bec389871903c638f471d826b04de07fc0078e2d000a38ba072c7630e261c640e980d901ca363c6c682fd05f609ac13781ff03c61cd46be86451afd074e38c871303a6148c6cd8d7b1b4e369417e82fb04d609bc0ff81e30e6a36546cb8293852618523b1cd9101b236a239bc879073e314239acd8101b23662396c1f104be245c681837d0baa4fac6f04323806a01c4230839f15a61bcc191446190ee1bcc31f41af88c206ba395c4951042119238fc4470e3b11440e045718ae21604247470d83820f0c10d859f133d1bd6339829c8dbf0eb41bc842fa85207c20a1c143085d1b5e2f488bd0c15168e1cf81f08abb347c68e871f0f6907c60f8818f0aba168c0f846d18b7a4fd22d1d14f0b4515760f881910ab91b2624988b48d77167ca4e46ad917a124c30546ab8f0217f438e44fd893e13f20e6c395039907c699881f10d56453c2ae46ab832a1e0a350c22b014515763b293310ab91a7e22785008d3715a434cc44f0381162e06291a88adf1ac404244fd889e13f225bc56f1ce90ec61d884b6881f162c20746978552200234ac5c70fdd197678e83c288d711ac3e0407783ea01da088c111207d0cce1998ea08c27003436b40c3854e030a0d4c5bf0351177e2f785de87bb0f74010436f86de02622e0c5c70b81116e17687a28113116c044453988b614e2220c45b0881111e22d84468887116c221449788b61ab20e0c4970381123e24781c0887b10f40e0452b8a56070223ec47d038111fe23f81c0886f10dc0e0443b88760702240c481038111de23b81c088e711cc0e0447188e20702237c46f0381020604081c08c1b1a640e044398872070221fc43f0381171634f81c08b6f1a540e045ab8d360702242c485038111ee23d81c0891312240e04483890607022cfc59f0381114e22981c088a311440e045698b5607021d1c1e30e690a2e402828a860f01d418340198d920062094c075025107c60f8878286e3191c1b841cd83420732172c02907ea0e8c2b482e5103a40c22b4c3a3004114c61f686bf04f113a639b856903ea13a20bcc4c302f112ce35081c0824f23ec09344938a620702232ceab28de3c6a230c4611b0e03646cf446181be03ac71b41af9e263a8c0698e0881d306bc0698f171d9e3b7c78a80e9096506be7278e611d4a271c074d2b300ad03760d7846101ba03a471b44619b0e035c6cf445fa30a059a19bd18502c50ba640a81e91fba1c3c7ef425b86720cda121c2e90e56096c1218e708217124c0e0846108be042c6f6445f88be11946f54461892611840e045ad88be118c0014461a0a237bc230904c84bb097401041938326227c93445a5899a5162127c493049e070203cc079022d15be2b787a51f4115be0f387a51fc1093e01085590982093c80d45598ab2422a297c52f21151566759824f203d14be7cd82611d6513861ce802089771d845bf425d8e5a097425d44dd81c603bc72044c7841203e2260cead1b163acc24988da897314bc0e044ad845a0fb224ac4c7013111ae56f839f1549108e437819110c9106e03d818910450d866fd902f01d23a42147c361051d0fa62d681c087c317d40c387cc87a70e8441843bd913226341cf899a86c30e741d18c9a8697078c01742f98c3600ba147c83f07421d92143c8611e5509ce3bc8692829b055c1cd409981320a1c0a6409987c202640a641cd857607320f2c5fd03c909960da802e84970ca40b2420787aa1352085d04b08c64142079c89d06c1008613280208067133c1f4402185f20084401820701a61ff2010c2f90696081c01088030e1a03cc99283bd04f60ac4458827301f2078c019824b0216401c69d865526d500ce0548f831ea200cc10a828e877b0bec07942f981e60be471a83bd05620bea1dec0f305f238d40108e951006393432a82070e1a397c0f382fb0b6e09ec74e936b1a750d2e4018265031909161058244840f0994a7480f3040e03e217cc0ad0d39099607982fb05561a72010c0f301f2008413282070319099607980f903c600840d582fb054e0ab4155826505f2034c74e8e5f0da21c3c74c820b1c9a0d16018802285f303cc07c80210356106c786820b0e1e3c22132c0f301f200840d58d851c0609946db820b0e1e37fa12fc7631bf9027e024816280435094330809f227a110426687b1038203cc97f94e908ca18f4894802082173ed41258e5e813f027c2668344813f0d14330809f0c9a518204fc6610c9a0d1417c815302aa10ec330809f0c02097c0cf81bd0216510c1e7425f85f205540ab85d70b8e173433084d104be10ec97f84290aae1d741b684790eea0e9c2ac42f98cc213440d484b8813f19841a284d1013e06a62e585c50ba6184a04fc1a9068a) (ReplayFast.packedGroup 6 0x39c1d442dd80620b7417e80bb030207d400a846f08fe0ccc29b843b102a0bdc178875306ea068c20081cf0e0d0cce01882dd05fa02ec0c0801510060ccc0f8852b00ea11bc23f847b031a4fac281870b00264574442833905ee1d4a19cc5fb08021f943098200866700c416e82fd030207d400a847f06ea0bc417bc3690aad0bc603a800102f20bdc0d642dd8302210a05dc0bb238a14da05dc0150a5602ec0e641f99db637140698e5a82f30b7419980d30cb102ee0a880150c5210fc05d85770a8a05e205dc1f9002a10fc332864108fe00040c0803103ea01d423e846f08f6200c05d86eb05e2221466e884f01ce0eac0c7819508d5039e16e80e706650bc6401801508f611bc23e8031030207e421f80bb0c5205445038432817718a427a84c30176108424c82fd05e20ce419f878322350bc631484990c4a188c31083690f0a337c46141f9830200c4401855704f20da417e41cda4fe058a0c0c4cd01e70f8c0b140dd8d721292028c1a3039900c6401803107b6037400a80510b4a09e2028c43f11a500c606e8031002a11bc15582ad01e610fc21d8051069503ce0fa82ef00620aac154822b03460fc206ec031045208ac0fa801508fa11bc23f8803087a10dc06e853701e60aac0fc40f3802a11f4401847f03ea00c41158229087a10dc06e81a30a6e03cc26985ed04360bc2079c015086e14dc401847f08fa07d4018822b045210f406e846f057a07e206ec1a3055a0afc16182c50436060429b870105fe0372018c80301e600c41f682b706890fc60c08a08868b200c40292a1002a11fc17a40f3900607d440e82ef01e61ed450440f3802a11bc4018805103a14dc28185d10b7a07d417780f300a20bc622f862c81e70bc416b8015100620740fa82ef00ea11f423f86410cc219941f880f30eba0ffc50440f381e643743e382dd1f563ce47f5834521bd0fc65e781950ff50bc600a846f1006201440e85370a06173c018807508fa0abc1788661011a42cc85d870f21710bc600a846f1006201440e85370a0617440fa82ef00a219b441340518ba216f493f81668063200c1f681f50062200c40282ef0a6e102c0cb8a088063200c1f683f105e2200c402827b00ea005423e847f05720acc29b87010eba3dac6f290271de23ee401880510cdd0fc61d681f5103a0bbc1f8945107790fc64018805031a0f8c330853705de0eb40fa801508de200c8d280910dc219841d684a5011a1ed41f882fe903b200c1f642f186f207c41d682f10b96055c95d85631006201492f818c8e8307c495d929083df1d046d881ef1ec920068d2808c83eb07d40b147b58556031440285368697140c29b41f583c6005423e846f08fe11ec40187b505d60d2c17e8cfb03ea20021a5c7b5002a11bc1a582b105660a9c40a81f90a6d20564018805899a06320facd511a5a07d467e47b583c6005423e847f100623d403a84e9100a0bf45de87b50319201602494250b4920060a294328fff086c01747fd8a7e49fc46f47d5a84a111a269c5d102a6134a316cb89104d165e2e9815702a2208200ac015100614e43b384cd09960f6c0c681a30b2e0aac156947502d2027c1b645979182165a309cd1b1a16034c6954597900606340b180490b2e048422345978c46047e834823c802b005433084cd00ce047c22045559d7a3ccc0698e24802b00542aa81628663383475480d31e310c5659f88130661005600a880311f206342f4906925864f2c11e8623088d09de0d1870b0c2608f42008623094d005640188f9031a210c99882ef002a249411593cb088e18a40b188c706e50056998884305de253c47c8803229e063415382a904520aac156801505ea0a841a98692802b453c998894f0ffa0d4c1508465002a1f5413b859701a6383200ac65b053a111c316801500920c523fec349092e119427482fe82ef05dc3d1470d9ae235743908d788d570db43ee44b588a601f40e5870c83a317f420084b5039e1aac0e8838515e504563ae87fc803b007408a81648ffb1c2421043f787ee07c23fbca67073e1e423f7c68f00e637e46ff837d1bc51cae066872a8eaf10343ab47bf881a0e5434947b58d2e1d723d1c7c503061532068d14f01a11e6e99880d087c704849f0413780821a52013c3e321d204dc01347838f460f8a3a9c0750f0600020bec3e30272054435f817d018a52f21f1d0e9023a04e491483e3033e063431b86290ea504e68a780750f6a1e8c8e290e9027205d429b879b05fa0bec5de938303e206d40c6941d281e23ec97e808d27851e6e8e2914f0a6e05d43da90e9026e465c0a8879b02fa453c03a82b9177a02344db47b58f4647141f68247076e09923d1d0e9026e009ca46479b8082021410482ef076e08e23c1c46506ee3c0c74880d31bf51dce20c825f035e19d61bc800e8af7067c214818c88a314642948c80853f172c14f914a811b02342ab429f8b9e172c3ae87b30aae15ec29c829f08a115ee2e58ba30af60124330841d088e11e433a871c8ecb05d429b800288a3155c3ae856921f90a7e2378451053d1d8e80e8f6b1bca3ee40f385168e4b06940d1945103e226a4392837906ee400a392c1a5034651440f8883913511a86291852914150d86224837706c10ee634583b88c8b22f42ce84468c1b3c9c791870f1e49171672b80e71b81165611683950ffd))))) (q (q (q (ReplayFast.packedGroup 6 0x40e3e5860c8147200c00882a7031a198415782b10342027c177801502ca028c8ae810302f607c4095811b19fd04ae05a81ae82070a9c15782b1034201740eb81af016a03440f840a39006063433081a1002a1344264851d014606bc05a81f10ac60e4c081812b0036055c3b4412b82be1f72051c1a100ba045c67f403b8342074c2b1815f0782028c3b4812b0075059600882b1002a0a9c1578165013e200c00882a7031a19840d0805d004d05ee330915d0a7e158c95d815f24bd05960d780b50e8103a689f81f0816b000c33a825e80c3169c3d2850a80a7457422385e709661a4c364401d872a1a0c05a401181d2007416880150022014c4d682d5045600bc401821b008a0164299824a804f14cc0b24011804e03a400e82d1045616c416a89ad100612b40089425002a1214222847100a6072c401827903e207dc02493e123660324030817b187a1fcc12d85b70a824cac4dd425b802a11140f8869306920c641b041f7802a111402981cb03ee237c36884fb01920e9c0bdc40d072a0e0c96a8693069205ea008c02701d200742d881f105a208ac16a801500a6509498b8447002201242bf86771b920a748d287f30a4e0d7420c82a1061641020e5c56d090200442a981628023110422391b300220322013c0e9003a0b54013816282f71d241b0401d81d2007440184ad02f6200c1f681a3002a014c0229317088e457417984830dae10c4022805300ea13bc3df875d0d2a17f43f09164803b05ec02285ed10060e3c00a8053095a04341f6801d058200ac0e5930b00ce12d401741cb821a005402981cb0d8207763df83d68397017c02d801500a601d421b810d23c6149c2e3828709ce155a0bdc80307da005416086a281d3200c00a80e9008a05161f682bd0d4503a60d0801500a6200c29983ed057a03a40b2805d0d4503a6401838f034200bc0e5832881a30d5c04840b5872a1b9a029c6610cb610c200ac80301d209e402982ef0062005499880d0802b03a4029801508fa11fc4018145016a07c40ee88f5056e05ea0eec2b306c905ee47a86670c060ab41bc81ee816b051401882730c0a03a40298803045202d415b8304828b200c074801508fa11fc0a288f500a605ec30182a9031905ee0188273028a181402983ad04b615dc2ba85cb0b9a05ec04881670632077212dc01508fe11f40188273100605141d6860500a64cc4237847b04b608a4182425b8cce078c2fc81f106ee09dc12d872e84ef0dcc492914f054105160f1803101d2014c99880150bf211f4237847b100609dc05a884704520aec19e81450e360dcc49282a084ef03a402988030f1509ce00a803108f647ba11ec92505920dca118c7f90fe107d6403881317a9074675590bb1c1e3f647cb89c32031030e13580c30ffd073633087fc816302c42d041ad8132101c19841818d66202c3fc8c4f124a1cf2029c015006217a4029847b1c2d047e0ab842c80a700c48a780e900a6005401885e9266212e4249880304f2047c066817701e6060c24d88e108c23cd209dc13b0b0a1e0413940f38b42223c325887481d30054018849301e5014e00a8031092603cc401805304f101de1cf83de80a7005401893310972124c23e847f1006453c074818100a6063c3614053819a0bb40c78189149228f49a586f3119e3cbc6d48ed91e1a220c03b841100a60a920c0c5e9023f09fc0c640e9831e09f2073c649064d02ee2fd85d10ba6055c34385028063509400a80e7006214ac0e640318a6e132c01885c702d100c607385370996005401881810176200c13c82fd03a2063423f816900ea174c0ab868705ee1caa073c0e72586039c01888030302188c08f818c81cf00540188803030209e417e818d035a02ec23f85bb0b7e058c073869d00ea0da42ab81f481cf005421c85370bf6190431181ad017600c403a847d08f6200ca5e809b018e0e9c18c80e901ce450c40d8fa683eb05e420d41d180ea11fc3fe852b05ee033430941ad835a058c4018181031a08c413b80bb00621b1c3628495002a11fc8c2852b019a0bd20d6c803030219940c6803103a206b411e801302aa494c8ae41ad8e8e1d140188803030209e417e80bb035a450a0e8c803030219940c6803101760054237847f03a20b3c0fa8075297a02643ae8464859f068c16e93eb297a08f4167815524a614da16ec31b248d07460188803030209e417e80bb035b06b43cf81d084ef06b405d80310bfa0054237847b0802232410041d1900606040c681a30cca00c403a801508fa11bc23f847b03ea4fac13b8013013614cc30981d083eb055c9298336835b200c0c0803104f20bf405d834f081103a605d818100620054237847f08f6200c0d680e900ea07d4178840106a6155c16e42f180ea0dd416e85570fca1e1c2e286430e1e3eb47be8f8b0f8e1d0c3ac83a885bb3eac38787271f5e3de474681f883eb01d43ae84091a7234dc10040e9835a02ec0c0803103ea01d400a847d08fe200c07492470eba3eac3878faf27ae07e2074c07503e203a43c683530aae0f3c1bb8f7e81d301d47cb8f931b72155c38787270f0e3e547b88e8d05fa07ec07441ad8c92039e16e8015017600c4066852b030207d423f847b1006063404d80c700224574311823d06ea055c459818d0136031c06685fb00ea05a42dd83a7103600040d688690722) (ReplayFast.packedGroup 6 0x59c334831d00fe094c249847d01e9046e1238663037a038c1ee811500ea045e1b48396822b133c0df82e7092614b4038914f02ae4cc406686c30ab904162959475022e2b3207ac52b037e0452071c5ef24a64b0c0178155041a191a06fc3c9076618fa06cc6b10ef5033e2cb81d0818b055c138407f8bde091c05085c109b60f6403f40bd977a0232058c0450157191430540a38ce623ea04fc0870c6619cc0dd88fb06c5026e12a878f0485026615c84fc812f1e94349409587aa1762049c4d909ae128c2a5823f097608e2045c5ef040d01fe8f1844680cb1ec413a403b845e07c201bc43b0785009e03a856907d24974067942d03250076184914f266212ac00380150a4e009c05684ff0d860074038803b1bda36f46c582fd006e024c0f1944b015500ee1849331008a2b3400a8007229e009c05684ff007602242f780650cc24c3a032c01f008a0774223403b803a4cc436185270bde1844627818103be0eec0fe9056804f0c24293914f2662001c00a88030076019401386c1084a111c0668045009201fc7834065803e068401280170346031c5668eeb1c723b4c7938ee11386368a01dc6610cb6186430640278612149c8a785f9002a02240038011004e4f2c32240118bde13fc8d9849f0ae6019422a80c70686026c0aa85df02c21d2c3d9801103e2026401d40898bde14741e64027a29e001c06680150612149c7839331004e0114024807f9b4644fc19181f0804f453c06685271e0e349c99885f9088e1efc0138da3064600d68f381f0804f1ac4566401d85c6038c17680b0802317541e087e1080d001e008809f006a0aac003801d004e0c2201dd06d20fa0df480a40279006009c0b28446804f00540d8401d800e027c00a801d0362110a00ec131000f00d401d85270a4614a4003843902ea21fc0628852800f00ec01a809f000e05d4350915d017a134c8f1400781120054008803b0a4e14642948075006a0aac15a8007013e0bbc4018437031a153c28e846d178e285c1798027003a1d7403f84e916ca02e424340278a6601d440185810af2114c239836d004e13a414f85d481130224008803b0a4e121401a82ab056a02440f8808d00ea000407a8de506f2383a044c03b0a4e11c400a85cf0ba613ec929817480770224008803505560ad400a802903e200ec330865b023500ee0448011006a0ad40b180750076155c5c081210ba6494c93f408980ea1d7401dc011006a0aac15a8015212243348568795204a341443e83910f120e9201ac089007600d403a80150eba3cac06a8eb880cf3e847f081e9218d00d6008808900ce0bbc504801500220224033803b006a001c04f82ef10064cc44a780850906121400f81d305d21a34330925d0a661dd434a81688077019c04480150a4e1464294869f007501fe2948519031221ca033c01105de027c01a911500b604b40424035800e0054401803500fe000c03380db1dc23b4c7938f251dd6079c3714067802a01fc033865b011200440d1822d055201d45de89b7101a1d7203fc0350112005429385230a3214a434f883319b500d60338089000e00441778015100600d429385190a521a7c5e3807f011603ac71681e71c5d022e03a89451b5501fe03a80d901be25146c94035800e00441358067011201d417780151006000c01a800f0392022c25b81e703963b4a033c089000e004417780151006019c135807f0006053c01a800f0392022e3be8097012a38e203fc2d7075a01d429385190a521a7c5e388730cce13a4674875d05ca168a033c089000e0044177801510061134033807f0a3214a45e3407f802a040a033c09f002a140434f84ff00fe15b422b844300ce18a4332812281130054082815f0bf2001c00882ef002a200c04482d704d6028c0bd8143000607240f3808a83933b840698e6282f70ba479180d51049028e003808905ae08a4008826b0456057c04f82ef002a4cc4051817b215206bc4a7848482f707c40d183af05fe0cec1df940506324692051c01105de0b32044c0110552057c00382ef04f6005440180a3011207247cf8ed31eaa05ec7b141cb892e12143e541c982be001c00882ef002a072424b84850006079c3e58ee08393200c00a801105de001c0af82a90bf2053c0e4868f03d222f42398d3f266208041b941c9800e00540af801105de09ec8628fdb1e46407c0bdc67100aa1b6c43d883503920cac45f40899006005400882ef013e001c0af817b0bf2169c25b800303960224998808503aa07dc6b581d683ef07a469f81d78f321ac20eacd33115a1ac20e9cf2301aa3aca044c485262e1e5c1eb808883971b047d08fe1219a142c98b81e90aa2254c861417b8fea18441a483fb117d028e00882ef0f35001e998800700220ac400a80a30a4e1a7c15382af013e0bbc0bd815f02ea141c0ea417b99fe00540f880d102bf149c098c0150dad0346294851910e611441d781ae807721cc0c48b64800f004415880150146149c15382af0342027c17792bb000e188431586790d02075c0bd815f19fe120c1cc85cf0075001e00882af054e005405185270342027c1778131000e05ec32d80d082f707042b483e90ddd001e29381a11006114c003815f06260596330818c82630e4c0d0805d19fe120c239935b02be04c41a38c3d0731046e87690a906f2408480f870f2045)) (q (ReplayFast.packedGroup 6 0x141425583410d3a0b64177826b009a020405180af00e236846cc8d95007235ea057cad3073e21da051c6f3119a144a040c4ab0e6e02042cc8071117236646ca80471af5020631f839f151d013636186b3073e01340c185a0809b02cc0578874805b004c00a802c8003004c00a8001005b4ecc13782648003004c040818d0a3a13cc1f6804d02c60004016852b00ea17bc8e29253177a41a405e80a30912010434a87bf0919028e016804d01020fb400985ef20d2058c0008075002a213c2ab8569014502f603a80cd019222c415a8059011a213a040c04d000200b403a8013002a01449d9826d09e609ac017807f01860d0442784b30b2a025a03fc07d0ef501462f78013002a033a026c5ef002600549d992c320d20134028943c809b004c00a93b30a3a13cc92981a702c60004016852b07da0134040807f09121dec02c805d026e0b5c33d92ef267901fe0d383ed009a004c00a802d0bde4b0c0f884ab01b201fc05e40d98102069c1f6804d002600545de802d09561d7404682b90d3a0bd436f807f1bbe036c7744081834e0fb402685ef258607c40098015276614742798bbd24a6058c000802d0a5612ac17e81e30a2e02f42ab8757011a15a40938137065901360098015238a4ecc28e84f30bde41a496181a7005a14ac04082fd00c61004026845300fa073a067d3b3258641a4a1e4051802608b40d38163000200b403a80150956494c9d984f304d600bc0f18517019e1d742ab875700a215a425981370ffd033e82780ed1d6102f603a90a5082a0de480e40818bde004c834925302c600040168075002a0ad404080bd1e42035475840bd8aae1d5c2b4813701470ca4229894504ad0206009802d095601fe32a921880c74714066404d8026000401685ef002a0ca4125808100990006998801f002e04340008213010900060cf81a303420694998802d00ea004c00a84ab00c601fc000876309d223040f88c2506fa145c839407fa656068c0cf81a1034a1d742ab816d0ad20da40f882570b0215cc1a9894b0cce07bc1be83a280c704344a2802d033e068c0c6863b034218a429580750026005425580010e4a1d8c03f816d03e2018c31a80a280ff01d400086371c32018c032c8c103e1018e0d081a5184a0df47e48dfb1d22270c83d402da66200b40b18539093e04242f792c303e2004c8e2894f002a136c365807501421ebc090819311b20da492e40478d120c9a016c5ef0026005429c849f09b61b2c03a91c52586058c0f880470002018c1a081f304de09ac05081f9073e00b434281210326178488085b5030611aa031c0470bde4b0c00992530b9a41a40b18bbd238a005429c849f09b61474279807509ea019439284a700fe09bc135806328620ca2031c36f018e018c067407f805e11241a782a080cb13d45de92c310420a0415a82f8808f004c2f78bbd258647142ab804705260234032802f036a08da032c2b508020d7417e40478bde14e42ab875d25862ef48e28341008e0bd4046870105fa0d743c640478bde004c00a8539093e136c1a0826b0d3a155c3ae92c303e2494c0a99069238a13cc3f2947513424f2c355837f08aa0d4c20082ef053a1fbc1de402d8956155402386890d1e0c9c03f4013a4a6004c016806500ea09e42e181170a950196009802d04f217bc24992530ba2170c1ec86690fa900b62f78013005a019403a85f9017a0fb42be92530ba612f205ed331229e04343c781bf09ca05540ab80bd00860b4c12540658bde004c086802d00ca453c99888d1258602f40aa81410ef6191c27282d280cb004c03283970eba004c06c83ed0afa07940a040d986d21dda032ca350cc6019205ec02103e213841d0854d03062372009c013098e008e01088c103e20e8492981510141004e01184cf25860414011914f017a169c49285f90026232421481f104921de405083a101b20082082c01300462324267802d00ea09643ae81e5020a05441ff817d02cd04160168013004610a403a82590eba23240f2811501f2058c3de80210ef6010403e80590a721c04082411583e203e41e28079004213841d0828f0316153205ec0130046045407a88c903ca02f208ac0750aae096207ac69306920962071c0e30f46206492b40e39026202c42d84a8817b07c48a780f901420e84109802080470634009c02d055a008c3fa80750926453c00993f3014f18741a44013a66207c405385d70036004c566802109c20e843d140a7a66200cc053839d0f45029e44e8591004100ce36a830e804723040198023114600b415482ad014e02f42f7802d0926453c4928bbd280a1fcc2ba877f15e608ec3118dc904c60ee45bf40a7918200cc011802d055203e43ae8693229e098c1ae82a08047008c12640a1a66205da011c02d054e0ab415580f903c613343d886410142029c07190a11e223e340118fd481c703e4130821303f102860f18ec51cca390475885211cb500b617d802c80ff364c2318eb0808f40744048de4805b03d405080f501c60084016804b008e01fc12383dd022a091c33184cf0fa212ac03a82750eba06a42ab81bf09ca0c443c38b8111420f1c3288435115e455c3ad875f0e860e841f3838903e101fe07a801300fe08d207ac0e307da09e42ff83408143046c3c787df00fe08d42d9932b0bde2bca03fc78f0fbe02842f7815709b6) (ReplayFast.packedGroup 6 0x42f78061013601a41f6816f09ca198c38c8e8b0c7203ac6f94069800217bc03086bf0129018602980010126099c13c8247041a064a029c00100c2025c0348267114e06040408052812f01840008803031a210c26b821505fa0ab40034069842a03e2030c069012e03dc030880300d2025c00080890cae027c10a82fd0116001c33987030dea22c427e409f8116027c06dc219090a4bec4a7409f80ea00041018a1b01e20552045c0010115018603486570bde0004173863d0be216e4214862f00c201d43ae809f01f21c3407a80db02d1027e10a820f0481018603486570bde000403086931b921b22034c65700d21e942ab809f0c7a05f204fc09f00d21e942ab85ef000203f600e8206813f01a43d285570cae19cc0be40698bfa195c2f781a50ce619340d3810d12020e1407e820f07da01a4098809e81fb069435c86570c9a069c08683950ce60e143f685fd1202177c20e80fd0f421d341c3831707d9069e3398657042a0bf407e82b70345069600081a50c6210a4086821505fa03f40038ba3180106961c585ef0cae069411387b91802372428e86a50d92085407a41a580a200e40a4830283471e94424872507d50686833903f0f8e418a0cfc041002602120cec0011c8905b6020828c81ef000461540f185da0b8c17580750a5203dc07887210d22226c6c98ec5042222c20aac0750002415c0778e8e81eb0b9c00080750016415c294816c81b715ac6ad860900e9027e33980010bde022401c809f0e0a127c0a480da80a703d42f885270002135c32d8437262e10ec0c982fb01f20ab40aa84b30416014c14b419385ce000413c825d033a03ac2af8e890e263a2a07ac57b0302195c317863d01ea2324445816881eb149c17d80f90966082c0a980f483030634122824682fb179c6e486ac82f712cc0bcc45304ad02f61ba80bc823f047c0f8417586ea1cb20a6c14d03e105b61ba828e82d70dd4a1e4169885607c20aec15d03e105960b581f082c30b1c0f8415786ea20aa0aac23303e1040608081f082a71aa40f8414f961207c20a4c16d03e1050e62c81f082830dd4144413786ea0d62097c375025d04c61ba8466825b337c0f84123a58607c208dc3752979045e1c681f0822b29cc0f8410590ae07c2076d1d703e1038ea6f81f081c34dc40f840dba90a07c206cd45103e102ce1ba8686812302440f84029805207c2051d37703e1003600681f081030dd429d405986ae07c2028c7b703e1010e1cd81f08073055c0f8402d86ea100a00fc3f503e1006e1f981f080330dd42024017884e0ffc3924013803e1efc35840018026005400084932662006400b802d003614742508ec8805b004c00a84f32765005e00f80171599006e0168001092614b48a79331003201644a781e30bde004c00a80810036082405185a7258601440f880e30956010c7208f2100723b6a021c04d0291006e016801900860064000849326622b3400d802d129e17bc00992c3036a0dc2051c00101024e6a021c041008613141f640818032000430387bf24a604dc0b1402d8002124c9988019129e004c00a82ef021a17dc016860724a64ecc0b184f30f7e04da016c0130002124c9988019129e0bbc2fb810d0bde0204016827907da13cc8b785a7177a1b741a440818026000424993310032253c177852d229e0164035c1d901da0384720405980b246b4566401980024cc48a7852d0926004c0168019010201ac06680b3014601c4067ca3903121e42051c27b11624cc48a784ab047a028c6e28d930c2a379416082ab04520bfc22440b3a29e03344589331047a187405940cb89160d6c24840b3892e0d24a4540af815e204c40c8bd2815f1fec4058810814707d411887fa810300048a7852d0bf217bc00980150c0e494c9d990690b9a13cc28e80a300d70064000802f05fa004c00a93b304d617bc96181f1005a4cc424984ab0d3a01ac04080b3019602bc06a8d7c815f02bc01f40cb81aa3622059c0d51b0102be435884110c644ec34e84ab06f2032c36d82f5056e3642040cd991b4236546bd80cb251600fa035c07100e61fda00cc1e3005a0004998914f0a5a124c2fc85ef002600542828081003201ac76485c314e2063413c85c9043a0b6417781c306ea02bc0c080b3112e44bc0678d951d9a3b4476b80710f86117438887a3151e2b4c20982a2819f1a9ca2a8da6816702cc0d583a910260e92059c7230e2202cc78682851e1102ce3e183a8815f004c00a806b02c60004296914f005a020400c869d04f20bbc2f78a710b8606342fc8ec90b92070c1ba81e303f20c34a2a886907220ea4192817880d7004c000852d229e00b4040801903c64cc400a84ab00d607e4101869d05de09ac46081f1009a3904790803980723bc2035c013000214b48a7802d010200640f18015095602bc0c080b304d602f4a4a811d00d61c2418a8ed91dde38fc01c8f1e80d7004c135851d09e60004296816d03ca1ba4141806a817b4cc405e892501c502f63848315035902ce000852d229e004c016808100320d02057c2ef0681006606688b105de189c1a7861b003209e411b84af05420da41a48448810300048a7852d0bf217bc00980150c0e494c9d990690b9a13cc28e808101470324112801f0f7d02062f78001258607c4009801527661b2c3fa81e3005a4cc48a7852d0926))) (q (q (ReplayFast.packedGroup 6 0x408f40d7800203ca069c0010ecd03460008170819f000429b40cd80021d92063c00111c10316000834c818700041db40bd800204a205ac001033502ce0008198816300041aa40af80022f6a055c001038d027e000831e813700043674099800250aa04bc00122b5022e000941c8113000498140878002224203fc001158d01f60008ce080f3000456240738002223a038c001110d0196000888080c7000443f4061800220ba02fc0010fd5016e0008aca80b30004523405380022d82026c001076e0fba025d1e310c90126896800e808f0ca40b14043a122046c3ca403780021fac3e2886f0c9e1f32018c7c510de1f343d6946c804f01040b140258ad201f4229817b00620702011c6ed0f7500860c48a4c803b0424074401386f636ca008c0fb0a99003e2da8009800201d443f80fb0a1100164a7808508a6123a000c0010012056c401808b004200240088045000200140078007055a210c279864502e5004600780050042014c0008011000e135c1e1826b0a4e067408581450a1a0bb410d87908023001400088b1055a1a8a007c009000a00840298001031a0fb427980130a4e008c45e801107861c74003801d00964cf40d787290dbe003a008c0090a4e22f4002802105de057c00880010042002404485f9004d004e010800507da0bbc008818d09e6000400480890bf200944a788bd0026009e3ed819f0519004e004894f117a00440008021011217e402280851192004a012c021031a13cc1f68009000a014c0008025078622f400e804b0e3a04ac01b8090804b0004002800300420fb417791c5033a01cc06740118012179c002805300021b243088527129e06740018073015e0eec5324009800a000403a80090bde00441ea806509aa200c00e88b100d613741568795212100760108005000e200c15b82c307d900260048061002300840028007011500263ae85570eea228c002802100a6000400e86ff0e0200442f7816300520f5492988a709aa17342798803009222c423c80090e5206bc06186df016a003e0078734801301248e2800908b21ac41ae813c803b00140108001000e2e8c3f940118eba0014010802910060014458875d0e02155c00092fb0d4606bc156835f01a202d2004c94f090615ba002c00100120044293800508da018a008c001003a116c17e8e850022035477c4011803a0bf4000805308b6414400490550e2e4c346a7802110861474279810d00c64714008401d8012000401085ef01fa00240f1801d00c6001403a82f70042014c00084ab09de03fc75c90c7100609ac7d080e7204900760008021011217bc0f180090bf6127c27f846d236645cc26a91c50a4e115c279801d018e01d40128011004d00de06c8058804f149c0108053000212ac27780ff1d72431c401826b0d123e8419390248013002401380210002210c279810d006e010c3ae800902c601043bd925300b6017c2e681468087002401b80750002010c023810d20ae0b8c176845b0d22471403c8092808f009c0044043801200dc03a805301de3af43998e8f004f084c17e40099006058c01b80530002002401385570ad21a6c38e8126804f000402980090786012421b8439021200dc4e085ef004e1c245fa81270e3a15ac021878302a205843f387d701660632021c0750002033426e89b6804f17bc0008053078610dc8b9844f0d9647140e080270245002609080010012010c8e28845093e0332021c0010085002629389c100020024021c049088e19843f48086801317bc0044037938200042f38047010e01fc04b80370086149c0558008808700dc04b805300020f0c21b8070806f025c0298001006e025c03f80470bce270429380091006012409380971006014c315867d009a010c16c821b08b5010e293809700fe000402181b71bd90136262818c8087149c03f8001012e1ca40238709124a00841359331229e03a43b9804d017a20a479540098042014c00084d71746135432e84c10ba2035c0698175021600241358042812f000404b804502d9025e00080970bce081a04bc047010e179c00080aa80ff011c42e4071808e021c401812700a60004322871e808f179c0108001093e25cc26a84f3016200042f380470dfa22aa023c02112e614744e08705124a01fc1358071008e10ba038c001105230aa023d14f2662270401089730a3a1c1403f82fd03c609ac04b85270002011c20c807101be055a04bc053000222f434c40478002200c02981af008e13e445e81c0808f014c00084ab0a4e429c7519015008e3e3a03fc0210bce200c4b984f3021a10741c28543018a2e32030c7e50eb9012e15c80068047000404c846c80430184010804b085203e403f80228097018407c80230412025c029800104722dfc0c682ad0ec10086030809701f2014c00085270136082401082ab055a1e3c081402180c2027c34580f901360824010852700a60004128824f0cc6012c22380350ab60e741e9409f8a4e014c000855900c203e404d8209012e149c029800105561f2c791409b8a4e014c000852f00c2025c07c80010136084c2d6409b8a4e026c04f8061012e0ab40298001210a07b4876409f8a4e026c000809f03da08e204fc0011f320984756409b80024bfa04bc2fb00c102560c185b48127062c0c885468103064431f406983221f12030c2e700a6) (ReplayFast.packedGroup 6 0x14e00291b51ba2536a01ec03d0009012e002801b0f8a18fc3e0803d8de20b8c14c8269120e158442a94da806300143e980210eba01d42278569003600c434d848f01be148c865803d0106031a018c00509661a143e980750eba00c428f803d85fa116c82b4031800a01d400d87c10d2220fc04e86f10f5a1ce4483885511121f6450c85b48007001429181e305d6253c001401b8062453c0028031007a006c0ff93af05be0644348401b8fa600cc025802d0062014c00d819109be45fc49f855b10a221942c7836911364edc14a4053807a1f4c0198191009f001426f869105c6262a00dc01b0f06058a025c0050fa600cc3c3800b007b064441f4031800a1f4c01980310f0e1a4c01e8049801601ea01ec0050bd2060c96b916f0a9a16a490d88bc80671fd40538074806300c40198035030621d201ac8cb000900ce09f81768063060c2fa80050a9a005c01085e90ab616a416588b7127a11a42b291b706a60504091402d800a002c418402b830616a2010c4b90dad005e0c88094800b005c0028060802f001400b819500f9005e8a7800500a60614002933100b50016002818f00424cc403f914f002d00860ca8004802f00140c48058802701440a986970145003e0618032800b003c998805f229e0012007c063001e01c41b5819100bd003e03185290bba01d44ef88ef001e01e42f681210a4a167ca13949c801f17744ef88ef11ce1d54922844b0ede021c1a780648017003c0ca8013001e0084170804d001600c401c94270aae1b4c28a91e301ce0cbc05e90e120ce014413584750299004e005803103b5003e0058031001e00d400984f70055004e00580310025002ea1380370016003c00b802d10be2e241f0402d806e002c00b800f284e0124015c5a9030e4cc44374017801e1ebc00987550389004e284933107c1002e0098037284e155c016802b0015004e01b94270aae004c01e87550a1216244d29331002e497201ed4270aae00dc00985e3007a0124432851f13be164c47788e700960d9c1a888a9097e219a025d427006e00f402488650b26269400b88368093178ca4e85ed0242167c28d804913be1494477403d8a12217c2f6808f03221f32009c7af0bc61b4c85187c9125624d442a88d50026147c967937913be161ca4e885e80571ebc0a891e304f60bf41b38423007a07140158508807b1d54036403787620082018c02d0da6155c0a891e300620134010816501ce00dc0ca803d0eaa33bc0d986e4807b33d40d9883a806f509c87090670116025c13782fd1d8e04148168fb1042607ec2f58e2b1fda270c8714031805a509c369855702a2478c018850910ca1d5433f90e120ce138c04b8104806300b4369855702a2148c8f185e300aa23b447788f10c2e239c486873b0e7e1bb4096803710be21c42c9868d245e22a41b38191006100de01b81c50f561eb40ae889524c6144201bc7550a221bc43078165022a064401b402d8aae05448f182ed05d600f43d7802d06ce226c45481c5102d00f617682e305ce148c2f186d302ca183c34886bd0cfe1d5427592e90ed603b2016d4270aae05448f189b105da0b8c00b90a3134a14243aa886480170434a13855702a2148c8f1800b0342415c1cf83a1002a034c067844f007a0c84089811d02320c647bc84c3002e044478080dd04f605ac04d8a07005a417201ed04f20ce3d142878381007a2194457884d0322043a015c15100961a4417185e30da61d543e4906712620bf4473834f09be16348c740178742148c2ab86d3284e013c34885090f8200ac26f837311ae0bbc298801709c619fc92588650d161aea027c5230bc601544758855009e020202ac9df00d9013e369852307420154015c1510aae509c083834f2352162c1fc80bf0172033c392802b2196433c02781b9284a0264454833500cd01560c88054802f065c00b83ff019e1894865804f0f2a026c66884ef058a43d202ac52302a2178c3d481370f9a1e9c3b7819707fe4ba409c8755224a21ba009c69100aa137c8bf84e30026015e2da800f06d6060c3e04013832e0ffc29180cf10e642b46b7801280ab0d4c9d7800e8043015401087af073e01dc8698195125624dc42a88a500ae04bc176841680af1d741a9834f0132426402b8bd10d1a33d202bc3b512461f62010c055009a1b4c0ca802106a20d4c1a780e518b602745ca8c5f15161db42cd868d0d9900860ca8055284e063c0108c5f18622a2c02b91f717120dac49f8c5518b6239c9314021809a059401086d3284e2e241b58307017a19fc8754057875a02dc8cb8a83152101560ca804d00aa00a40c4810116450156176839f21a624cc49b890d114a46d420b81890dda0eb41d780550b061e048748b3080ab2ef43f94005830601ca000c56f000a00046b6404fa15a0ddc83b402d81aa030c03580ad04d63a3c03a805d1cba07a4061826b015a01d402e8e5d00aa00547418d131a22013c431886910da45441c888e5266e46c413d829b06563a0402b8709110a00b4276881f022d015e03a80c304d6344402b88190ea1015e02b80d10bd21f3a02ec0c304d600547418d1121fe0afc27884b908c6360c2f4933100ba02ec10b816680d702b4061826b0e6201aa074c5e90245039e40982ed0de246d46e8830081bf19842a78089083d000e00182fd1bd9000600081cc81b3)) (q (ReplayFast.packedGroup 6 0x5617690348027002c0099008800f000402680070cc20222009c001000a204c026821f0446434c35786b51266031448682d923690046000804d10f644bc176903504de00fc7c2400b801e002c00485e902460014000800905da22f425c8011009a00541cf86b70d0a004c23b88d100020014869892b0f5e0e7c00485e922de0134834933105da17e400185e3029617340b18041002e09ac1778cff0ade021424382d70fc604ec00c4017800a40cc6a28d49096239fa009c0090bd241a445e800302f2032434e400b80020014026801510261b4c0098017001a0e7c0054017a662000c000818903c1004e9ce80088023000402680150116002400186ed01121ae432f85e50026004400b933124ea0014000881305da46d44848617120e2154a4184110441005e38080d08027001400086ed0012204c02684b905da46d43818029040a2422008c00500021bb4004881305da46d448491050c2e0564869801c801f00049988003031e062451e400d81d20022005d3b7079500260008003032a06240c78290800700140008813009a000c0c7914f00160024006816506d62b840738a8a801b00140008813229e00da004c001000a204c8a780370201000e0ca8001a6620004009801105f900060028013003e003c17780750a460b6400680090036008c36985e300061e9c3e08791291e15a400080170062024c1ff8783234a200434b82b90255005e00f80030f82006c00b87a68003007c00187c100361e9c0008017819e065c0494001800a007c011800300121b4c3e0807500260b642f1800f05de1e44a478569002e006c3d387750bfa148c0138000802f00143e0801b0f4e1b4c03a852300260b6400486850156036c39f803112221e7446a8f7526f221ba001c013003e003c17780090036005c067819109c6226c0378003030616d41ff80250b56068a012c005003e06440118017030616d400d84e307fe1e0c00480cf0026003c177889b00de000c2b480cd0eea17f43698523000201148d2857107ca023415c817e802f007c00d8191002e065c2714023803e00ca007c00d001e00ca00fc0130036002449287150bd241a400f8549026652e408e86d8803f006c004892503061e9a006c00d002700bc008c369001100360068009002224940098097020a015a009c011003e004c01482fc803f0014009800d00120044492883f0da606ac1d28897225e05240f181b50a46063401d801f01a612cc0128046803f3ad49968f9c8027058c002800d00120044492883f00ea1dd401188730026192c34840138186014401c8013003e038413c4023800a00340048011124a20fc369877502861a4416d80a901860bec7444011801a006c07484e2801b006c0b1800d023200aa006c163001a0fdc3c1400d82c604640494009800a4cc4008800d0012180407d818309510026006818b00110046006933100a500360118075005a0014011800d00ea002c2a6400d800a01d4005883f0b26148c2ed89df11de239c008855700361bec0068893097e1fec1b3800500ea002c019c069107d003600281970a46003461483fd0a6a1be427a8042805706443d34023a29e00142fa93310a8e00442a694250056486c0104011803600cc300803d006a004402a8049009e01642a680b10096008ca1285a8804700142f1849d0be617a429e875501ae008c3d788d90f920424471892a80470014028809101b2187c2bb85750ae6008a02cc00500aa013c01986010bd2385c07d4055807a4cc402a4011807a4cc4008804f00ab17d4029c1830f99013e0028033117a167401e804f0a9a486c2d4404f800a00cc300803d009222f42ce933101f61454254883d024a04d4388840e80930014425851510e900460248010809700f42fa880b0a9900460198601003600f401a80110096035c00f800500221b4c01e80330c024cc4059801b006a012c2fa887501ae0fec2d7876f03d6013c41682ef036a004401e80330c024cc405985e9013e203c015404f800a166c291868d05d61e4a025c03d00661804998818301650046002803d0066180400888308093484c019403da29e00ca01ac349016900ce0028075001620fc002852300ea002c2ed8033007a064401a87c510621bac59589df015a1bdc47588c5269500d600280750016006c37d4033800a01d4005884a8063001405791a080370014018801b0fa600cc2919331284a21bc01a87c103164de42a388eb02a2215491881371a1e18fa01ad14f000a1804998801b284a21bc3e98033006202cc01a82cb127a0d4c09b4031a662001400d87d300661f1401887ad0092151c1a987a90cd624f44a1855b11aa21bc165803525121f0201ac01b0f8a008401a8876806300c40a7914f00a90126002800b0c02453c99880b280630014018851b00361f4c99887c50c7e032c06387ad0de20b8c39d8053120e1dc442a87a9111207fc2a3403d800a01d40244031800a1f4c01883490a46013c010804b007a002c071807a806300c40274055800a006c3e287c110b221da027c00500361f4c99887c50c7e032c325887680630084018850500960d7c01ec04b00ea00f4027883e807b00142ed803d0dee224c0c5877107a2153414590ab0b1220f201ec0050bb61b4c3d6803d0ca6015449e89430c2e23543e493790e9e2e2435e40558ee222348db8a190b41) (q (ReplayFast.packedGroup 2 0x282000c001000606542b34003800a000400485e92662204c003864b01ce148c17080030246062435b818f14a6292449280210d160302003c0050a460014000800700ee0032003c001009a003c003839f001600242f480291155001e000800b002a0004002800f00163a5c0039085009a09ac05280110025) (ReplayFast.packedGroup 0 0x3229e4cc400040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30987 : (runProg 6 (evenMask 217) (s30987,get4 s30987 0) p30987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3270,Z7584,(R u1 Z3 1)⟩,⟨(R u92 Z1023 92),(R Z4616 u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1619,Z5464,Z1619,Z1619⟩,⟨Z2435,(R Z6852 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z183,Z3525,(R Z7773 u94 94),Z183⟩,⟨Z1152,Z4965,Z1152,Z1152⟩,⟨Z1877,Z5688,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z6974 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z2047,Z6005,Z2047,Z2047⟩,⟨Z2833,Z7117,Z2833,Z2833⟩⟩,⟨⟨Z776,Z4236,Z776,Z776⟩,⟨Z1474,Z5317,Z1474,Z1474⟩,⟨(R u107 Z2239 107),(R Z6718 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),(R Z7453 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3297,Z7619,(R u65 Z27 65)⟩,⟨Z1064,Z4676,Z1064,Z1064⟩,⟨(R (R Z1675 u80 80) u94 94),Z5498,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2506 113),Z6875,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R Z7795 u94 94),(R u65 Z239 65)⟩,⟨Z1168,Z5002,Z1168,Z1168⟩,⟨(R u109 Z1924 109),(R Z5752 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R (R Z7008 u70 70) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3861,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5229,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u8 Z2064 8),(R Z6134 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2850 56),Z7157,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4332,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1528,(R Z5361 u126 126),Z1528,Z1528⟩,⟨(R u107 Z2271 107),Z6741,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u92 Z3093 92),Z7478,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,Z7661,(R u65 Z63 65)⟩,⟨Z1096,Z4926,Z1096,Z1096⟩,⟨Z1778,Z5544,Z1778,Z1778⟩,⟨Z2522,(R Z6900 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z344,Z3675,Z7832,Z344⟩,⟨Z1188,Z5026,Z1188,Z1188⟩,⟨Z1967,(R Z5781 u126 126),Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z7032 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3884,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1394 92),(R Z5266 u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6404,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R Z7218 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z957,Z4476,Z957,Z957⟩,⟨Z1582,Z5392,Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6789,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3171,Z7506,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7683,(R u65 Z125 65)⟩,⟨Z1112,Z4946,Z1112,Z1112⟩,⟨Z1850,(R Z5584 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6951 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3722,Z7851,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u56 Z1210 56),Z5050,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2006,(R Z5830 u126 126),Z2006,Z2006⟩,⟨(R (R Z2781 u120 120) u126 126),Z7089,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4110,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z5290 u126 126),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u43 Z2213 43),(R Z6586 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2976 90),Z7415,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z988,Z4552,Z988,Z988⟩,⟨Z1603,Z5425,Z1603,Z1603⟩,⟨(R u45 Z2335 45),Z6812,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3241,Z7556,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3274,(R Z7599 u94 94),(R u1 Z11 1)⟩,⟨Z1027,Z4628,Z1027,Z1027⟩,⟨Z1623,(R Z5471 u126 126),Z1623,Z1623⟩,⟨Z2482,Z6857,Z2482,Z2482⟩⟩,⟨⟨(R Z190 u72 72),Z3557,(R Z7781 u94 94),(R Z190 u72 72)⟩,⟨Z1156,Z4973,Z1156,Z1156⟩,⟨Z1881,Z5709,Z1881,Z1881⟩,⟨(R u56 Z2640 56),(R Z6978 u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,⟨(R u90 Z1281 90),Z5213,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,Z6012,Z2051,Z2051⟩,⟨(R Z2837 u120 120),(R Z7140 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4252,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1504,Z5322,Z1504,Z1504⟩,⟨(R u43 Z2243 43),(R Z6724 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3057,(R Z7457 u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3312 u120 120) u126 126),Z7628,(R u65 Z32 65)⟩,⟨Z1070,Z4698,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5506 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6880,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3632,Z7804,(R u8 Z263 8)⟩,⟨Z1176,(R Z5010 u126 126),Z1176,Z1176⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨Z2678,(R Z7013 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5234,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6160,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2854 56),Z7161,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z899,Z4360,Z899,Z899⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5371 u126 126),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6745,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3099,Z7483,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z7666,(R u65 Z70 65)⟩,⟨Z1100,Z4930,Z1100,Z1100⟩,⟨Z1782,(R Z5549 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6933 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3683,Z7837,(R Z348 u72 72)⟩,⟨Z1192,Z5033,Z1192,Z1192⟩,⟨Z1975,(R Z5788 u126 126),Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7050,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4056,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,Z5270,Z1403,Z1403⟩,⟨Z2174,(R Z6459 u94 94),Z2174,Z2174⟩,⟨(R u113 Z2934 113),Z7286,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z962,Z4492,Z962,Z962⟩,⟨Z1586,Z5403,Z1586,Z1586⟩,⟨(R u109 Z2322 109),Z6794,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3179,Z7521,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7701 u94 94),(R u65 Z130 65)⟩,⟨Z1122,Z4951,Z1122,Z1122⟩,⟨Z1859,Z5658,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6960 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3756,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u56 Z1219 56),Z5193,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(R Z5845 u126 126),Z2020,Z2020⟩,⟨(R Z2785 u126 126),Z7100,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4192,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5296 u126 126),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u43 Z2225 43),Z6620,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),Z7420,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z993,Z4568,Z993,Z993⟩,⟨Z1607,Z5430,Z1607,Z1607⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6821,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3255,Z7562,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3278 56),(R Z7603 u94 94),(R u65 Z19 65)⟩,⟨Z1031,(R Z4644 u126 126),Z1031,Z1031⟩,⟨(R u16 Z1628 16),Z5485,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2486 u80 80),Z6863,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z194,Z3575,(R Z7786 u94 94),Z194⟩,⟨Z1160,Z4978,Z1160,Z1160⟩,⟨Z1885,Z5720,Z1885,Z1885⟩,⟨Z2648,(R Z6991 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),Z3831,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1287 90),Z5217,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u56 Z2055 56),(R Z6054 u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2842 56),(R Z7144 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4274,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1510,Z5328,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6728 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u28 28),Z7463,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3316 u120 120) u126 126),(R Z7652 u94 94),(R u1 Z38 1)⟩,⟨Z1077,Z4708,Z1077,Z1077⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6888 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3639,Z7809,(R u8 Z309 8)⟩,⟨Z1180,Z5014,Z1180,Z1180⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z7021 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3876,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1385 u28 28),Z5253,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2086,(R Z6314 u94 94),Z2086,Z2086⟩,⟨(R u56 Z2858 56),Z7165,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z907 u26 26),Z4388,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1574,Z5377,Z1574,Z1574⟩,⟨(R u45 Z2299 45),Z6780,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),Z7488,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z7673,(R u1 Z89 1)⟩,⟨Z1104,(R Z4935 u126 126),Z1104,Z1104⟩,⟨(R u107 Z1818 107),(R Z5570 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6939 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z352,Z3707,Z7843,Z352⟩,⟨Z1196,Z5039,Z1196,Z1196⟩,⟨Z1986,Z5795,Z1986,Z1986⟩,⟨(R u56 Z2747 56),Z7075,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4076,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5275 u126 126),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨Z2178,Z6474,Z2178,Z2178⟩,⟨Z2949,(R Z7402 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z971,Z4516,Z971,Z971⟩,⟨Z1590,Z5411,Z1590,Z1590⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3184,(R Z7535 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3500,Z7711,(R u8 Z159 8)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4956,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1866,Z5666,Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z6965 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3761,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1229,Z5198,Z1229,Z1229⟩,⟨Z2028,(R Z5860 u126 126),Z2028,Z2028⟩,⟨(R u56 Z2796 56),Z7106,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4208,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1459 92),Z5304,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2230 107),Z6672,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),Z7426,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1001,(R Z4582 u126 126),Z1001,Z1001⟩,⟨Z1611,Z5449,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6825,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,(R Z7569 u94 94),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3282 56),Z7611,(R u65 Z23 65)⟩,⟨(R u92 Z1035 92),Z4656,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u92 Z1656 92),Z5493,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2495 49),Z6871,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3602,(R Z7790 u94 94),(R u65 Z231 65)⟩,⟨Z1164,Z4997,Z1164,Z1164⟩,⟨Z1889,Z5744,Z1889,Z1889⟩,⟨Z2664,(R (R Z7004 u70 70) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3854,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5223,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6086 u70 70),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2846 56),Z7149,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4304,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u94 94),(R Z5338 u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),Z6735,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u92 Z3085 92),Z7468,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R Z7656 u94 94),(R u1 Z42 1)⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨Z1769,Z5532,Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z6895 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3654,Z7814,Z340⟩,⟨Z1184,(R Z5019 u126 126),Z1184,Z1184⟩,⟨Z1962,Z5776,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7026 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3880,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1390 92),Z5258,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6348,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u56 Z2862 56),Z7169,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u90 Z926 90),Z4412,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1578,Z5382,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6785,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),Z7500,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7678,(R u65 Z115 65)⟩,⟨Z1108,Z4940,Z1108,Z1108⟩,⟨Z1833,(R Z5575 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z6943 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3713,Z7847,(R u8 Z357 8)⟩,⟨Z1201,(R Z5045 u126 126),Z1201,Z1201⟩,⟨(R Z1993 u70 70),Z5810,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2754,Z7079,Z2754,Z2754⟩⟩,⟨⟨(R u109 Z657 109),Z4092,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1446 92),Z5282,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2203,Z6484,Z2203,Z2203⟩,⟨(R Z2968 u26 26),Z7408,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z983,Z4532,Z983,Z983⟩,⟨Z1599,Z5420,Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z6805,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3235,Z7545,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z175,Z3519,Z7726,Z175⟩,⟨(R (R Z1147 u70 70) u94 94),Z4960,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1873,Z5671,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6969 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3769,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5203,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2041,(R Z5872 u126 126),Z2041,Z2041⟩,⟨Z2827,Z7112,Z2827,Z2827⟩⟩,⟨⟨(R Z772 u80 80),Z4220,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1468,Z5311,Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6708,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3035 107),Z7433,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1016,Z4592,Z1016,Z1016⟩,⟨Z1615,Z5456,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6834,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u56 Z3266 56),Z7573,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3271,Z7587,(R u1 Z5 1)⟩,⟨(R u92 Z1024 92),Z4620,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1620,Z5467,Z1620,Z1620⟩,⟨Z2456,(R Z6853 u94 94),Z2456,Z2456⟩⟩,⟨⟨Z187,Z3543,(R Z7775 u94 94),Z187⟩,⟨Z1153,Z4967,Z1153,Z1153⟩,⟨Z1878,Z5699,Z1878,Z1878⟩,⟨Z2626,(R Z6975 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1275 u26 26),Z5210,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2048,Z6006,Z2048,Z2048⟩,⟨(R Z2834 u120 120),Z7127,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4244,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1475,Z5318,Z1475,Z1475⟩,⟨(R u107 Z2240 107),(R Z6719 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z7454 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3300,Z7620,(R u65 Z28 65)⟩,⟨Z1065,Z4684,Z1065,Z1065⟩,⟨Z1678,Z5500,Z1678,Z1678⟩,⟨(R u113 Z2507 113),Z6876,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3616,(R Z7796 u94 94),(R Z244 u70 70)⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨(R u109 Z1925 109),Z5756,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u120 120),(R Z7010 u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3862,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5230,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6136 u94 94),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2851 56),Z7158,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4340,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1534,Z5362,Z1534,Z1534⟩,⟨(R u107 Z2272 107),Z6742,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3095,Z7479,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,Z7662,(R u65 Z64 65)⟩,⟨Z1097,Z4927,Z1097,Z1097⟩,⟨Z1779,Z5545,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z6904 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z345,Z3677,Z7833,Z345⟩,⟨Z1189,(R Z5027 u126 126),Z1189,Z1189⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7033 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,⟨(R u92 Z1395 92),Z5267,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7229 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z958,Z4480,Z958,Z958⟩,⟨Z1583,(R Z5395 u126 126),Z1583,Z1583⟩,⟨(R u109 Z2319 109),Z6790,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3173,Z7507,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7684,(R u65 Z126 65)⟩,⟨Z1113,Z4947,Z1113,Z1113⟩,⟨Z1853,Z5585,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6953 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3733,Z7852,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5054 u126 126),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2012,Z5831,Z2012,Z2012⟩,⟨(R (R Z2782 u120 120) u126 126),Z7090,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4112,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5291,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u43 Z2216 43),(R Z6597 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2987 90),Z7417,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z989,Z4556,Z989,Z989⟩,⟨Z1604,Z5426,Z1604,Z1604⟩,⟨(R u45 Z2337 45),Z6813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3244,Z7557,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z3275 56),(R Z7600 u94 94),(R u1 Z12 1)⟩,⟨Z1028,Z4630,Z1028,Z1028⟩,⟨Z1624,Z5478,Z1624,Z1624⟩,⟨(R Z2483 u80 80),Z6858,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z191,Z3559,(R Z7782 u94 94),Z191⟩,⟨Z1157,Z4974,Z1157,Z1157⟩,⟨Z1882,Z5712,Z1882,Z1882⟩,⟨(R u56 Z2645 56),(R Z6979 u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3828,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),Z5214,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2052 56),Z6026,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2838 u120 120),(R Z7141 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4258,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1505,Z5324,Z1505,Z1505⟩,⟨(R u43 Z2244 43),(R Z6725 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3063,(R Z7458 u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3313 u126 126),Z7629,(R u65 Z34 65)⟩,⟨Z1071,Z4700,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5508 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6883,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3633,Z7805,(R Z272 u14 14)⟩,⟨Z1177,Z5011,Z1177,Z1177⟩,⟨Z1943,Z5765,Z1943,Z1943⟩,⟨(R Z2679 u120 120),(R Z7015 u70 70),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2076,Z6166,Z2076,Z2076⟩,⟨(R u56 Z2855 56),Z7162,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4364 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5372,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z6747,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,Z7485,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z7667,(R u65 Z71 65)⟩,⟨Z1101,Z4931,Z1101,Z1101⟩,⟨Z1784,Z5550,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R Z6934 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3684,Z7839,(R Z349 u72 72)⟩,⟨Z1193,(R Z5034 u126 126),Z1193,Z1193⟩,⟨Z1980,Z5789,Z1980,Z1980⟩,⟨Z2734,Z7070,Z2734,Z2734⟩⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,⟨Z1412,Z5271,Z1412,Z1412⟩,⟨Z2175,(R Z6460 u94 94),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z968,Z4496,Z968,Z968⟩,⟨Z1587,(R Z5406 u126 126),Z1587,Z1587⟩,⟨(R u109 Z2323 109),Z6795,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3180,(R Z7531 u94 94),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7704 u94 94),Z139⟩,⟨Z1125,Z4952,Z1125,Z1125⟩,⟨Z1862,Z5660,Z1862,Z1862⟩,⟨Z2575,(R (R Z6962 u70 70) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z366 8),Z3758,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5194,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2021,(R Z5852 u126 126),Z2021,Z2021⟩,⟨(R (R Z2786 u120 120) u126 126),Z7101,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4196,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5297,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u107 Z2226 107),Z6654,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7422,Z2999,Z2999⟩⟩,⟨⟨Z995,Z4570,Z995,Z995⟩,⟨Z1608,Z5443,Z1608,Z1608⟩,⟨(R u109 Z2360 109),Z6822,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,Z7563,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3279 56),(R Z7604 u94 94),(R u65 Z20 65)⟩,⟨(R u92 Z1032 92),Z4648,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1629,(R Z5486 u126 126),Z1629,Z1629⟩,⟨(R u49 Z2490 49),Z6864,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,(R Z7787 u94 94),(R u1 Z195 1)⟩,⟨Z1161,Z4991,Z1161,Z1161⟩,⟨Z1886,Z5727,Z1886,Z1886⟩,⟨Z2652,(R (R Z7001 u70 70) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3842,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1293,Z5219,Z1293,Z1293⟩,⟨(R u8 Z2056 8),(R Z6056 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2843 56),Z7146,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4280,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1513 u94 94),Z5330,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6730 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u28 28),Z7464,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z7653 u94 94),(R u1 Z39 1)⟩,⟨Z1083,(R Z4724 u126 126),Z1083,Z1083⟩,⟨Z1755,Z5529,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6889 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3641,Z7811,(R u8 Z310 8)⟩,⟨Z1181,Z5015,Z1181,Z1181⟩,⟨Z1955,(R Z5772 u126 126),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7022 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3877,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1387 92),Z5255,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2096 u120 120),Z6326,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2859 56),Z7166,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z908 u26 26),Z4392,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1575,Z5379,Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6781,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z7489,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,Z7674,(R u1 Z91 1)⟩,⟨Z1105,Z4936,Z1105,Z1105⟩,⟨(R u107 Z1819 107),Z5571,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6940 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,Z7844,(R u8 Z354 8)⟩,⟨Z1197,(R Z5040 u126 126),Z1197,Z1197⟩,⟨Z1990,Z5802,Z1990,Z1990⟩,⟨(R u56 Z2748 56),Z7076,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4080,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5276,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨Z2196,Z6476,Z2196,Z2196⟩,⟨Z2952,Z7403,Z2952,Z2952⟩⟩,⟨⟨Z972,Z4520,Z972,Z972⟩,⟨Z1591,(R Z5415 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2327 109),Z6801,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,(R Z7536 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3501,Z7717,(R u8 Z160 8)⟩,⟨(R Z1143 u94 94),Z4957,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1867,Z5667,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z6966 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3762,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1232,Z5199,Z1232,Z1232⟩,⟨Z2029,(R Z5866 u126 126),Z2029,Z2029⟩,⟨(R u56 Z2797 56),(R Z7109 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z750,Z4212,Z750,Z750⟩,⟨(R u92 Z1464 92),(R Z5305 u126 126),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u107 Z2232 107),Z6674,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),Z7428,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1002,(R Z4584 u126 126),Z1002,Z1002⟩,⟨Z1612,Z5451,Z1612,Z1612⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6826,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,Z7570,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3283,Z7612,(R u65 Z24 65)⟩,⟨Z1038,Z4664,Z1038,Z1038⟩,⟨(R u92 Z1658 92),Z5494,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2496 49),Z6872,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3606,(R Z7791 u94 94),(R u65 Z232 65)⟩,⟨Z1165,Z4999,Z1165,Z1165⟩,⟨Z1890,(R Z5745 u126 126),Z1890,Z1890⟩,⟨Z2668,(R (R Z7005 u70 70) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z498 78),Z3858,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5224,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u56 Z2061 56),(R Z6098 u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2847 56),Z7151,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4306 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1517 u94 94),Z5339,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),Z6736,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u92 Z3087 92),Z7474,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z7657 u94 94),(R u1 Z43 1)⟩,⟨Z1093,Z4922,Z1093,Z1093⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6896 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z341,Z3656,Z7816,Z341⟩,⟨Z1185,Z5020,Z1185,Z1185⟩,⟨Z1964,(R Z5777 u126 126),Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7027 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3881,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1391 92),Z5262,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6356,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u56 Z2864 56),Z7170,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4416 u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1579,Z5384,Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6786,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),Z7501,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7679,(R u65 Z116 65)⟩,⟨Z1109,Z4941,Z1109,Z1109⟩,⟨Z1837,Z5578,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6945 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,Z7848,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u56 Z1205 56),Z5046,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1994 u70 70),Z5818,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2759,Z7081,Z2759,Z2759⟩⟩,⟨⟨(R u109 Z659 109),Z4096,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1447 92),Z5286,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2204,Z6490,Z2204,Z2204⟩,⟨(R Z2970 u26 26),Z7410,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z984,Z4536,Z984,Z984⟩,⟨Z1600,Z5422,Z1600,Z1600⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3236,Z7552,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z176,Z3521,Z7731,Z176⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨Z1874,Z5675,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z6970 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3794,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5205,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨Z2828,Z7113,Z2828,Z2828⟩⟩,⟨⟨(R Z773 u80 80),Z4224,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1469,(R Z5312 u126 126),Z1469,Z1469⟩,⟨(R u107 Z2236 107),(R Z6713 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7439,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z1020 92),Z4600,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1616,Z5457,Z1616,Z1616⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6838,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3267,Z7574,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u56 Z3272 56),(R Z7597 u94 94),(R u1 Z8 1)⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨Z1621,Z5468,Z1621,Z1621⟩,⟨Z2475,(R Z6854 u94 94),Z2475,Z2475⟩⟩,⟨⟨(R Z188 u72 72),Z3553,(R Z7776 u94 94),(R Z188 u72 72)⟩,⟨Z1154,Z4969,Z1154,Z1154⟩,⟨Z1879,(R Z5700 u126 126),Z1879,Z1879⟩,⟨Z2628,(R Z6976 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1276 u26 26),Z5211,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2049,Z6007,Z2049,Z2049⟩,⟨(R Z2835 u120 120),(R Z7137 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4246 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1477,Z5319,Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R (R Z6722 u70 70) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3047,(R Z7455 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3309,Z7622,(R u65 Z29 65)⟩,⟨Z1067,(R Z4688 u126 126),Z1067,Z1067⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5501 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6877,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3619,Z7802,(R u8 Z251 8)⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨(R u109 Z1930 109),Z5758,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u120 120),(R Z7011 u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3863,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5232,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u56 Z2066 56),Z6140,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2852 56),Z7159,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4348,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5363,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6743,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u92 Z3096 92),Z7480,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7663,(R u65 Z65 65)⟩,⟨Z1098,Z4928,Z1098,Z1098⟩,⟨Z1780,Z5546,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z6905 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z346,Z3680,Z7834,Z346⟩,⟨Z1190,Z5030,Z1190,Z1190⟩,⟨Z1970,(R Z5786 u126 126),Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R Z7035 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3886,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1397,Z5268,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6457 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z7237,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z959,Z4484,Z959,Z959⟩,⟨Z1584,Z5396,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z6792,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3174,Z7511,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7686,(R u65 Z127 65)⟩,⟨Z1114,Z4949,Z1114,Z1114⟩,⟨Z1856,(R Z5586 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6958 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3735,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),Z5055,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2017,Z5836,Z2017,Z2017⟩,⟨(R Z2783 u120 120),Z7095,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4116 u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5293,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u43 Z2222 43),(R Z6598 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2988 90),Z7418,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z990,Z4560,Z990,Z990⟩,⟨Z1605,Z5428,Z1605,Z1605⟩,⟨(R u109 Z2356 109),Z6817,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3246,Z7558,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3276,(R Z7601 u94 94),(R u1 Z14 1)⟩,⟨(R u92 Z1029 92),Z4632,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1625,(R Z5479 u126 126),Z1625,Z1625⟩,⟨(R Z2484 u80 80),Z6860,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z192 u72 72),Z3572,(R Z7783 u94 94),(R Z192 u72 72)⟩,⟨Z1158,Z4976,Z1158,Z1158⟩,⟨Z1883,Z5714,Z1883,Z1883⟩,⟨(R u56 Z2646 56),(R Z6980 u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3829,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1284 90),Z5215,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2053 8),(R Z6042 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2839,(R Z7142 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z787 16),Z4270,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1506,(R Z5325 u126 126),Z1506,Z1506⟩,⟨(R u43 Z2245 43),(R Z6726 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3073,(R Z7460 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3314 u120 120) u126 126),Z7632,Z35⟩,⟨Z1072,(R Z4702 u126 126),Z1072,Z1072⟩,⟨Z1731,Z5521,Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z6886 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3635,Z7807,Z300⟩,⟨Z1178,Z5012,Z1178,Z1178⟩,⟨Z1944,(R Z5766 u126 126),Z1944,Z1944⟩,⟨(R Z2680 u120 120),(R Z7016 u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3874,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,Z5248,Z1371,Z1371⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨(R u56 Z2856 56),Z7163,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z905 u26 26),Z4380,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1572,Z5374,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z6758,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),Z7486,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3417,Z7668,(R Z87 u70 70)⟩,⟨Z1102,Z4932,Z1102,Z1102⟩,⟨(R u43 Z1789 43),Z5561,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3686,Z7841,(R Z350 u72 72)⟩,⟨Z1194,Z5035,Z1194,Z1194⟩,⟨Z1981,Z5791,Z1981,Z1981⟩,⟨(R u56 Z2736 56),(R Z7073 u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4060,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5272,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨Z2176,Z6464,Z2176,Z2176⟩,⟨Z2942,Z7399,Z2942,Z2942⟩⟩,⟨⟨Z969,Z4504,Z969,Z969⟩,⟨Z1588,Z5409,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z6797 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3181,(R Z7533 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z7706,Z141⟩,⟨Z1128,Z4954,Z1128,Z1128⟩,⟨Z1863,Z5662,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6963 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3759,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5196,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2025,Z5854,Z2025,Z2025⟩,⟨Z2787,Z7102,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4200,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 Z1457 92),Z5298,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2228 107),Z6658,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3005 43),Z7423,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z996,Z4572,Z996,Z996⟩,⟨Z1609,Z5444,Z1609,Z1609⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6823,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,Z7566,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,Z7606,(R u65 Z21 65)⟩,⟨(R u92 Z1033 92),Z4652,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u16 Z1641 16),Z5488,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2491 49),Z6869,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R Z7788 u94 94),(R u1 Z200 1)⟩,⟨Z1162,Z4992,Z1162,Z1162⟩,⟨Z1887,Z5731,Z1887,Z1887⟩,⟨Z2662,(R (R Z7002 u70 70) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z492 78),Z3845,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,(R Z5220 u126 126),Z1306,Z1306⟩,⟨(R u56 Z2057 56),(R (R Z6066 u70 70) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),Z7147,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4294,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1514 u94 94),Z5335,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),Z6733,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u28 28),Z7465,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R Z7654 u94 94),(R u1 Z40 1)⟩,⟨Z1089,Z4728,Z1089,Z1089⟩,⟨Z1756,(R Z5530 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3652,Z7812,Z320⟩,⟨Z1182,Z5016,Z1182,Z1182⟩,⟨Z1956,Z5773,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7023 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3878,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1388 92),(R Z5256 u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6332,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2860 56),Z7167,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u90 Z920 90),Z4400,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1576,(R Z5380 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z6782,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7492 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,Z7675,(R u1 Z100 1)⟩,⟨Z1106,Z4937,Z1106,Z1106⟩,⟨(R u107 Z1827 107),Z5572,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z6941 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3710,Z7845,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨(R Z1991 u70 70),Z5808,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2749 56),Z7077,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4084,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u92 Z1444 92),Z5279,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2201,Z6478,Z2201,Z2201⟩,⟨Z2958,Z7405,Z2958,Z2958⟩⟩,⟨⟨Z979,Z4524,Z979,Z979⟩,⟨Z1592,(R Z5417 u126 126),Z1592,Z1592⟩,⟨(R u109 Z2328 109),Z6803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R Z7538 u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z161,Z3503,Z7718,Z161⟩,⟨(R (R Z1145 u70 70) u94 94),Z4958,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1869,Z5669,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R Z6967 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3763,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1238,Z5200,Z1238,Z1238⟩,⟨Z2032,Z5867,Z2032,Z2032⟩,⟨Z2807,Z7110,Z2807,Z2807⟩⟩,⟨⟨Z764,Z4214,Z764,Z764⟩,⟨Z1466,Z5306,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6678,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3031 107),Z7429,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1005,Z4586,Z1005,Z1005⟩,⟨Z1613,(R Z5452 u126 126),Z1613,Z1613⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6828,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3264,Z7571,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z3284 56),Z7617,(R u65 Z25 65)⟩,⟨Z1042,(R Z4668 u126 126),Z1042,Z1042⟩,⟨Z1660,Z5496,Z1660,Z1660⟩,⟨(R u49 Z2499 49),Z6873,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z7792 u94 94),(R u65 Z233 65)⟩,⟨Z1166,(R Z5000 u126 126),Z1166,Z1166⟩,⟨(R u45 Z1892 45),Z5746,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R (R Z7006 u70 70) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3859,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1341 90),Z5225,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2062 8),Z6122,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2848 56),Z7152,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4308 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1521,Z5353,Z1521,Z1521⟩,⟨(R u107 Z2269 107),(R Z6739 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3089,Z7475,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z7658 u94 94),(R u1 Z44 1)⟩,⟨Z1094,Z4923,Z1094,Z1094⟩,⟨Z1772,(R Z5540 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z6897 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z342,Z3671,Z7825,Z342⟩,⟨Z1186,Z5023,Z1186,Z1186⟩,⟨Z1965,Z5778,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R Z7030 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,Z3882,Z559,Z559⟩,⟨(R u92 Z1392 92),Z5263,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6372,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2865 56),Z7172,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z932,Z4420,Z932,Z932⟩,⟨Z1580,Z5385,Z1580,Z1580⟩,⟨(R u109 Z2315 109),Z6787,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R Z7503 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7681,(R u65 Z117 65)⟩,⟨Z1110,Z4942,Z1110,Z1110⟩,⟨Z1841,(R Z5579 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R Z6947 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3719,Z7849,(R u8 Z359 8)⟩,⟨(R u8 Z1207 8),Z5048,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1995 u70 70),Z5823,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2770,(R Z7086 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u109 Z660 109),Z4100,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1448 92),Z5287,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2206,Z6492,Z2206,Z2206⟩,⟨(R Z2971 u26 26),Z7411,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z985,Z4544,Z985,Z985⟩,⟨Z1601,Z5423,Z1601,Z1601⟩,⟨(R u45 Z2332 45),(R Z6809 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z7553,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z177,Z3522,(R Z7770 u94 94),Z177⟩,⟨Z1149,Z4963,Z1149,Z1149⟩,⟨Z1875,Z5682,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z6971 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5206 u126 126),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨Z2830,Z7114,Z2830,Z2830⟩⟩,⟨⟨(R Z774 u80 80),Z4228,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1471,Z5315,Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R Z6716 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z7441,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1021,Z4604,Z1021,Z1021⟩,⟨Z1617,Z5459,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3268,Z7576,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3273 56),(R Z7598 u94 94),(R u1 Z9 1)⟩,⟨(R u92 Z1026 92),Z4626,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1622,Z5470,Z1622,Z1622⟩,⟨Z2478,(R Z6855 u94 94),Z2478,Z2478⟩⟩,⟨⟨(R Z189 u72 72),Z3555,(R Z7778 u94 94),(R Z189 u72 72)⟩,⟨Z1155,Z4972,Z1155,Z1155⟩,⟨Z1880,Z5701,Z1880,Z1880⟩,⟨(R u56 Z2634 56),(R Z6977 u70 70),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,⟨(R Z1279 u26 26),Z5212,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,Z6008,Z2050,Z2050⟩,⟨(R Z2836 u120 120),(R Z7139 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4248 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1503,Z5321,Z1503,Z1503⟩,⟨Z2242,(R Z6723 u70 70),Z2242,Z2242⟩,⟨Z3052,(R Z7456 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3311 u120 120) u126 126),Z7626,(R u65 Z30 65)⟩,⟨Z1068,Z4692,Z1068,Z1068⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5502,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6879,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3620,Z7803,(R u8 Z259 8)⟩,⟨Z1175,Z5009,Z1175,Z1175⟩,⟨(R u109 Z1931 109),Z5762,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),(R Z7012 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3866,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1353 90),(R Z5233 u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6146,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2853 56),Z7160,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z883,Z4352,Z883,Z883⟩,⟨(R Z1541 u26 26),Z5368,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2274 107),Z6744,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u92 Z3098 92),Z7482,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7664,(R u65 Z69 65)⟩,⟨Z1099,Z4929,Z1099,Z1099⟩,⟨Z1781,Z5548,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3682,Z7836,(R Z347 u72 72)⟩,⟨Z1191,Z5031,Z1191,Z1191⟩,⟨Z1972,Z5787,Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z7036 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3962,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1401,Z5269,Z1401,Z1401⟩,⟨Z2155,(R Z6458 u94 94),Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z7264 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z960,Z4488,Z960,Z960⟩,⟨Z1585,Z5398,Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6793,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3176,Z7517,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7687,(R u65 Z128 65)⟩,⟨Z1115,(R Z4950 u126 126),Z1115,Z1115⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6959 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3737,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5056 u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2018,(R Z5837 u126 126),Z2018,Z2018⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7098 u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4120,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5295,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u43 Z2223 43),(R Z6600 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2992 90),Z7419,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z992,Z4564,Z992,Z992⟩,⟨Z1606,(R Z5429 u126 126),Z1606,Z1606⟩,⟨(R u109 Z2357 109),(R Z6820 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3252,Z7560,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3277,(R Z7602 u94 94),(R u1 Z16 1)⟩,⟨(R u92 Z1030 92),Z4640,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1627,Z5483,Z1627,Z1627⟩,⟨(R Z2485 u80 80),Z6862,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z193 u72 72),Z3574,(R Z7784 u94 94),(R Z193 u72 72)⟩,⟨Z1159,(R Z4977 u126 126),Z1159,Z1159⟩,⟨Z1884,Z5716,Z1884,Z1884⟩,⟨(R u56 Z2647 56),(R Z6981 u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3830,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1286 90),Z5216,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,(R Z6052 u70 70),Z2054,Z2054⟩,⟨(R u56 Z2841 56),(R Z7143 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4272,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨(R u43 Z2246 43),(R Z6727 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3074 u28 28),Z7462,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3315 u120 120),Z7642,(R u1 Z36 1)⟩,⟨Z1076,(R Z4704 u126 126),Z1076,Z1076⟩,⟨Z1742,Z5522,Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z6887 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3637,Z7808,(R u8 Z308 8)⟩,⟨Z1179,Z5013,Z1179,Z1179⟩,⟨Z1949,Z5767,Z1949,Z1949⟩,⟨Z2681,(R Z7018 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1383 u28 28),Z5252,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2080,Z6304,Z2080,Z2080⟩,⟨(R u56 Z2857 56),Z7164,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z906,Z4384,Z906,Z906⟩,⟨Z1573,Z5376,Z1573,Z1573⟩,⟨(R u107 Z2278 107),Z6779,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3115 45),Z7487,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z7672,Z88⟩,⟨Z1103,Z4934,Z1103,Z1103⟩,⟨(R u107 Z1815 107),Z5569,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z6938 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3688,Z7842,(R Z351 u72 72)⟩,⟨Z1195,Z5037,Z1195,Z1195⟩,⟨Z1983,Z5793,Z1983,Z1983⟩,⟨(R u56 Z2737 56),Z7074,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u45 Z637 45),Z4068,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5274,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨Z2177,Z6472,Z2177,Z2177⟩,⟨Z2946,Z7400,Z2946,Z2946⟩⟩,⟨⟨Z970,Z4512,Z970,Z970⟩,⟨Z1589,(R Z5410 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2325 109),Z6798,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3182,(R Z7534 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3498,Z7708,(R u8 Z158 8)⟩,⟨Z1134,Z4955,Z1134,Z1134⟩,⟨Z1864,Z5664,Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R Z6964 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3760,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1228,Z5197,Z1228,Z1228⟩,⟨Z2026,Z5856,Z2026,Z2026⟩,⟨(R u56 Z2795 56),Z7104,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z724,Z4206,Z724,Z724⟩,⟨(R u92 Z1458 92),Z5302,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2229 107),Z6669,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3009 43),(R Z7425 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z999,Z4580,Z999,Z999⟩,⟨Z1610,Z5447,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6824,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3261,Z7567,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3281 56),Z7608,(R u65 Z22 65)⟩,⟨Z1034,Z4654,Z1034,Z1034⟩,⟨(R Z1647 u28 28),Z5491,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u49 Z2492 49),Z6870,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3601,(R Z7789 u94 94),(R u1 Z206 1)⟩,⟨Z1163,Z4996,Z1163,Z1163⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨Z2663,(R (R Z7003 u70 70) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z496 78),Z3847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5221,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u8 Z2058 8),(R (R Z6068 u70 70) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2845 56),Z7148,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4296,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u94 94),Z5337,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),Z6734,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,Z7467,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R Z7655 u94 94),(R u1 Z41 1)⟩,⟨Z1090,(R Z4732 u126 126),Z1090,Z1090⟩,⟨Z1768,Z5531,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z6893 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z326,Z3653,Z7813,Z326⟩,⟨Z1183,Z5018,Z1183,Z1183⟩,⟨Z1959,Z5774,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R Z7024 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3879,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1389 92),Z5257,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6346,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u56 Z2861 56),Z7168,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u90 Z924 90),Z4404,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1577,Z5381,Z1577,Z1577⟩,⟨(R u45 Z2312 45),(R Z6784 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),Z7496,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7677,(R u1 Z102 1)⟩,⟨Z1107,Z4938,Z1107,Z1107⟩,⟨(R u107 Z1828 107),Z5574,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z6942 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3712,Z7846,(R u8 Z356 8)⟩,⟨Z1200,Z5044,Z1200,Z1200⟩,⟨(R Z1992 u70 70),(R Z5809 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2750 56),Z7078,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4088,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u92 Z1445 92),Z5280,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2202,Z6482,Z2202,Z2202⟩,⟨Z2963,Z7406,Z2963,Z2963⟩⟩,⟨⟨Z981,Z4528,Z981,Z981⟩,⟨Z1594,Z5419,Z1594,Z1594⟩,⟨Z2329,Z6804,Z2329,Z2329⟩,⟨Z3234,Z7541,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z165,Z3517,Z7722,Z165⟩,⟨(R (R Z1146 u70 70) u94 94),Z4959,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1870,(R Z5670 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6968 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3765,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1248 u72 72),Z5202,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2038,(R Z5868 u126 126),Z2038,Z2038⟩,⟨Z2813,Z7111,Z2813,Z2813⟩⟩,⟨⟨Z767,Z4216,Z767,Z767⟩,⟨Z1467,(R Z5310 u126 126),Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3033 107),Z7430,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1008,Z4588,Z1008,Z1008⟩,⟨Z1614,Z5453,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3265,Z7572,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,Z7618,(R u65 Z26 65)⟩,⟨Z1063,Z4672,Z1063,Z1063⟩,⟨(R u92 Z1669 92),(R Z5497 u126 126),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u49 Z2505 49),Z6874,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3614,(R Z7793 u94 94),(R u65 Z237 65)⟩,⟨Z1167,Z5001,Z1167,Z1167⟩,⟨(R u109 Z1918 109),(R Z5750 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R (R Z7007 u70 70) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z503 78),Z3860,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1342 90),Z5227,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u56 Z2063 56),Z6124,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2849 56),Z7155,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1523,Z5358,Z1523,Z1523⟩,⟨(R u107 Z2270 107),Z6740,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u92 Z3091 92),Z7476,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R Z7659 u94 94),(R u1 Z45 1)⟩,⟨Z1095,Z4925,Z1095,Z1095⟩,⟨Z1773,Z5541,Z1773,Z1773⟩,⟨(R u113 Z2521 113),(R Z6898 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3672,Z7826,Z343⟩,⟨Z1187,Z5024,Z1187,Z1187⟩,⟨Z1966,Z5780,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z7031 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨(R u92 Z1393 92),Z5265,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6378,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u56 Z2866 56),Z7215,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z941,Z4472,Z941,Z941⟩,⟨Z1581,Z5387,Z1581,Z1581⟩,⟨(R u109 Z2316 109),Z6788,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3169,Z7504,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7682,(R u65 Z118 65)⟩,⟨Z1111,Z4943,Z1111,Z1111⟩,⟨Z1849,Z5580,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3721,Z7850,(R u8 Z360 8)⟩,⟨(R u56 Z1208 56),(R Z5049 u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,Z5827,Z1996,Z1996⟩,⟨Z2779,Z7087,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z663 109),Z4104,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1449 92),Z5289,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2212 43),(R Z6582 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2972 u26 26),(R Z7414 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z986,(R Z4548 u126 126),Z986,Z986⟩,⟨Z1602,Z5424,Z1602,Z1602⟩,⟨(R u45 Z2334 45),Z6811,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3238,Z7554,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z182,Z3524,(R Z7772 u94 94),Z182⟩,⟨Z1151,(R Z4964 u126 126),Z1151,Z1151⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5207,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨Z2831,Z7115,Z2831,Z2831⟩⟩,⟨⟨(R Z775 u80 80),Z4232,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1472,Z5316,Z1472,Z1472⟩,⟨(R u107 Z2238 107),(R Z6717 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7443,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1022,Z4612,Z1022,Z1022⟩,⟨Z1618,Z5461,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3269 56),Z7577,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30987 ok30987)
